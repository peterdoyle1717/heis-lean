import Census.BasisLattice

namespace Census.QC

/-- The integer span of two plane vectors. -/
def planeMem (u v p : Int × Int) : Prop :=
  ∃ a b : Int, p.1=a*u.1+b*v.1 ∧ p.2=a*u.2+b*v.2

/-- The two explicit cosets obtained by adjoining `w`. -/
def halfExtension (u v w p : Int × Int) : Prop :=
  planeMem u v p ∨ planeMem u v (p.1-w.1,p.2-w.2)

theorem planeMem_zero (u v : Int × Int) : planeMem u v (0,0) := by
  refine ⟨0,0,?_,?_⟩ <;> simp

theorem planeMem_add {u v p q : Int × Int} (hp : planeMem u v p) (hq : planeMem u v q) :
    planeMem u v (p.1+q.1,p.2+q.2) := by
  obtain ⟨a,b,hp1,hp2⟩ := hp
  obtain ⟨c,d,hq1,hq2⟩ := hq
  refine ⟨a+c,b+d,?_,?_⟩
  · change p.1+q.1=(a+c)*u.1+(b+d)*v.1
    rw [hp1,hq1]; simp only [Int.add_mul]; omega
  · change p.2+q.2=(a+c)*u.2+(b+d)*v.2
    rw [hp2,hq2]; simp only [Int.add_mul]; omega

theorem planeMem_neg {u v p : Int × Int} (hp : planeMem u v p) : planeMem u v (-p.1,-p.2) := by
  obtain ⟨a,b,hp1,hp2⟩ := hp
  refine ⟨-a,-b,?_,?_⟩
  · change -p.1=(-a)*u.1+(-b)*v.1
    rw [hp1,Int.neg_mul,Int.neg_mul]; omega
  · change -p.2=(-a)*u.2+(-b)*v.2
    rw [hp2,Int.neg_mul,Int.neg_mul]; omega

theorem planeMem_sub {u v p q : Int × Int} (hp : planeMem u v p) (hq : planeMem u v q) :
    planeMem u v (p.1-q.1,p.2-q.2) := by
  simpa only [Int.sub_eq_add_neg] using planeMem_add hp (planeMem_neg hq)

theorem halfExtension_add {u v w p q : Int × Int}
    (hw : planeMem u v (2*w.1,2*w.2))
    (hp : halfExtension u v w p) (hq : halfExtension u v w q) :
    halfExtension u v w (p.1+q.1,p.2+q.2) := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact Or.inl (planeMem_add hp hq)
  · apply Or.inr
    have he : (p.1+(q.1-w.1),p.2+(q.2-w.2)) = (p.1+q.1-w.1,p.2+q.2-w.2) := by
      apply Prod.ext <;> simp only <;> omega
    exact he ▸ planeMem_add hp hq
  · apply Or.inr
    have he : ((p.1-w.1)+q.1,(p.2-w.2)+q.2) = (p.1+q.1-w.1,p.2+q.2-w.2) := by
      apply Prod.ext <;> simp only <;> omega
    exact he ▸ planeMem_add hp hq
  · apply Or.inl
    have he : ((p.1-w.1)+(q.1-w.1)+2*w.1,(p.2-w.2)+(q.2-w.2)+2*w.2) =
        (p.1+q.1,p.2+q.2) := by apply Prod.ext <;> simp only <;> omega
    exact he ▸ planeMem_add (planeMem_add hp hq) hw

theorem halfExtension_neg {u v w p : Int × Int}
    (hw : planeMem u v (2*w.1,2*w.2)) (hp : halfExtension u v w p) :
    halfExtension u v w (-p.1,-p.2) := by
  rcases hp with hp | hp
  · exact Or.inl (planeMem_neg hp)
  · apply Or.inr
    have he : (-(p.1-w.1)-2*w.1,-(p.2-w.2)-2*w.2) = (-p.1-w.1,-p.2-w.2) := by
      apply Prod.ext <;> simp only <;> omega
    exact he ▸ planeMem_sub (planeMem_neg hp) hw

theorem halfExtension_disjoint {u v w : Int × Int} (hw : ¬ planeMem u v w)
    (p : Int × Int) : ¬ (planeMem u v p ∧ planeMem u v (p.1-w.1,p.2-w.2)) := by
  rintro ⟨hp,hq⟩
  apply hw
  have he : (p.1-(p.1-w.1),p.2-(p.2-w.2)) = w := by
    apply Prod.ext <;> simp only <;> omega
  exact he ▸ planeMem_sub hp hq

theorem halfExtension_shift {u v w z : Int × Int}
    (h : planeMem u v (w.1-z.1,w.2-z.2)) (p : Int × Int) :
    halfExtension u v w p ↔ halfExtension u v z p := by
  have hf : ∀ w z : Int × Int, planeMem u v (w.1-z.1,w.2-z.2) →
      halfExtension u v w p → halfExtension u v z p := by
    intro w z hh hp
    rcases hp with hp | hp
    · exact Or.inl hp
    · apply Or.inr
      have he : ((p.1-w.1)+(w.1-z.1),(p.2-w.2)+(w.2-z.2)) = (p.1-z.1,p.2-z.2) := by
        apply Prod.ext <;> simp only <;> omega
      exact he ▸ planeMem_add hp hh
  refine ⟨hf w z h,?_⟩
  have hh : planeMem u v (z.1-w.1,z.2-w.2) := by
    have he : (-(w.1-z.1),-(w.2-z.2)) = (z.1-w.1,z.2-w.2) := by
      apply Prod.ext <;> simp only <;> omega
    exact he ▸ planeMem_neg h
  exact hf z w hh

theorem rectangle_half_mem_iff (a b : Int) (ha : 0 < a) (hb : 0 < b)
    (w : Int × Int) (A B : Int)
    (h1 : 2*w.1=A*a+B*b) (h2 : 2*w.2=A*a-B*b) :
    planeMem (a,a) (b,-b) w ↔ A%2=0 ∧ B%2=0 := by
  constructor
  · rintro ⟨p,q,hp,hq⟩
    change w.1=p*a+q*b at hp
    change w.2=p*a+q*(-b) at hq
    rw [Int.mul_neg] at hq
    have hA : A=2*p := by
      have he : (A-2*p)*a=0 := by rw [Int.sub_mul,Int.mul_assoc]; omega
      have := (Int.mul_eq_zero.mp he).resolve_right (by omega)
      omega
    have hB : B=2*q := by
      have he : (B-2*q)*b=0 := by rw [Int.sub_mul,Int.mul_assoc]; omega
      have := (Int.mul_eq_zero.mp he).resolve_right (by omega)
      omega
    constructor <;> omega
  · rintro ⟨hA,hB⟩
    have hAA : A=2*(A/2) := by omega
    have hBB : B=2*(B/2) := by omega
    refine ⟨A/2,B/2,?_,?_⟩
    · change w.1=(A/2)*a+(B/2)*b
      rw [hAA,hBB] at h1
      simp only [Int.mul_assoc] at h1
      omega
    · change w.2=(A/2)*a+(B/2)*(-b)
      rw [Int.mul_neg]
      rw [hAA,hBB] at h2
      simp only [Int.mul_assoc] at h2
      omega

/-- Every witnessed half-vector has an exact, parity-normalized representative. -/
theorem halfExtension_normalize (u v w : Int × Int) (A B : Int)
    (h1 : 2*w.1=A*u.1+B*v.1) (h2 : 2*w.2=A*u.2+B*v.2) :
    ∃ z : Int × Int,
      2*z.1=(A%2)*u.1+(B%2)*v.1 ∧ 2*z.2=(A%2)*u.2+(B%2)*v.2 ∧
      planeMem u v (w.1-z.1,w.2-z.2) ∧
      ∀ p, halfExtension u v w p ↔ halfExtension u v z p := by
  let z : Int × Int := (w.1-(A/2)*u.1-(B/2)*v.1,w.2-(A/2)*u.2-(B/2)*v.2)
  have hA : A=2*(A/2)+A%2 := by omega
  have hB : B=2*(B/2)+B%2 := by omega
  have hz : planeMem u v (w.1-z.1,w.2-z.2) := by
    refine ⟨A/2,B/2,?_,?_⟩ <;> dsimp [z] <;> omega
  refine ⟨z,?_,?_,hz,halfExtension_shift hz⟩
  · change 2*(w.1-(A/2)*u.1-(B/2)*v.1)=(A%2)*u.1+(B%2)*v.1
    rw [hA,hB] at h1
    simp only [Int.add_mul,Int.mul_assoc] at h1
    omega
  · change 2*(w.2-(A/2)*u.2-(B/2)*v.2)=(A%2)*u.2+(B%2)*v.2
    rw [hA,hB] at h2
    simp only [Int.add_mul,Int.mul_assoc] at h2
    omega

/-- Multiplication by two is a bijection on residues of every positive odd modulus. -/
theorem odd_half_twist (c : Nat) (hc : 0 < c) (ho : c%2=1) (i : Int) :
    ∃ k : Fin c, (c : Int) ∣ 2*(k.val : Int)-i ∧
      ∀ l : Fin c, (c : Int) ∣ 2*(l.val : Int)-i → l=k := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  let d : Int := ((c+1)/2 : Nat)
  have hd : 2*d=(c : Int)+1 := by dsimp [d]; omega
  let k := intToFinP c (d*i)
  have hki := intToFinP_dvd_sub c (d*i)
  have hdi : 2*(d*i)-i=(c : Int)*i := by
    rw [← Int.mul_assoc,hd,Int.add_mul,Int.one_mul]; omega
  have hk : (c : Int) ∣ 2*(k.val : Int)-i := by
    have he : 2*(k.val : Int)-i=2*((k.val : Int)-d*i)+(2*(d*i)-i) := by
      rw [Int.mul_sub]; omega
    rw [he,hdi]
    exact Int.dvd_add (dvd_mul_left' hki 2) ⟨i,rfl⟩
  refine ⟨k,hk,?_⟩
  intro l hl
  have h2 : (c : Int) ∣ 2*((l.val : Int)-(k.val : Int)) := by
    have he : (2*(l.val : Int)-i)-(2*(k.val : Int)-i)=2*((l.val : Int)-(k.val : Int)) := by
      rw [Int.mul_sub]; omega
    have hh := Int.dvd_sub hl hk
    rwa [he] at hh
  have he : d*(2*((l.val : Int)-(k.val : Int)))-(c : Int)*((l.val : Int)-(k.val : Int)) =
      (l.val : Int)-(k.val : Int) := by
    rw [← Int.mul_assoc,Int.mul_comm d 2,hd,Int.add_mul,Int.one_mul]
    omega
  have hh := Int.dvd_sub (dvd_mul_left' h2 d)
    (show (c : Int) ∣ (c : Int)*((l.val : Int)-(k.val : Int)) from ⟨_,rfl⟩)
  rw [he] at hh
  have heq := intToFinP_eq_of_dvd_sub c hh
  rw [intToFinP_natCast,intToFinP_natCast] at heq
  exact heq

/-- The only nonzero parity class of an integral rectangular half-vector. -/
theorem rectangle_half_classes (c r s : Nat) (hc : 0 < c)
    (hr : 0 < r) (hs : 0 < s) (ho : c%2=1) (hcop : Nat.Coprime r s)
    (w : Int × Int) (A B : Int)
    (h1 : 2*w.1=A*((c : Int)*r)+B*((c : Int)*s))
    (h2 : 2*w.2=A*((c : Int)*r)-B*((c : Int)*s))
    (hn : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w) :
    (r%2=0 ∧ A%2=1 ∧ B%2=0) ∨
    (s%2=0 ∧ A%2=0 ∧ B%2=1) ∨
    (r%2=1 ∧ s%2=1 ∧ A%2=1 ∧ B%2=1) := by
  have ha : 0 < (c : Int)*r := Int.mul_pos (by omega) (by omega)
  have hb : 0 < (c : Int)*s := Int.mul_pos (by omega) (by omega)
  have hne : ¬ (A%2=0 ∧ B%2=0) := fun h => hn ((rectangle_half_mem_iff _ _ ha hb w A B h1 h2).mpr h)
  have hprim : ¬ (r%2=0 ∧ s%2=0) := by
    rintro ⟨hr0,hs0⟩
    have hg := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hr0) (Nat.dvd_of_mod_eq_zero hs0)
    change Nat.gcd r s=1 at hcop
    rw [hcop] at hg
    omega
  have hm := congrArg (fun z : Int => z%2) h1
  dsimp only at hm
  have hco : (c : Int)%2=1 := by omega
  rw [Int.add_emod,Int.mul_emod A,Int.mul_emod B,
    Int.mul_emod (c : Int) (r : Int),Int.mul_emod (c : Int) (s : Int),hco] at hm
  simp only [Int.one_mul] at hm
  have heA : A%2=0 ∨ A%2=1 := by omega
  have heB : B%2=0 ∨ B%2=1 := by omega
  have her : (r : Int)%2=0 ∨ (r : Int)%2=1 := by omega
  have hes : (s : Int)%2=0 ∨ (s : Int)%2=1 := by omega
  rcases heA with hA | hA <;> rcases heB with hB | hB <;>
    rcases her with hR | hR <;> rcases hes with hS | hS <;>
    simp only [hA,hB,hR,hS] at hm <;> omega

/-- Every rectangular half-extension has the same nonzero coset. -/
theorem rectangle_halfExtension_unique (c r s : Nat) (hc : 0 < c)
    (hr : 0 < r) (hs : 0 < s) (ho : c%2=1) (hcop : Nat.Coprime r s)
    (w z : Int × Int)
    (hw : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*w.1,2*w.2))
    (hz : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*z.1,2*z.2))
    (hnw : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w)
    (hnz : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) z)
    (p : Int × Int) :
    halfExtension ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w p ↔
    halfExtension ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) z p := by
  obtain ⟨A,B,h1,h2⟩ := hw
  obtain ⟨C,D,h3,h4⟩ := hz
  change 2*w.1=A*((c : Int)*r)+B*((c : Int)*s) at h1
  change 2*w.2=A*((c : Int)*r)+B*(-((c : Int)*s)) at h2
  change 2*z.1=C*((c : Int)*r)+D*((c : Int)*s) at h3
  change 2*z.2=C*((c : Int)*r)+D*(-((c : Int)*s)) at h4
  rw [Int.mul_neg] at h2 h4
  have cw := rectangle_half_classes c r s hc hr hs ho hcop w A B h1 h2 hnw
  have cz := rectangle_half_classes c r s hc hr hs ho hcop z C D h3 h4 hnz
  have hprim : ¬ (r%2=0 ∧ s%2=0) := by
    rintro ⟨hr0,hs0⟩
    have hg := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hr0) (Nat.dvd_of_mod_eq_zero hs0)
    change Nat.gcd r s=1 at hcop
    rw [hcop] at hg
    omega
  have hAC : A%2=C%2 := by omega
  have hBD : B%2=D%2 := by omega
  obtain ⟨w0,hw01,hw02,_,hwe⟩ := halfExtension_normalize ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w A B h1 (by simpa only [Int.mul_neg,Int.sub_eq_add_neg] using h2)
  obtain ⟨z0,hz01,hz02,_,hze⟩ := halfExtension_normalize ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) z C D h3 (by simpa only [Int.mul_neg,Int.sub_eq_add_neg] using h4)
  change 2*w0.1=(A%2)*((c : Int)*r)+(B%2)*((c : Int)*s) at hw01
  change 2*w0.2=(A%2)*((c : Int)*r)+(B%2)*(-((c : Int)*s)) at hw02
  change 2*z0.1=(C%2)*((c : Int)*r)+(D%2)*((c : Int)*s) at hz01
  change 2*z0.2=(C%2)*((c : Int)*r)+(D%2)*(-((c : Int)*s)) at hz02
  rw [hAC,hBD] at hw01 hw02
  have he : w0=z0 := by apply Prod.ext <;> omega
  exact (hwe p).trans (he ▸ (hze p).symm)

/-- Odd moduli cancel a factor two in an integral divisibility condition. -/
theorem odd_dvd_of_dvd_double (c : Nat) (ho : c%2=1) (x : Int)
    (h : (c : Int) ∣ 2*x) : (c : Int) ∣ x := by
  let d : Int := ((c+1)/2 : Nat)
  have hd : 2*d=(c : Int)+1 := by dsimp [d]; omega
  have he : d*(2*x)-(c : Int)*x=x := by
    rw [← Int.mul_assoc,Int.mul_comm d 2,hd,Int.add_mul,Int.one_mul]; omega
  have hh := Int.dvd_sub (dvd_mul_left' h d) (show (c : Int) ∣ (c : Int)*x from ⟨x,rfl⟩)
  rwa [he] at hh

/-- Integral rectangular half-vectors are automatically normal at odd content. -/
theorem rectangle_half_normal (c r s : Nat) (ho : c%2=1) (w : Int × Int)
    (hw : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*w.1,2*w.2)) :
    (c : Int) ∣ w.1 ∧ (c : Int) ∣ w.2 := by
  obtain ⟨A,B,h1,h2⟩ := hw
  change 2*w.1=A*((c : Int)*r)+B*((c : Int)*s) at h1
  change 2*w.2=A*((c : Int)*r)+B*(-((c : Int)*s)) at h2
  constructor
  · apply odd_dvd_of_dvd_double c ho
    rw [h1]
    exact Int.dvd_add (dvd_mul_left' ⟨(r : Int),rfl⟩ A) (dvd_mul_left' ⟨(s : Int),rfl⟩ B)
  · apply odd_dvd_of_dvd_double c ho
    rw [h2]
    exact Int.dvd_add (dvd_mul_left' ⟨(r : Int),rfl⟩ A) (dvd_mul_left' ⟨-(s : Int),(Int.mul_neg _ _).symm⟩ B)

/-- A primitive rectangular plane at odd content has a nontrivial normal half-coset. -/
theorem rectangle_half_exists (c r s : Nat) (hc : 0 < c)
    (hr : 0 < r) (hs : 0 < s) (ho : c%2=1) (_hcop : Nat.Coprime r s) :
    ∃ w : Int × Int,
      planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*w.1,2*w.2) ∧
      ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w ∧
      (c : Int) ∣ w.1 ∧ (c : Int) ∣ w.2 := by
  let a : Int := (c : Int)*r
  let b : Int := (c : Int)*s
  have ha : 0 < a := Int.mul_pos (by omega) (by omega)
  have hb : 0 < b := Int.mul_pos (by omega) (by omega)
  have hco : (c : Int)%2=1 := by omega
  have ham : a%2=(r : Int)%2 := by
    dsimp [a]; rw [Int.mul_emod,hco,Int.one_mul,Int.emod_emod]
  have hbm : b%2=(s : Int)%2 := by
    dsimp [b]; rw [Int.mul_emod,hco,Int.one_mul,Int.emod_emod]
  have make : ∀ (w : Int × Int) (A B : Int),
      2*w.1=A*a+B*b → 2*w.2=A*a-B*b →
      (A%2≠0 ∨ B%2≠0) →
      ∃ w : Int × Int, planeMem (a,a) (b,-b) (2*w.1,2*w.2) ∧
        ¬ planeMem (a,a) (b,-b) w ∧ (c : Int) ∣ w.1 ∧ (c : Int) ∣ w.2 := by
    intro w A B h1 h2 hne
    have hw : planeMem (a,a) (b,-b) (2*w.1,2*w.2) :=
      ⟨A,B,h1,by simpa only [Int.mul_neg,Int.sub_eq_add_neg] using h2⟩
    refine ⟨w,hw,?_,rectangle_half_normal c r s ho w hw⟩
    intro hh
    have := (rectangle_half_mem_iff a b ha hb w A B h1 h2).mp hh
    omega
  change ∃ w : Int × Int, planeMem (a,a) (b,-b) (2*w.1,2*w.2) ∧
    ¬ planeMem (a,a) (b,-b) w ∧ (c : Int) ∣ w.1 ∧ (c : Int) ∣ w.2
  by_cases hr0 : r%2=0
  · apply make (a/2,a/2) 1 0 <;> omega
  · by_cases hs0 : s%2=0
    · apply make (b/2,-(b/2)) 0 1 <;> omega
    · apply make ((a+b)/2,(a-b)/2) 1 1 <;> omega

/-- The opposite-parity X plane has no integral nontrivial half-extension. -/
theorem x_half_floor (c r s : Nat) (ho : c%2=1) (hp : (r+s)%2=1)
    (w : Int × Int)
    (hw : planeMem ((c : Int)*r,(c : Int)*s) ((c : Int)*s,(c : Int)*r) (2*w.1,2*w.2)) :
    planeMem ((c : Int)*r,(c : Int)*s) ((c : Int)*s,(c : Int)*r) w := by
  obtain ⟨A,B,h1,h2⟩ := hw
  change 2*w.1=A*((c : Int)*r)+B*((c : Int)*s) at h1
  change 2*w.2=A*((c : Int)*s)+B*((c : Int)*r) at h2
  have hm1 := congrArg (fun z : Int => z%2) h1
  have hm2 := congrArg (fun z : Int => z%2) h2
  dsimp only at hm1 hm2
  have hco : (c : Int)%2=1 := by omega
  rw [Int.add_emod,Int.mul_emod A,Int.mul_emod B,
    Int.mul_emod (c : Int) (r : Int),Int.mul_emod (c : Int) (s : Int),hco] at hm1
  rw [Int.add_emod,Int.mul_emod A,Int.mul_emod B,
    Int.mul_emod (c : Int) (s : Int),Int.mul_emod (c : Int) (r : Int),hco] at hm2
  simp only [Int.one_mul] at hm1 hm2
  have hAB : A%2=0 ∧ B%2=0 := by
    have heA : A%2=0 ∨ A%2=1 := by omega
    have heB : B%2=0 ∨ B%2=1 := by omega
    have her : (r : Int)%2=0 ∨ (r : Int)%2=1 := by omega
    have hes : (s : Int)%2=0 ∨ (s : Int)%2=1 := by omega
    rcases heA with hA | hA <;> rcases heB with hB | hB <;>
      rcases her with hR | hR <;> rcases hes with hS | hS <;>
      simp only [hA,hB,hR,hS] at hm1 hm2 <;> omega
  have hA : A=2*(A/2) := by omega
  have hB : B=2*(B/2) := by omega
  refine ⟨A/2,B/2,?_,?_⟩
  · change w.1=(A/2)*((c : Int)*r)+(B/2)*((c : Int)*s)
    rw [hA,hB] at h1
    simp only [Int.mul_assoc] at h1
    omega
  · change w.2=(A/2)*((c : Int)*s)+(B/2)*((c : Int)*r)
    rw [hA,hB] at h2
    simp only [Int.mul_assoc] at h2
    omega

end Census.QC
