import Census.PlaneParity

namespace Census.QC
open Heisenberg

/-- Projection forgets only the central coordinate of a basis lattice. -/
theorem basisMem_projection (m : Int) (u v : H) (p : Int × Int) :
    (∃ k, basisMem m u v ⟨p.1,p.2,k⟩) ↔ planeMem (u.i,u.j) (v.i,v.j) p := by
  constructor
  · rintro ⟨k,A,B,hi,hj,_⟩
    exact ⟨A,B,hi,hj⟩
  · rintro ⟨A,B,hi,hj⟩
    exact ⟨A*u.k+B*v.k,A,B,hi,hj,by simp⟩

/-- In a subgroup with prescribed center, matching plane coordinates fix the central residue. -/
theorem same_center_offset (m : Int) (T : H → Prop)
    (hm : ∀ {x y}, T x → T y → T (x*y)) (hi : ∀ {x}, T x → T x⁻¹)
    (hz : ∀ k, T ⟨0,0,k⟩ → m ∣ k)
    {h n : H} (hh : T h) (hn : T n) (hei : h.i=n.i) (hej : h.j=n.j) :
    m ∣ h.k-n.k := by
  have he : h*n⁻¹=⟨0,0,h.k-n.k⟩ := by
    apply H.ext <;> simp only [H.mul_i,H.mul_j,H.mul_k,H.inv_i,H.inv_j,H.inv_k]
    · omega
    · omega
    · rw [hei,Int.mul_neg]; omega
  exact hz _ (he ▸ hm hh (hi hn))

/-- A central period transports subgroup membership between matching plane coordinates. -/
theorem same_center_transport (m : Int) (T : H → Prop)
    (hm : ∀ {x y}, T x → T y → T (x*y))
    (hz : ∀ k, m ∣ k → T ⟨0,0,k⟩)
    {h n : H} (hn : T n) (hei : h.i=n.i) (hej : h.j=n.j)
    (hk : m ∣ h.k-n.k) : T h := by
  have he : h=n*⟨0,0,h.k-n.k⟩ := by
    apply H.ext <;> simp only [H.mul_i,H.mul_j,H.mul_k,Int.mul_zero,Int.add_zero]
    · exact hei
    · exact hej
    · omega
  exact he ▸ hm hn (hz _ hk)

/-- The part of an extension lying over the old plane is exactly the old lattice. -/
theorem extension_over_base (m : Int) (u v : H) (T : H → Prop)
    (hm : ∀ {x y}, T x → T y → T (x*y)) (hi : ∀ {x}, T x → T x⁻¹)
    (hz : ∀ k, T ⟨0,0,k⟩ ↔ m ∣ k)
    (hN : ∀ h, basisMem m u v h → T h) (h : H) :
    (T h ∧ planeMem (u.i,u.j) (v.i,v.j) (h.i,h.j)) ↔ basisMem m u v h := by
  constructor
  · rintro ⟨ht,A,B,ha,hb⟩
    let n : H := ⟨h.i,h.j,A*u.k+B*v.k⟩
    have hn : basisMem m u v n := ⟨A,B,ha,hb,by simp [n]⟩
    exact ⟨A,B,ha,hb,same_center_offset m T hm hi (fun k => (hz k).mp) ht (hN n hn) rfl rfl⟩
  · intro hh
    exact ⟨hN h hh,(basisMem_projection m u v _).mp ⟨h.k,hh⟩⟩

/-- Squaring a half-plane element returns to the old H lattice. -/
theorem extension_square (m : Int) (u v : H) (T : H → Prop)
    (hm : ∀ {x y}, T x → T y → T (x*y)) (hi : ∀ {x}, T x → T x⁻¹)
    (hz : ∀ k, T ⟨0,0,k⟩ ↔ m ∣ k)
    (hN : ∀ h, basisMem m u v h → T h)
    {h : H} (hh : T h)
    (hp : planeMem (u.i,u.j) (v.i,v.j) (2*h.i,2*h.j)) : basisMem m u v (h*h) := by
  apply (extension_over_base m u v T hm hi hz hN (h*h)).mp
  refine ⟨hm hh hh,?_⟩
  simpa only [H.mul_i,H.mul_j,Int.two_mul] using hp

/-- At odd central period, an extension is determined by its plane projection. -/
theorem odd_extension_mono (c : Nat) (ho : c%2=1) (u v : H) (T U : H → Prop)
    (hTm : ∀ {x y}, T x → T y → T (x*y)) (hTi : ∀ {x}, T x → T x⁻¹)
    (hTz : ∀ k, T ⟨0,0,k⟩ ↔ (c : Int) ∣ k)
    (hUm : ∀ {x y}, U x → U y → U (x*y)) (hUi : ∀ {x}, U x → U x⁻¹)
    (hUz : ∀ k, U ⟨0,0,k⟩ ↔ (c : Int) ∣ k)
    (hNT : ∀ h, basisMem c u v h → T h) (hNU : ∀ h, basisMem c u v h → U h)
    (hdouble : ∀ h, T h → planeMem (u.i,u.j) (v.i,v.j) (2*h.i,2*h.j))
    (hplane : ∀ p : Int × Int, (∃ k, T ⟨p.1,p.2,k⟩) → ∃ k, U ⟨p.1,p.2,k⟩) :
    ∀ h, T h → U h := by
  intro h ht
  obtain ⟨k,hk⟩ := hplane (h.i,h.j) ⟨h.k,ht⟩
  let q : H := ⟨h.i,h.j,k⟩
  obtain ⟨A,B,ha,hb⟩ := hdouble h ht
  let n : H := ⟨2*h.i,2*h.j,A*u.k+B*v.k⟩
  have hn : basisMem c u v n := ⟨A,B,ha,hb,by simp [n]⟩
  have h1 := same_center_offset c T hTm hTi (fun k => (hTz k).mp)
    (hTm ht ht) (hNT n hn) (by simp [n]; omega) (by simp [n]; omega)
  have h2 := same_center_offset c U hUm hUi (fun k => (hUz k).mp)
    (hUm hk hk) (hNU n hn) (by simp [n]; omega) (by simp [n]; omega)
  have hh := Int.dvd_sub h1 h2
  have he : ((h*h).k-n.k)-((q*q).k-n.k)=2*(h.k-q.k) := by
    simp only [H.mul_k,q]; omega
  change (c : Int) ∣ ((h*h).k-n.k)-((q*q).k-n.k) at hh
  rw [he] at hh
  exact same_center_transport c U hUm (fun k => (hUz k).mpr) hk rfl rfl
    (odd_dvd_of_dvd_double c ho _ hh)

theorem odd_extension_unique (c : Nat) (ho : c%2=1) (u v : H) (T U : H → Prop)
    (hTm : ∀ {x y}, T x → T y → T (x*y)) (hTi : ∀ {x}, T x → T x⁻¹)
    (hTz : ∀ k, T ⟨0,0,k⟩ ↔ (c : Int) ∣ k)
    (hUm : ∀ {x y}, U x → U y → U (x*y)) (hUi : ∀ {x}, U x → U x⁻¹)
    (hUz : ∀ k, U ⟨0,0,k⟩ ↔ (c : Int) ∣ k)
    (hNT : ∀ h, basisMem c u v h → T h) (hNU : ∀ h, basisMem c u v h → U h)
    (hdoubleT : ∀ h, T h → planeMem (u.i,u.j) (v.i,v.j) (2*h.i,2*h.j))
    (hdoubleU : ∀ h, U h → planeMem (u.i,u.j) (v.i,v.j) (2*h.i,2*h.j))
    (hplane : ∀ p : Int × Int, (∃ k, T ⟨p.1,p.2,k⟩) ↔ ∃ k, U ⟨p.1,p.2,k⟩) :
    ∀ h, T h ↔ U h := by
  intro h
  exact ⟨odd_extension_mono c ho u v T U hTm hTi hTz hUm hUi hUz hNT hNU
      hdoubleT (fun p => (hplane p).mp) h,
    odd_extension_mono c ho u v U T hUm hUi hUz hTm hTi hTz hNU hNT
      hdoubleU (fun p => (hplane p).mpr) h⟩

theorem halfExtension_double {u v w p : Int × Int}
    (hw : planeMem u v (2*w.1,2*w.2)) (hp : halfExtension u v w p) :
    planeMem u v (2*p.1,2*p.2) := by
  rcases hp with hp | hp
  · simpa only [Int.two_mul] using planeMem_add hp hp
  · have he : ((p.1-w.1)+(p.1-w.1)+2*w.1,(p.2-w.2)+(p.2-w.2)+2*w.2) =
        (2*p.1,2*p.2) := by apply Prod.ext <;> simp only <;> omega
    exact he ▸ planeMem_add (planeMem_add hp hp) hw

/-- The two plane cosets lift to the two actual H cosets. -/
theorem extension_two_cosets (m : Int) (u v : H) (T : H → Prop)
    (hm : ∀ {x y}, T x → T y → T (x*y)) (hi : ∀ {x}, T x → T x⁻¹)
    (hz : ∀ k, T ⟨0,0,k⟩ ↔ m ∣ k) (hN : ∀ h, basisMem m u v h → T h)
    (w : H) (hw : T w)
    (hp : ∀ p : Int × Int, (∃ k, T ⟨p.1,p.2,k⟩) ↔
      halfExtension (u.i,u.j) (v.i,v.j) (w.i,w.j) p) (h : H) :
    T h ↔ basisMem m u v h ∨ basisMem m u v (h*w⁻¹) := by
  constructor
  · intro ht
    have hh := (hp (h.i,h.j)).mp ⟨h.k,ht⟩
    rcases hh with hh | hh
    · exact Or.inl ((extension_over_base m u v T hm hi hz hN h).mp ⟨ht,hh⟩)
    · apply Or.inr
      apply (extension_over_base m u v T hm hi hz hN (h*w⁻¹)).mp
      refine ⟨hm ht (hi hw),?_⟩
      simpa only [H.mul_i,H.mul_j,H.inv_i,H.inv_j,Int.sub_eq_add_neg] using hh
  · rintro (hh | hh)
    · exact hN h hh
    · have ht := hm (hN _ hh) hw
      simpa only [H.mul_assoc',H.inv_mul_self',H.mul_one'] using ht

theorem extension_cosets_disjoint (m : Int) (u v w : H)
    (hw : ¬ planeMem (u.i,u.j) (v.i,v.j) (w.i,w.j)) (h : H) :
    ¬ (basisMem m u v h ∧ basisMem m u v (h*w⁻¹)) := by
  rintro ⟨hh,hq⟩
  have hp := (basisMem_projection m u v (h.i,h.j)).mp ⟨h.k,hh⟩
  have hpq := (basisMem_projection m u v ((h*w⁻¹).i,(h*w⁻¹).j)).mp ⟨(h*w⁻¹).k,hq⟩
  apply halfExtension_disjoint hw (h.i,h.j) ⟨hp,?_⟩
  simpa only [H.mul_i,H.mul_j,H.inv_i,H.inv_j,Int.sub_eq_add_neg] using hpq

theorem plane_halve_a (x b : Int) (p : Int × Int) :
    planeMem (x,x) (b,-b) p ↔ halfExtension (2*x,2*x) (b,-b) (x,x) p := by
  constructor
  · rintro ⟨A,B,h1,h2⟩
    have hA : A=2*(A/2)+A%2 := by omega
    have he : A%2=0 ∨ A%2=1 := by omega
    rcases he with he | he
    · apply Or.inl
      refine ⟨A/2,B,?_,?_⟩ <;> dsimp only at * <;>
        rw [hA,he] at h1 h2 <;> simp only [Int.add_mul,Int.mul_assoc,Int.mul_left_comm (A/2) 2,Int.zero_mul,Int.zero_add,Int.add_zero] at * <;> omega
    · apply Or.inr
      refine ⟨A/2,B,?_,?_⟩ <;> dsimp only at * <;>
        rw [hA,he] at h1 h2 <;> simp only [Int.add_mul,Int.mul_assoc,Int.mul_left_comm (A/2) 2,Int.one_mul] at * <;> omega
  · rintro (⟨A,B,h1,h2⟩ | ⟨A,B,h1,h2⟩)
    · refine ⟨2*A,B,?_,?_⟩ <;> dsimp only at * <;>
        simp only [Int.mul_assoc,Int.mul_left_comm (A/2) 2,Int.mul_left_comm A 2] at * <;> omega
    · refine ⟨2*A+1,B,?_,?_⟩ <;> dsimp only at * <;>
        simp only [Int.add_mul,Int.mul_assoc,Int.mul_left_comm (A/2) 2,Int.one_mul,Int.mul_left_comm A 2] at * <;> omega

theorem plane_halve_b (a y : Int) (p : Int × Int) :
    planeMem (a,a) (y,-y) p ↔ halfExtension (a,a) (2*y,-(2*y)) (y,-y) p := by
  constructor
  · rintro ⟨A,B,h1,h2⟩
    have hB : B=2*(B/2)+B%2 := by omega
    have he : B%2=0 ∨ B%2=1 := by omega
    rcases he with he | he
    · apply Or.inl
      refine ⟨A,B/2,?_,?_⟩ <;> dsimp only at * <;>
        rw [hB,he] at h1 h2 <;> simp only [Int.add_mul,Int.mul_assoc,Int.mul_left_comm (B/2) 2,Int.zero_mul,Int.zero_add,Int.add_zero,Int.mul_neg] at * <;> omega
    · apply Or.inr
      refine ⟨A,B/2,?_,?_⟩ <;> dsimp only at * <;>
        rw [hB,he] at h1 h2 <;> simp only [Int.add_mul,Int.mul_assoc,Int.mul_left_comm (B/2) 2,Int.one_mul,Int.mul_neg] at * <;> omega
  · rintro (⟨A,B,h1,h2⟩ | ⟨A,B,h1,h2⟩)
    · refine ⟨A,2*B,?_,?_⟩ <;> dsimp only at * <;>
        simp only [Int.mul_assoc,Int.mul_left_comm (B/2) 2,Int.mul_left_comm B 2,Int.mul_neg] at * <;> omega
    · refine ⟨A,2*B+1,?_,?_⟩ <;> dsimp only at * <;>
        simp only [Int.add_mul,Int.mul_assoc,Int.mul_left_comm (B/2) 2,Int.one_mul,Int.mul_left_comm B 2,Int.mul_neg] at * <;> omega

theorem plane_checkerboard (x y : Int) (p : Int × Int) :
    planeMem (x,y) (y,x) p ↔ halfExtension (x+y,x+y) (x-y,-(x-y)) (x,y) p := by
  constructor
  · rintro ⟨A,B,h1,h2⟩
    have hA : A=2*(A/2)+A%2 := by omega
    have hB : B=2*(B/2)+B%2 := by omega
    have heA : A%2=0 ∨ A%2=1 := by omega
    have heB : B%2=0 ∨ B%2=1 := by omega
    rcases heA with heA | heA <;> rcases heB with heB | heB
    · apply Or.inl
      refine ⟨A/2+B/2,A/2-B/2,?_,?_⟩ <;> dsimp only at * <;>
        rw [hA,hB,heA,heB] at h1 h2 <;>
        simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_neg,Int.mul_assoc,Int.zero_mul,Int.add_zero] at * <;> omega
    · apply Or.inr
      refine ⟨A/2+B/2,A/2-B/2-1,?_,?_⟩ <;> dsimp only at * <;>
        rw [hA,hB,heA,heB] at h1 h2 <;>
        simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_neg,Int.mul_assoc,Int.zero_mul,Int.one_mul,Int.add_zero] at * <;> omega
    · apply Or.inr
      refine ⟨A/2+B/2,A/2-B/2,?_,?_⟩ <;> dsimp only at * <;>
        rw [hA,hB,heA,heB] at h1 h2 <;>
        simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_neg,Int.mul_assoc,Int.zero_mul,Int.one_mul,Int.add_zero] at * <;> omega
    · apply Or.inl
      refine ⟨A/2+B/2+1,A/2-B/2,?_,?_⟩ <;> dsimp only at * <;>
        rw [hA,hB,heA,heB] at h1 h2 <;>
        simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_neg,Int.mul_assoc,Int.one_mul] at * <;> omega
  · rintro (⟨A,B,h1,h2⟩ | ⟨A,B,h1,h2⟩)
    · refine ⟨A+B,A-B,?_,?_⟩ <;> dsimp only at * <;>
        simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_neg] at * <;> omega
    · refine ⟨A+B+1,A-B,?_,?_⟩ <;> dsimp only at * <;>
        simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_neg,Int.one_mul] at * <;> omega

theorem rectMem_center (m a b τ i k : Int) (ha : 0 < a) (hb : 0 < b) :
    rectMem m a b τ i ⟨0,0,k⟩ ↔ m ∣ k := by
  constructor
  · rintro ⟨A,B,h1,h2,hk⟩
    change 0=A*a+B*b at h1
    change 0=A*a+B*(-b) at h2
    rw [Int.mul_neg] at h2
    have hAa : A*a=0 := by omega
    have hBb : B*b=0 := by omega
    have hA : A=0 := (Int.mul_eq_zero.mp hAa).resolve_right (by omega)
    have hB : B=0 := (Int.mul_eq_zero.mp hBb).resolve_right (by omega)
    simpa only [hA,hB,Int.zero_mul,Int.add_zero,Int.sub_zero] using hk
  · intro hk
    exact ⟨0,0,by simp,by simp,by simpa using hk⟩

theorem rhombMem_center (m x y t k : Int) (ha : 0 < x+y) (hb : 0 < x-y) :
    rhombMem m x y t ⟨0,0,k⟩ ↔ m ∣ k := by
  constructor
  · rintro ⟨A,B,h1,h2,hk⟩
    change 0=A*x+B*y at h1
    change 0=A*y+B*x at h2
    have hAa : (A+B)*(x+y)=0 := by rw [Int.add_mul,Int.mul_add,Int.mul_add]; omega
    have hBb : (A-B)*(x-y)=0 := by rw [Int.sub_mul,Int.mul_sub,Int.mul_sub]; omega
    have hA := (Int.mul_eq_zero.mp hAa).resolve_right (by omega)
    have hB := (Int.mul_eq_zero.mp hBb).resolve_right (by omega)
    have hA0 : A=0 := by omega
    have hB0 : B=0 := by omega
    simpa only [hA0,hB0,Int.zero_mul,Int.add_zero,Int.sub_zero] using hk
  · intro hk
    exact ⟨0,0,by simp,by simp,by simpa using hk⟩

/-- Identify a full H extension from an explicit nonzero target half-coset. -/
theorem rectangle_extension_identify (c r s : Nat) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (ho : c%2=1) (hcop : Nat.Coprime r s) (τ i : Int) (T : H → Prop)
    (hTm : ∀ {x y}, T x → T y → T (x*y)) (hTi : ∀ {x}, T x → T x⁻¹)
    (hTz : ∀ k, T ⟨0,0,k⟩ ↔ (c : Int) ∣ k)
    (hNT : ∀ h, rectMem c ((c : Int)*r) ((c : Int)*s) τ i h → T h)
    (w : Int × Int)
    (hw : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*w.1,2*w.2))
    (hnw : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w)
    (hplaneT : ∀ p, (∃ k, T ⟨p.1,p.2,k⟩) ↔
      halfExtension ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w p)
    (x y : H) (hxi : (c : Int) ∣ x.i) (hyi : (c : Int) ∣ y.i)
    (hcenter : ∀ k, basisMem c x y ⟨0,0,k⟩ ↔ (c : Int) ∣ k)
    (hNU : ∀ h, rectMem c ((c : Int)*r) ((c : Int)*s) τ i h → basisMem c x y h)
    (z : Int × Int)
    (hz : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*z.1,2*z.2))
    (hnz : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) z)
    (hplaneU : ∀ p, planeMem (x.i,x.j) (y.i,y.j) p ↔
      halfExtension ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) z p) :
    ∀ h, T h ↔ basisMem c x y h := by
  apply odd_extension_unique c ho ⟨(c : Int)*r,(c : Int)*r,τ⟩
    ⟨(c : Int)*s,-((c : Int)*s),i⟩ T (basisMem c x y)
    hTm hTi hTz (basisMem_mul hxi hyi) (basisMem_inv hxi hyi) hcenter hNT hNU
  · intro h hh
    exact halfExtension_double hw ((hplaneT (h.i,h.j)).mp ⟨h.k,hh⟩)
  · intro h hh
    exact halfExtension_double hz ((hplaneU (h.i,h.j)).mp
      ((basisMem_projection c x y _).mp ⟨h.k,hh⟩))
  · intro p
    exact (hplaneT p).trans ((rectangle_halfExtension_unique c r s hc hr hs ho hcop w z
      hw hz hnw hnz p).trans ((hplaneU p).symm.trans (basisMem_projection c x y p).symm))

theorem rectangle_extension_halve_a (c r s : Nat) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (ho : c%2=1) (hcop : Nat.Coprime r s) (τ i : Int) (T : H → Prop)
    (hTm : ∀ {x y}, T x → T y → T (x*y)) (hTi : ∀ {x}, T x → T x⁻¹)
    (hTz : ∀ k, T ⟨0,0,k⟩ ↔ (c : Int) ∣ k)
    (hNT : ∀ h, rectMem c ((c : Int)*r) ((c : Int)*s) τ i h → T h)
    (w : Int × Int)
    (hw : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*w.1,2*w.2))
    (hnw : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w)
    (hplaneT : ∀ p, (∃ k, T ⟨p.1,p.2,k⟩) ↔
      halfExtension ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w p)
    (x : Int) (hx : 2*x=(c : Int)*r) (hτ : (c : Int) ∣ τ) :
    ∀ h, T h ↔ rectMem c x ((c : Int)*s) 0 i h := by
  have ha : 0 < (c : Int)*r := Int.mul_pos (by omega) (by omega)
  have hb : 0 < (c : Int)*s := Int.mul_pos (by omega) (by omega)
  have hcx : (c : Int) ∣ x := odd_dvd_of_dvd_double c ho x (by rw [hx]; exact ⟨(r : Int),rfl⟩)
  have hz : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*x,2*x) :=
    ⟨1,0,by simp [hx],by simp [hx]⟩
  have hnz : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (x,x) := by
    intro hh
    have hh' := (rectangle_half_mem_iff _ _ ha hb (x,x) 1 0 (by simp [hx]) (by simp [hx])).mp hh
    omega
  refine rectangle_extension_identify c r s hc hr hs ho hcop τ i T hTm hTi hTz hNT
    w hw hnw hplaneT ⟨x,x,0⟩ ⟨(c : Int)*s,-((c : Int)*s),i⟩ hcx ⟨(s : Int),rfl⟩
    (fun k => rectMem_center c x ((c : Int)*s) 0 i k (by omega) hb) ?_ (x,x) hz hnz ?_
  · intro h hh
    have ht := rect_halve_a c x ((c : Int)*s) τ 0 i (by simpa using hτ) h
    rw [hx] at ht
    exact ht hh
  · intro p
    simpa only [hx] using plane_halve_a x ((c : Int)*s) p

theorem rectangle_extension_halve_b (c r s : Nat) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (ho : c%2=1) (hcop : Nat.Coprime r s) (τ i : Int) (T : H → Prop)
    (hTm : ∀ {x y}, T x → T y → T (x*y)) (hTi : ∀ {x}, T x → T x⁻¹)
    (hTz : ∀ k, T ⟨0,0,k⟩ ↔ (c : Int) ∣ k)
    (hNT : ∀ h, rectMem c ((c : Int)*r) ((c : Int)*s) τ i h → T h)
    (w : Int × Int)
    (hw : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*w.1,2*w.2))
    (hnw : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w)
    (hplaneT : ∀ p, (∃ k, T ⟨p.1,p.2,k⟩) ↔
      halfExtension ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w p)
    (y k : Int) (hy : 2*y=(c : Int)*s) (hk : (c : Int) ∣ i-2*k) :
    ∀ h, T h ↔ rectMem c ((c : Int)*r) y τ k h := by
  have ha : 0 < (c : Int)*r := Int.mul_pos (by omega) (by omega)
  have hb : 0 < (c : Int)*s := Int.mul_pos (by omega) (by omega)
  have hcy : (c : Int) ∣ y := odd_dvd_of_dvd_double c ho y (by rw [hy]; exact ⟨(s : Int),rfl⟩)
  have hz : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*y,2*(-y)) :=
    ⟨0,1,by simp [hy],by simp [← hy,Int.mul_neg]⟩
  have hnz : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (y,-y) := by
    intro hh
    have hh' := (rectangle_half_mem_iff _ _ ha hb (y,-y) 0 1 (by simp [hy]) (by simp [← hy,Int.mul_neg])).mp hh
    omega
  refine rectangle_extension_identify c r s hc hr hs ho hcop τ i T hTm hTi hTz hNT
    w hw hnw hplaneT ⟨(c : Int)*r,(c : Int)*r,τ⟩ ⟨y,-y,k⟩ ⟨(r : Int),rfl⟩ hcy
    (fun l => rectMem_center c ((c : Int)*r) y τ k l ha (by omega)) ?_ (y,-y) hz hnz ?_
  · intro h hh
    have ht := rect_halve_b c ((c : Int)*r) y τ i k hk h
    rw [hy] at ht
    exact ht hh
  · intro p
    simpa only [hy] using plane_halve_b ((c : Int)*r) y p

theorem rectangle_extension_checkerboard (c r s : Nat) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (ho : c%2=1) (hcop : Nat.Coprime r s) (τ i : Int) (T : H → Prop)
    (hTm : ∀ {x y}, T x → T y → T (x*y)) (hTi : ∀ {x}, T x → T x⁻¹)
    (hTz : ∀ k, T ⟨0,0,k⟩ ↔ (c : Int) ∣ k)
    (hNT : ∀ h, rectMem c ((c : Int)*r) ((c : Int)*s) τ i h → T h)
    (w : Int × Int)
    (hw : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*w.1,2*w.2))
    (hnw : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w)
    (hplaneT : ∀ p, (∃ k, T ⟨p.1,p.2,k⟩) ↔
      halfExtension ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w p)
    (x y t : Int) (ha : x+y=(c : Int)*r) (hb : x-y=(c : Int)*s)
    (hτ : (c : Int) ∣ τ) (ht : (c : Int) ∣ i+2*t) :
    ∀ h, T h ↔ rhombMem c x y t h := by
  have hapos : 0 < (c : Int)*r := Int.mul_pos (by omega) (by omega)
  have hbpos : 0 < (c : Int)*s := Int.mul_pos (by omega) (by omega)
  have h2x : 2*x=(c : Int)*r+(c : Int)*s := by omega
  have h2y : 2*y=(c : Int)*r-(c : Int)*s := by omega
  have hcx : (c : Int) ∣ x := odd_dvd_of_dvd_double c ho x (by rw [h2x]; exact Int.dvd_add ⟨(r : Int),rfl⟩ ⟨(s : Int),rfl⟩)
  have hcy : (c : Int) ∣ y := odd_dvd_of_dvd_double c ho y (by rw [h2y]; exact Int.dvd_sub ⟨(r : Int),rfl⟩ ⟨(s : Int),rfl⟩)
  have hz : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*x,2*y) :=
    ⟨1,1,by simpa using h2x,by simpa only [Int.one_mul,Int.sub_eq_add_neg] using h2y⟩
  have hnz : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (x,y) := by
    intro hh
    have hh' := (rectangle_half_mem_iff _ _ hapos hbpos (x,y) 1 1 (by simpa using h2x) (by simpa using h2y)).mp hh
    omega
  refine rectangle_extension_identify c r s hc hr hs ho hcop τ i T hTm hTi hTz hNT
    w hw hnw hplaneT ⟨x,y,-t⟩ ⟨y,x,x*y+t⟩ hcx hcy
    (fun k => rhombMem_center c x y t k (by omega) (by omega)) ?_ (x,y) hz hnz ?_
  · intro h hh
    have hinc := rect_to_rhomb c x y τ i t hcx hτ ht h
    rw [ha,hb] at hinc
    exact hinc hh
  · intro p
    simpa only [ha,hb] using plane_checkerboard x y p

/-- The opposite-parity X floor persists for full H extensions with unchanged center. -/
theorem odd_X_extension_floor (c r s : Nat) (ho : c%2=1) (hp : (r+s)%2=1)
    (i : Int) (T : H → Prop)
    (hm : ∀ {x y}, T x → T y → T (x*y)) (hi : ∀ {x}, T x → T x⁻¹)
    (hz : ∀ k, T ⟨0,0,k⟩ ↔ (c : Int) ∣ k)
    (hN : ∀ h, rhombMem c ((c : Int)*r) ((c : Int)*s) i h → T h)
    (hdouble : ∀ h, T h → planeMem ((c : Int)*r,(c : Int)*s)
      ((c : Int)*s,(c : Int)*r) (2*h.i,2*h.j)) :
    ∀ h, T h ↔ rhombMem c ((c : Int)*r) ((c : Int)*s) i h := by
  intro h
  constructor
  · intro hh
    exact (extension_over_base c ⟨(c : Int)*r,(c : Int)*s,-i⟩
      ⟨(c : Int)*s,(c : Int)*r,((c : Int)*r)*((c : Int)*s)+i⟩ T hm hi hz hN h).mp
      ⟨hh,x_half_floor c r s ho hp (h.i,h.j) (hdouble h hh)⟩
  · exact hN h

/-- Exhaustive full-H descent for the explicit two-coset plane model. -/
theorem odd_rectangle_extension_classify (c r s : Nat) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (ho : c%2=1) (hcop : Nat.Coprime r s) (τ i : Int) (T : H → Prop)
    (hTm : ∀ {x y}, T x → T y → T (x*y)) (hTi : ∀ {x}, T x → T x⁻¹)
    (hTz : ∀ k, T ⟨0,0,k⟩ ↔ (c : Int) ∣ k)
    (hNT : ∀ h, rectMem c ((c : Int)*r) ((c : Int)*s) τ i h → T h)
    (w : Int × Int)
    (hw : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*w.1,2*w.2))
    (hnw : ¬ planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w)
    (hplaneT : ∀ p, (∃ k, T ⟨p.1,p.2,k⟩) ↔
      halfExtension ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w p)
    (hτ : (c : Int) ∣ τ) :
    ∃ k t : Fin c, (c : Int) ∣ 2*(k.val : Int)-i ∧ (c : Int) ∣ i+2*(t.val : Int) ∧
      ∀ h, T h ↔
        if r%2=0 then rectMem c (((c : Int)*r)/2) ((c : Int)*s) 0 i h
        else if s%2=0 then rectMem c ((c : Int)*r) (((c : Int)*s)/2) τ k.val h
        else rhombMem c ((((c : Int)*r)+((c : Int)*s))/2)
          ((((c : Int)*r)-((c : Int)*s))/2) t.val h := by
  obtain ⟨k,hk,_⟩ := odd_half_twist c hc ho i
  obtain ⟨t,ht,_⟩ := odd_half_twist c hc ho (-i)
  have ht' : (c : Int) ∣ i+2*(t.val : Int) := by
    have he : i+2*(t.val : Int)=2*(t.val : Int)-(-i) := by omega
    rw [he]; exact ht
  have hco : (c : Int)%2=1 := by omega
  have ham : ((c : Int)*r)%2=(r : Int)%2 := by
    rw [Int.mul_emod,hco,Int.one_mul,Int.emod_emod]
  have hbm : ((c : Int)*s)%2=(s : Int)%2 := by
    rw [Int.mul_emod,hco,Int.one_mul,Int.emod_emod]
  refine ⟨k,t,hk,ht',?_⟩
  by_cases hr0 : r%2=0
  · intro h
    rw [if_pos hr0]
    exact rectangle_extension_halve_a c r s hc hr hs ho hcop τ i T hTm hTi hTz hNT
      w hw hnw hplaneT (((c : Int)*r)/2) (by omega) hτ h
  · by_cases hs0 : s%2=0
    · intro h
      rw [if_neg hr0,if_pos hs0]
      exact rectangle_extension_halve_b c r s hc hr hs ho hcop τ i T hTm hTi hTz hNT
        w hw hnw hplaneT (((c : Int)*s)/2) k.val (by omega)
        (Int.dvd_neg.mp (by simpa only [Int.neg_sub] using hk)) h
    · intro h
      rw [if_neg hr0,if_neg hs0]
      have h2x : 2*((((c : Int)*r)+((c : Int)*s))/2)=(c : Int)*r+(c : Int)*s := by omega
      have h2y : 2*((((c : Int)*r)-((c : Int)*s))/2)=(c : Int)*r-(c : Int)*s := by omega
      exact rectangle_extension_checkerboard c r s hc hr hs ho hcop τ i T hTm hTi hTz hNT
        w hw hnw hplaneT ((((c : Int)*r)+((c : Int)*s))/2)
        ((((c : Int)*r)-((c : Int)*s))/2) t.val (by omega) (by omega) hτ ht' h

/-- A nonzero plane half-coset has an actual lift giving exactly two disjoint H cosets. -/
theorem extension_two_cosets_exists (m : Int) (u v : H) (T : H → Prop)
    (hm : ∀ {x y}, T x → T y → T (x*y)) (hi : ∀ {x}, T x → T x⁻¹)
    (hz : ∀ k, T ⟨0,0,k⟩ ↔ m ∣ k) (hN : ∀ h, basisMem m u v h → T h)
    (w : Int × Int) (hnw : ¬ planeMem (u.i,u.j) (v.i,v.j) w)
    (hp : ∀ p : Int × Int, (∃ k, T ⟨p.1,p.2,k⟩) ↔
      halfExtension (u.i,u.j) (v.i,v.j) w p) :
    ∃ W : H, T W ∧ W.i=w.1 ∧ W.j=w.2 ∧
      (∀ h, T h ↔ basisMem m u v h ∨ basisMem m u v (h*W⁻¹)) ∧
      (∀ h, ¬ (basisMem m u v h ∧ basisMem m u v (h*W⁻¹))) := by
  have hw : halfExtension (u.i,u.j) (v.i,v.j) w w := by
    apply Or.inr
    simpa only [Int.sub_self] using planeMem_zero (u.i,u.j) (v.i,v.j)
  obtain ⟨k,hk⟩ := (hp w).mpr hw
  refine ⟨⟨w.1,w.2,k⟩,hk,rfl,rfl,?_,?_⟩
  · exact extension_two_cosets m u v T hm hi hz hN ⟨w.1,w.2,k⟩ hk hp
  · exact extension_cosets_disjoint m u v ⟨w.1,w.2,k⟩ hnw

theorem rectMem_normal (m a b τ i : Int) (ha : m ∣ a) (hb : m ∣ b)
    {h : H} (hh : rectMem m a b τ i h) (g : H) : rectMem m a b τ i (g*h*g⁻¹) :=
  basisMem_conj ha hb ha (Int.dvd_neg.mpr hb) hh g

theorem rhombMem_normal (m x y t : Int) (hx : m ∣ x) (hy : m ∣ y)
    {h : H} (hh : rhombMem m x y t h) (g : H) : rhombMem m x y t (g*h*g⁻¹) :=
  basisMem_conj hx hy hy hx hh g

/-- Plane divisibility makes a subgroup with the prescribed center normal in H. -/
theorem extension_normal (m : Int) (T : H → Prop)
    (hm : ∀ {x y}, T x → T y → T (x*y))
    (hz : ∀ k, m ∣ k → T ⟨0,0,k⟩)
    (hp : ∀ h, T h → m ∣ h.i ∧ m ∣ h.j)
    {h : H} (hh : T h) (g : H) : T (g*h*g⁻¹) := by
  obtain ⟨hi,hj⟩ := hp h hh
  apply same_center_transport m T hm hz hh (conj_i g h) (conj_j g h)
  have hd := Int.dvd_sub (dvd_mul_left' hj g.i) (dvd_mul_right' hi g.j)
  have he : (g*h*g⁻¹).k-h.k=g.i*h.j-h.i*g.j := by rw [conj_k]; omega
  rwa [he]

theorem odd_rectangle_extension_normal (c r s : Nat) (ho : c%2=1)
    (T : H → Prop) (hm : ∀ {x y}, T x → T y → T (x*y))
    (hz : ∀ k, (c : Int) ∣ k → T ⟨0,0,k⟩) (w : Int × Int)
    (hw : planeMem ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) (2*w.1,2*w.2))
    (hp : ∀ p, (∃ k, T ⟨p.1,p.2,k⟩) ↔
      halfExtension ((c : Int)*r,(c : Int)*r) ((c : Int)*s,-((c : Int)*s)) w p)
    {h : H} (hh : T h) (g : H) : T (g*h*g⁻¹) := by
  apply extension_normal c T hm hz _ hh g
  intro h ht
  exact rectangle_half_normal c r s ho (h.i,h.j)
    (halfExtension_double hw ((hp (h.i,h.j)).mp ⟨h.k,ht⟩))

end Census.QC
