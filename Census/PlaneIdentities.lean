import Census.AffineB
import Census.Order2

namespace Census.QC
open Heisenberg

private theorem adj1 (A B C D x y : Int) :
    D*(A*x+B*y)+(-B)*(C*x+D*y)=(A*D-B*C)*x := by
  have h1 : D*(A*x)=(A*D)*x := by ac_rfl
  have h2 : D*(B*y)=B*(D*y) := by ac_rfl
  have h3 : B*(C*x)=(B*C)*x := by ac_rfl
  simp only [Int.mul_add,Int.neg_mul,Int.sub_mul]
  rw [h1,h2,h3]; omega

private theorem adj2 (A B C D x y : Int) :
    (-C)*(A*x+B*y)+A*(C*x+D*y)=(A*D-B*C)*y := by
  have h1 : C*(A*x)=A*(C*x) := by ac_rfl
  have h2 : C*(B*y)=(B*C)*y := by ac_rfl
  have h3 : A*(D*y)=(A*D)*y := by ac_rfl
  simp only [Int.mul_add,Int.neg_mul,Int.sub_mul]
  rw [h1,h2,h3]; omega

private theorem plane_det_dvd (a b c d : Int) {p : Int × Int}
    (hh : planeMem (a,b) (c,d) p) :
    (a*d-b*c) ∣ d*p.1-c*p.2 ∧ (a*d-b*c) ∣ (-b)*p.1+a*p.2 := by
  obtain ⟨u,v,hi,hj⟩ := hh
  change p.1=u*a+v*c at hi
  change p.2=u*b+v*d at hj
  rw [Int.mul_comm u a,Int.mul_comm v c] at hi
  rw [Int.mul_comm u b,Int.mul_comm v d] at hj
  constructor
  · refine ⟨u,?_⟩
    rw [hi,hj]
    have h := adj1 a c b d u v
    rw [Int.mul_comm c b] at h
    simpa only [Int.neg_mul,Int.sub_eq_add_neg] using h
  · refine ⟨v,?_⟩
    rw [hi,hj]
    have h := adj2 a c b d u v
    rw [Int.mul_comm c b] at h
    exact h

private theorem norm_residues (r s : Int) {p : Int × Int}
    (hh : planeMem (r,s) (-s,r) p) :
    (r*r+s*s) ∣ r*p.1+s*p.2 ∧ (r*r+s*s) ∣ (-s)*p.1+r*p.2 := by
  have h := plane_det_dvd r s (-s) r hh
  simpa only [Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.sub_eq_add_neg] using h

private theorem norm_multiple_mem (r s u v : Int) :
    planeMem (r,s) (-s,r) ((r*r+s*s)*u,(r*r+s*s)*v) := by
  refine ⟨r*u+s*v,(-s)*u+r*v,?_,?_⟩
  · change (r*r+s*s)*u=(r*u+s*v)*r+((-s)*u+r*v)*(-s)
    have h := adj1 r s (-s) r u v
    have he : r*r-s*(-s)=r*r+s*s := by rw [Int.mul_neg]; omega
    rw [he] at h
    calc
      _=r*(r*u+s*v)+(-s)*((-s)*u+r*v) := h.symm
      _=_ := by congr 1 <;> ac_rfl
  · change (r*r+s*s)*v=(r*u+s*v)*s+((-s)*u+r*v)*r
    have h := adj2 r s (-s) r u v
    have he : r*r-s*(-s)=r*r+s*s := by rw [Int.mul_neg]; omega
    rw [he] at h
    simp only [Int.neg_neg] at h
    calc
      _=s*(r*u+s*v)+r*((-s)*u+r*v) := h.symm
      _=_ := by congr 1 <;> ac_rfl

private theorem norm_odd (r s : Nat) (hp : r%2≠s%2) : (r*r+s*s)%2=1 := by
  have hr : r%2=0 ∨ r%2=1 := by omega
  have hs : s%2=0 ∨ s%2=1 := by omega
  rcases hr with hr | hr <;> rcases hs with hs | hs <;>
    simp [Nat.add_mod,Nat.mul_mod,hr,hs] at *

private theorem dvd_bezout (m r s x α β : Int) (hαβ : α*r+β*s=1)
    (hr : m ∣ r*x) (hs : m ∣ s*x) : m ∣ x := by
  have hd := Int.dvd_add (dvd_mul_left' hr α) (dvd_mul_left' hs β)
  have he : α*(r*x)+β*(s*x)=x := by
    rw [← Int.mul_assoc,← Int.mul_assoc,← Int.add_mul,hαβ,Int.one_mul]
  exact he ▸ hd

/-- The coordinate swap exchanges the two complex-conjugate plane lattices. -/
theorem complex_plane_swap (r s : Int) (p : Int × Int) :
    planeMem (r,s) (-s,r) p ↔ planeMem (r,-s) (s,r) (p.2,p.1) := by
  constructor <;> rintro ⟨A,B,h1,h2⟩ <;> refine ⟨B,A,?_,?_⟩ <;>
    dsimp only at * <;> omega

/-- Conjugate primitive planes meet in the square lattice of norm period. -/
theorem complex_conjugate_intersection (r s : Nat) (hcop : Nat.Coprime r s)
    (hpar : r%2≠s%2) (p : Int × Int) :
    (planeMem ((r : Int),s) (-(s : Int),r) p ∧
      planeMem ((r : Int),-(s : Int)) (s,r) p) ↔
      (((r : Int)*r+(s : Int)*s) ∣ p.1 ∧ ((r : Int)*r+(s : Int)*s) ∣ p.2) := by
  let R : Int := r
  let S : Int := s
  let n : Nat := r*r+s*s
  have hcast : (n : Int)=R*R+S*S := by simp only [n,R,S,Int.natCast_add,Int.natCast_mul]
  have hn : n%2=1 := norm_odd r s hpar
  obtain ⟨α,β,hαβ⟩ := exists_int_bezout_of_coprime hcop
  change α*R+β*S=1 at hαβ
  change (planeMem (R,S) (-S,R) p ∧ planeMem (R,-S) (S,R) p) ↔
    ((R*R+S*S) ∣ p.1 ∧ (R*R+S*S) ∣ p.2)
  constructor
  · rintro ⟨hI,hB⟩
    have h1 := norm_residues R S hI
    have h2 := plane_det_dvd R (-S) S R hB
    have h2' : (R*R+S*S) ∣ R*p.1-S*p.2 ∧ (R*R+S*S) ∣ S*p.1+R*p.2 := by
      simpa only [Int.neg_mul,Int.neg_neg,Int.sub_eq_add_neg] using h2
    rw [← hcast] at h1 h2'
    have hRx : (n : Int) ∣ 2*(R*p.1) := by
      have he : (R*p.1+S*p.2)+(R*p.1-S*p.2)=2*(R*p.1) := by omega
      exact he ▸ Int.dvd_add h1.1 h2'.1
    have hSx : (n : Int) ∣ 2*(S*p.1) := by
      have he : (S*p.1+R*p.2)-((-S)*p.1+R*p.2)=2*(S*p.1) := by
        rw [Int.neg_mul]; omega
      exact he ▸ Int.dvd_sub h2'.2 h1.2
    have hRy : (n : Int) ∣ 2*(R*p.2) := by
      have he : (S*p.1+R*p.2)+((-S)*p.1+R*p.2)=2*(R*p.2) := by
        rw [Int.neg_mul]; omega
      exact he ▸ Int.dvd_add h2'.2 h1.2
    have hSy : (n : Int) ∣ 2*(S*p.2) := by
      have he : (R*p.1+S*p.2)-(R*p.1-S*p.2)=2*(S*p.2) := by omega
      exact he ▸ Int.dvd_sub h1.1 h2'.1
    have hx := dvd_bezout n R S p.1 α β hαβ
      (odd_dvd_of_dvd_double n hn _ hRx) (odd_dvd_of_dvd_double n hn _ hSx)
    have hy := dvd_bezout n R S p.2 α β hαβ
      (odd_dvd_of_dvd_double n hn _ hRy) (odd_dvd_of_dvd_double n hn _ hSy)
    exact ⟨hcast ▸ hx,hcast ▸ hy⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    have he : p=((R*R+S*S)*u,(R*R+S*S)*v) := Prod.ext hu hv
    rw [he]
    refine ⟨norm_multiple_mem R S u v,?_⟩
    have h := norm_multiple_mem R (-S) u v
    simpa only [Int.neg_neg,Int.neg_mul,Int.mul_neg] using h

/-- The original vector witnesses distinctness from its conjugate plane. -/
theorem complex_plane_witness_all (r s : Nat) (hs : 0 < s) (hrs : s < r) :
    ¬ planeMem ((r : Int),-(s : Int)) (s,r) ((r : Int),s) := by
  intro hh
  have hmem : planeMem ((r : Int),-(s : Int)) (-(-(s : Int)),r) ((r : Int),s) := by
    simpa only [Int.neg_neg] using hh
  have hd := (norm_residues (r : Int) (-(s : Int)) hmem).2
  have hd' : ((r : Int)*(r : Int)+(s : Int)*(s : Int)) ∣ 2*((r : Int)*s) := by
    simpa only [Int.neg_neg,Int.neg_mul,Int.mul_neg,Int.mul_comm (s : Int) (r : Int),Int.two_mul] using hd
  have hdiff : 0 < (r : Int)-(s : Int) := by omega
  have hsq := Int.mul_pos hdiff hdiff
  have he : ((r : Int)-s)*((r : Int)-s) =
      (r : Int)*r+(s : Int)*s-2*((r : Int)*s) := by
    simp only [Int.sub_mul,Int.mul_sub,Int.two_mul]
    rw [Int.mul_comm (s : Int) (r : Int)]; omega
  rw [he] at hsq
  have hdN : (r*r+s*s) ∣ 2*(r*s) := by exact_mod_cast hd'
  have hp : 0 < 2*(r*s) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hs)
  have hle := Nat.le_of_dvd hp hdN
  have hltI : 2*((r : Int)*s) < (r : Int)*r+(s : Int)*s := by omega
  have hlt : 2*(r*s) < r*r+s*s := by exact_mod_cast hltI
  omega

theorem complex_plane_witness (r s : Nat) (hs : 0 < s) (hrs : s < r)
    (hcop : Nat.Coprime r s) (hpar : r%2≠s%2) :
    ¬ planeMem ((r : Int),-(s : Int)) (s,r) ((r : Int),s) := by
  intro hh
  have hI : planeMem ((r : Int),s) (-(s : Int),r) ((r : Int),s) :=
    ⟨1,0,by simp,by simp⟩
  have hd := ((complex_conjugate_intersection r s hcop hpar _).mp ⟨hI,hh⟩).1
  have hd' : ((r*r+s*s : Nat) : Int) ∣ (r : Int) := by
    simpa only [Int.natCast_add,Int.natCast_mul] using hd
  have hdN : (r*r+s*s) ∣ r := by exact_mod_cast hd'
  have hr : r ≤ r*r := by
    have h := Nat.mul_le_mul_left r (by omega : 1 ≤ r)
    simpa only [Nat.mul_one] using h
  have hss : 0 < s*s := Nat.mul_pos hs hs
  have hzero := Nat.eq_zero_of_dvd_of_lt hdN (by omega : r < r*r+s*s)
  omega

private theorem plane_rhomb_sums (r s : Int) {p : Int × Int}
    (hh : planeMem (r,s) (s,r) p) : (r+s) ∣ p.1+p.2 ∧ (r-s) ∣ p.1-p.2 := by
  obtain ⟨A,B,hi,hj⟩ := hh
  change p.1=A*r+B*s at hi
  change p.2=A*s+B*r at hj
  constructor
  · refine ⟨A+B,?_⟩
    rw [Int.mul_comm (r+s) (A+B),Int.add_mul,Int.mul_add,Int.mul_add]
    omega
  · refine ⟨A-B,?_⟩
    rw [Int.mul_comm (r-s) (A-B),Int.sub_mul,Int.mul_sub,Int.mul_sub]
    omega

/-- The two companion planes meet in the displayed rectangular plane. -/
theorem companion_plane_intersection (r s : Nat) (hrs : s < r)
    (hcop : Nat.Coprime r s) (hpar : r%2≠s%2) (p : Int × Int) :
    (planeMem ((r : Int),s) (s,r) p ∧ planeMem ((r : Int),r) (s,-(s : Int)) p) ↔
      planeMem ((r : Int)*(r+s),(r : Int)*(r+s))
        ((s : Int)*(r-s),-((s : Int)*(r-s))) p := by
  let R : Int := r
  let S : Int := s
  change (planeMem (R,S) (S,R) p ∧ planeMem (R,R) (S,-S) p) ↔
    planeMem (R*(R+S),R*(R+S)) (S*(R-S),-(S*(R-S))) p
  have hpcast : ((r+s : Nat) : Int)=R+S := by simp only [R,S,Int.natCast_add]
  have hmcast : ((r-s : Nat) : Int)=R-S := by
    simp only [R,S,Int.natCast_sub (Nat.le_of_lt hrs)]
  have hpodd : (r+s)%2=1 := by omega
  have hmodd : (r-s)%2=1 := by omega
  obtain ⟨α,β,hαβ⟩ := exists_int_bezout_of_coprime hcop
  change α*R+β*S=1 at hαβ
  constructor
  · rintro ⟨hX,hB⟩
    have hsum := plane_rhomb_sums R S hX
    obtain ⟨C,D,hi,hj⟩ := hB
    change p.1=C*R+D*S at hi
    change p.2=C*R+D*(-S) at hj
    have hRC : (R+S) ∣ 2*(R*C) := by
      have he : p.1+p.2=2*(R*C) := by
        rw [hi,hj,Int.mul_neg,Int.mul_comm R C]; omega
      exact he ▸ hsum.1
    have hSD : (R-S) ∣ 2*(S*D) := by
      have he : p.1-p.2=2*(S*D) := by
        rw [hi,hj,Int.mul_neg,Int.mul_comm S D]; omega
      exact he ▸ hsum.2
    rw [← hpcast] at hRC
    rw [← hmcast] at hSD
    have hRC' := odd_dvd_of_dvd_double (r+s) hpodd _ hRC
    have hSD' := odd_dvd_of_dvd_double (r-s) hmodd _ hSD
    rw [hpcast] at hRC'
    rw [hmcast] at hSD'
    have hb1 : β*(R+S)+(α-β)*R=1 := by rw [Int.mul_add,Int.sub_mul]; omega
    have hb2 : α*(R-S)+(α+β)*S=1 := by rw [Int.mul_sub,Int.add_mul]; omega
    have hC := dvd_bezout (R+S) (R+S) R C β (α-β) hb1
      (dvd_mul_right' (Int.dvd_refl (R+S)) C) hRC'
    have hD := dvd_bezout (R-S) (R-S) S D α (α+β) hb2
      (dvd_mul_right' (Int.dvd_refl (R-S)) D) hSD'
    obtain ⟨k,hk⟩ := hC
    obtain ⟨l,hl⟩ := hD
    refine ⟨k,l,?_,?_⟩
    · change p.1=k*(R*(R+S))+l*(S*(R-S))
      rw [hi,hk,hl]; congr 1 <;> ac_rfl
    · change p.2=k*(R*(R+S))+l*(-(S*(R-S)))
      rw [hj,hk,hl]
      have he1 : ((R+S)*k)*R=k*(R*(R+S)) := by ac_rfl
      have he2 : ((R-S)*l)*(-S)=l*(-(S*(R-S))) := by
        simp only [Int.mul_neg]; congr 1; ac_rfl
      rw [he1,he2]
  · rintro ⟨k,l,hi,hj⟩
    change p.1=k*(R*(R+S))+l*(S*(R-S)) at hi
    change p.2=k*(R*(R+S))+l*(-(S*(R-S))) at hj
    constructor
    · refine ⟨k*R+l*S,k*R-l*S,?_,?_⟩
      · change p.1=(k*R+l*S)*R+(k*R-l*S)*S
        rw [hi]
        simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc]
        omega
      · change p.2=(k*R+l*S)*S+(k*R-l*S)*R
        rw [hj]
        simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_neg,Int.mul_assoc]
        omega
    · refine ⟨k*(R+S),l*(R-S),?_,?_⟩
      · change p.1=(k*(R+S))*R+(l*(R-S))*S
        rw [hi]; congr 1 <;> ac_rfl
      · change p.2=(k*(R+S))*R+(l*(R-S))*(-S)
        rw [hj]
        have he1 : k*(R*(R+S))=(k*(R+S))*R := by ac_rfl
        have he2 : l*(-(S*(R-S)))=(l*(R-S))*(-S) := by
          simp only [Int.mul_neg]; congr 1; ac_rfl
        rw [he1,he2]

/-- Translate a descended frame to transport an arc, without a period bound. -/
theorem arc_aut_frame_all_periods {P : Shape} {σ : SignedPerm}
    (hσ : FrameStable P σ) (p r : QC P) :
    ∃ φ : BlackAutC P, φ.toFun p=r ∧
      ∀ u, φ.toFun (p*evalStepC P u)=r*evalStepC P (σ.act u) := by
  refine ⟨BlackAutC.comp (leftMulAut r)
    (BlackAutC.comp (frameAut σ hσ) (leftMulAut (invC p))),?_,?_⟩
  · change r*frameF P σ (invC p*p)=r
    rw [invC_mul,frameF_one σ hσ,mul_one']
  · intro u
    change r*frameF P σ (invC p*(p*evalStepC P u))=r*evalStepC P (σ.act u)
    rw [← mul_assoc',invC_mul,one_mul',frameF_step σ hσ]

/-- A stable quarter-rotation makes the black graph arc-transitive at every period. -/
theorem arcTransitive_of_quarter_rotation (P : Shape)
    (hρ : FrameStable P .swapNegI) : ArcTransitive P := by
  have hsq : ∀ v : H,
      frameH .swapNegI (frameH .swapNegI v)=frameH .negBoth v := by
    intro v
    have hxy := Int.mul_comm v.i v.j
    apply H.ext <;> simp only [frameH,Int.neg_mul] <;> omega
  have hnb : FrameStable P .negBoth := by
    intro v
    have h := (hρ v).trans (hρ (frameH .swapNegI v))
    rwa [hsq] at h
  have hri : FrameStable P .swapNegJ := frameStable_inv hρ
  have hstep : ∀ u v : Step, ∃ σ, FrameStable P σ ∧ σ.act u=v := by
    intro u v
    cases u <;> cases v <;> first
      | exact ⟨.id,frameStable_id P,rfl⟩
      | exact ⟨.swapNegI,hρ,rfl⟩
      | exact ⟨.negBoth,hnb,rfl⟩
      | exact ⟨.swapNegJ,hri,rfl⟩
  intro p q r s hpq hrs
  obtain ⟨u,rfl⟩ := hpq
  obtain ⟨v,rfl⟩ := hrs
  obtain ⟨σ,hσ,hσuv⟩ := hstep u v
  obtain ⟨φ,hp,hq⟩ := arc_aut_frame_all_periods hσ p r
  exact ⟨φ,hp,by rw [hq,hσuv]⟩

end Census.QC
