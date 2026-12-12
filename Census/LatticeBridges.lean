import Census.HExtension

namespace Census.QC
open Heisenberg

private theorem inv_matrix1 (A B C D x y : Int) (hd : A*D-B*C=1) :
    D*(A*x+B*y)+(-B)*(C*x+D*y)=x := by
  have h := congrArg (fun z : Int => z*x) hd
  simp only [Int.sub_mul,Int.one_mul] at h
  have h1 : D*(A*x)=(A*D)*x := by ac_rfl
  have h2 : D*(B*y)=B*(D*y) := by ac_rfl
  have h3 : B*(C*x)=(B*C)*x := by ac_rfl
  simp only [Int.mul_add,Int.neg_mul]
  rw [h1,h2,h3]; omega

private theorem inv_matrix2 (A B C D x y : Int) (hd : A*D-B*C=1) :
    (-C)*(A*x+B*y)+A*(C*x+D*y)=y := by
  have h := congrArg (fun z : Int => z*y) hd
  simp only [Int.sub_mul,Int.one_mul] at h
  have h1 : C*(A*x)=A*(C*x) := by ac_rfl
  have h2 : C*(B*y)=(B*C)*y := by ac_rfl
  have h3 : A*(D*y)=(A*D)*y := by ac_rfl
  simp only [Int.mul_add,Int.neg_mul]
  rw [h1,h2,h3]; omega

private theorem basis_change (m : Int) (u v : H) (A B C D : Int)
    (hd : A*D-B*C=1) (h : H) :
    basisMem m u v h ↔ basisMem m
      ⟨A*u.i+B*v.i,A*u.j+B*v.j,A*u.k+B*v.k⟩
      ⟨C*u.i+D*v.i,C*u.j+D*v.j,C*u.k+D*v.k⟩ h := by
  constructor
  · apply basisMem_mono (Int.dvd_refl m) _ _ h
    · refine ⟨D,-B,(inv_matrix1 A B C D _ _ hd).symm,
        (inv_matrix1 A B C D _ _ hd).symm,?_⟩
      change m ∣ u.k-(D*(A*u.k+B*v.k)+(-B)*(C*u.k+D*v.k))
      rw [inv_matrix1 A B C D _ _ hd]; simp
    · refine ⟨-C,A,(inv_matrix2 A B C D _ _ hd).symm,
        (inv_matrix2 A B C D _ _ hd).symm,?_⟩
      change m ∣ v.k-((-C)*(A*u.k+B*v.k)+A*(C*u.k+D*v.k))
      rw [inv_matrix2 A B C D _ _ hd]; simp
  · exact basisMem_mono (Int.dvd_refl m) ⟨A,B,rfl,rfl,by simp⟩
      ⟨C,D,rfl,rfl,by simp⟩ h

private theorem basis_congr (m : Int) (u v x y : H)
    (hxi : x.i=u.i) (hxj : x.j=u.j) (hyi : y.i=v.i) (hyj : y.j=v.j)
    (hxk : m ∣ x.k-u.k) (hyk : m ∣ y.k-v.k) (h : H) :
    basisMem m u v h ↔ basisMem m x y h := by
  constructor
  · exact basisMem_mono (Int.dvd_refl m)
      ⟨1,0,by simp [hxi],by simp [hxj],by simpa only [Int.one_mul,Int.zero_mul,Int.add_zero,Int.zero_add,Int.neg_sub] using Int.dvd_neg.mpr hxk⟩
      ⟨0,1,by simp [hyi],by simp [hyj],by simpa only [Int.one_mul,Int.zero_mul,Int.add_zero,Int.zero_add,Int.neg_sub] using Int.dvd_neg.mpr hyk⟩ h
  · exact basisMem_mono (Int.dvd_refl m)
      ⟨1,0,by simpa using hxi,by simpa using hxj,by simpa using hxk⟩
      ⟨0,1,by simpa using hyi,by simpa using hyj,by simpa using hyk⟩ h

/-- The signed raw rhombic lattice is the actual census HNF lattice. -/
theorem rhombMem_iff_memN_signed (c r i : Nat) (s α β : Int)
    (hαβ : α*(r : Int)+β*s=1) (hrs : s.natAbs < r) (hc : 0 < c) (h : H) :
    rhombMem c ((c : Int)*r) ((c : Int)*s) i h ↔
      memN (XShapeGenS c r i s α β hαβ hrs hc) h := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  let A := XGenAS r s α β
  let B := XGenBS r s α β
  let n : Int := XGenNS r s α β
  let d : Int := XGenDS r s
  have hp : A*(r : Int)+B*s=1 := XGenS_Ar_Bs r s α β hαβ
  have hq : A*s+B*(r : Int)=n := XGenS_As_Br r s α β hrs
  have hd : d=(r : Int)*(r : Int)-s*s := XGenS_cast_d r s hrs
  have hdet : A*(r : Int)-B*(-s)=1 := by rw [Int.mul_neg]; omega
  let u : H := ⟨(c : Int)*r,(c : Int)*s,-(i : Int)⟩
  let v : H := ⟨(c : Int)*s,(c : Int)*r,((c : Int)*r)*((c : Int)*s)+(i : Int)⟩
  let x : H := ⟨A*u.i+B*v.i,A*u.j+B*v.j,A*u.k+B*v.k⟩
  let y : H := ⟨(-s)*u.i+(r : Int)*v.i,(-s)*u.j+(r : Int)*v.j,(-s)*u.k+(r : Int)*v.k⟩
  let P := XShapeGenS c r i s α β hαβ hrs hc
  have hxi : x.i=(c : Int) := by
    change A*((c : Int)*r)+B*((c : Int)*s)=(c : Int)
    calc
      _=(c : Int)*(A*(r : Int)+B*s) := by rw [Int.mul_add]; congr 1 <;> ac_rfl
      _=_ := by rw [hp,Int.mul_one]
  have hxj : x.j=(c : Int)*n := by
    change A*((c : Int)*s)+B*((c : Int)*r)=(c : Int)*n
    calc
      _=(c : Int)*(A*s+B*(r : Int)) := by rw [Int.mul_add]; congr 1 <;> ac_rfl
      _=_ := by rw [hq]
  have hyi : y.i=0 := by
    change (-s)*((c : Int)*r)+(r : Int)*((c : Int)*s)=0
    rw [Int.neg_mul]
    have he : s*((c : Int)*r)=(r : Int)*((c : Int)*s) := by ac_rfl
    omega
  have hyj : y.j=(c : Int)*d := by
    change (-s)*((c : Int)*s)+(r : Int)*((c : Int)*r)=(c : Int)*d
    rw [hd,Int.mul_sub,Int.neg_mul]
    have he1 : s*((c : Int)*s)=(c : Int)*(s*s) := by ac_rfl
    have he2 : (r : Int)*((c : Int)*r)=(c : Int)*((r : Int)*r) := by ac_rfl
    omega
  have hxy : (c : Int) ∣ ((c : Int)*r)*((c : Int)*s) := ⟨(r : Int)*((c : Int)*s),by ac_rfl⟩
  have hb1 := intToFinP_dvd_sub c ((B-A)*(i : Int))
  have hb2 := intToFinP_dvd_sub c (((r : Int)+s)*(i : Int))
  have hxk : (c : Int) ∣ (P.t1 : Int)-x.k := by
    have hh := Int.dvd_sub hb1 (dvd_mul_left' hxy B)
    have he : (P.t1 : Int)-x.k =
        ((intToFinP c ((B-A)*(i : Int))).val : Int)-(B-A)*(i : Int)-B*(((c : Int)*r)*((c : Int)*s)) := by
      dsimp [P,XShapeGenS,x,u,v,A,B]
      simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_neg]; omega
    rwa [he]
  have hyk : (c : Int) ∣ (P.t2 : Int)-y.k := by
    have hh := Int.dvd_sub hb2 (dvd_mul_left' hxy (r : Int))
    have he : (P.t2 : Int)-y.k =
        ((intToFinP c (((r : Int)+s)*(i : Int))).val : Int)-((r : Int)+s)*(i : Int)-(r : Int)*(((c : Int)*r)*((c : Int)*s)) := by
      dsimp [P,XShapeGenS,y,u,v]
      simp only [Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg,Int.neg_neg]; omega
    rwa [he]
  change basisMem c u v h ↔ memN P h
  rw [basis_change c u v A B (-s) r hdet h]
  change basisMem c x y h ↔ memN P h
  rw [← basisMem_hnf P h]
  exact basis_congr c x y ⟨P.e11,P.e12,P.t1⟩ ⟨0,P.e22,P.t2⟩
    hxi.symm hxj.symm hyi.symm hyj.symm hxk hyk h

/-- The reflected raw rectangular rows give the mirror census lattice. -/
theorem mirror_basis_iff_memN (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r : Int)+β*(s : Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c) (h : H) :
    basisMem c ⟨(c : Int)*r,-((c : Int)*r),τ⟩ ⟨(c : Int)*s,(c : Int)*s,i⟩ h ↔
      memN (BShapeGenMirror c r s i τ α β hαβ hs hrs hc) h := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  let A := BGenA r s α β-(s : Int)
  let B := BGenB r s α β+(r : Int)
  let n : Int := BGenNMirror r s α β
  let d : Int := BGenD r s
  have hp : A*(r : Int)+B*(s : Int)=1 := BGenM_Ar_Bs r s α β hαβ
  have hN1 : 1 ≤ BGenN r s α β := by
    have h1 := BGen_Ar_Bs r s α β hαβ
    have h2 := BGen_Ar_sub_Bs r s α β hs hrs
    omega
  have hq : -A*(r : Int)+B*(s : Int)=n := by
    have h1 := BGenM_Ar_sub_Bs r s α β hs hrs
    have h2 := BGenNMirror_eq α β hs hrs hN1
    change A*(r : Int)-B*(s : Int)=(BGenN r s α β : Int)-(BGenD r s : Int) at h1
    have hle := Nat.le_of_lt (BGenN_lt_D α β hs hrs)
    have hn : n=(BGenD r s : Int)-(BGenN r s α β : Int) := by
      dsimp [n]; rw [h2,Int.natCast_sub hle]
    rw [Int.neg_mul]; omega
  have hd : d=2*(r : Int)*(s : Int) := BGen_cast_d r s
  have hdet : A*(r : Int)-B*(-(s : Int))=1 := by rw [Int.mul_neg]; omega
  let u : H := ⟨(c : Int)*r,-((c : Int)*r),τ⟩
  let v : H := ⟨(c : Int)*s,(c : Int)*s,i⟩
  let x : H := ⟨A*u.i+B*v.i,A*u.j+B*v.j,A*u.k+B*v.k⟩
  let y : H := ⟨(-(s : Int))*u.i+(r : Int)*v.i,(-(s : Int))*u.j+(r : Int)*v.j,(-(s : Int))*u.k+(r : Int)*v.k⟩
  let P := BShapeGenMirror c r s i τ α β hαβ hs hrs hc
  have hxi : x.i=(c : Int) := by
    change A*((c : Int)*r)+B*((c : Int)*s)=(c : Int)
    calc
      _=(c : Int)*(A*(r : Int)+B*(s : Int)) := by rw [Int.mul_add]; congr 1 <;> ac_rfl
      _=_ := by rw [hp,Int.mul_one]
  have hxj : x.j=(c : Int)*n := by
    change A*(-((c : Int)*r))+B*((c : Int)*s)=(c : Int)*n
    calc
      _=(c : Int)*(-A*(r : Int)+B*(s : Int)) := by
        simp only [Int.mul_add,Int.mul_neg,Int.neg_mul]
        have h1 : A*((c : Int)*r)=(c : Int)*(A*(r : Int)) := by ac_rfl
        have h2 : B*((c : Int)*s)=(c : Int)*(B*(s : Int)) := by ac_rfl
        omega
      _=_ := by rw [hq]
  have hyi : y.i=0 := by
    change (-(s : Int))*((c : Int)*r)+(r : Int)*((c : Int)*s)=0
    rw [Int.neg_mul]
    have he : (s : Int)*((c : Int)*r)=(r : Int)*((c : Int)*s) := by ac_rfl
    omega
  have hyj : y.j=(c : Int)*d := by
    change (-(s : Int))*(-((c : Int)*r))+(r : Int)*((c : Int)*s)=(c : Int)*d
    rw [hd,Int.neg_mul,Int.mul_neg,Int.neg_neg]
    have h1 : (s : Int)*((c : Int)*r)=(r : Int)*((c : Int)*s) := by ac_rfl
    have h2 : (c : Int)*(2*(r : Int)*(s : Int))=2*((r : Int)*((c : Int)*s)) := by ac_rfl
    omega
  have hxk : (c : Int) ∣ (P.t1 : Int)-x.k := intToFinP_dvd_sub c (A*(τ : Int)+B*(i : Int))
  have hyk : (c : Int) ∣ (P.t2 : Int)-y.k := by
    have hb := intToFinP_dvd_sub c ((r : Int)*(i : Int)-(s : Int)*(τ : Int))
    have he : (P.t2 : Int)-y.k =
        ((intToFinP c ((r : Int)*(i : Int)-(s : Int)*(τ : Int))).val : Int)-((r : Int)*(i : Int)-(s : Int)*(τ : Int)) := by
      dsimp [P,BShapeGenMirror,y,u,v]; rw [Int.neg_mul]; omega
    rwa [he]
  change basisMem c u v h ↔ memN P h
  rw [basis_change c u v A B (-(s : Int)) r hdet h]
  change basisMem c x y h ↔ memN P h
  rw [← basisMem_hnf P h]
  exact basis_congr c x y ⟨P.e11,P.e12,P.t1⟩ ⟨0,P.e22,P.t2⟩
    hxi.symm hxj.symm hyi.symm hyj.symm hxk hyk h

/-- Reversing the radii exchanges the raw rows and their twists. -/
theorem rectMem_iff_memN_reversed (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r : Int)+β*(s : Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c) (h : H) :
    rectMem c ((c : Int)*s) ((c : Int)*r) τ i h ↔
      memN (BShapeGenMirror c r s τ i α β hαβ hs hrs hc) h := by
  rw [← mirror_basis_iff_memN c r s τ i α β hαβ hs hrs hc h]
  constructor <;> rintro ⟨A,B,h1,h2,hk⟩ <;>
    exact ⟨B,A,by dsimp only at *; omega,by dsimp only at *; omega,by dsimp only at *; simpa only [Int.add_comm] using hk⟩

/-- The equal-radius rectangle has the square census HNF. -/
theorem rectMem_iff_memN_square (c τ i : Nat) (hc : 0 < c) (h : H) :
    rectMem c c c τ i h ↔ memN (BShape c τ i hc) h := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  let P := BShape c τ i hc
  have hb1 := intToFinP_dvd_sub c (τ : Int)
  have hb2 := intToFinP_dvd_sub c ((τ : Int)-(i : Int))
  rw [← basisMem_hnf P h]
  constructor
  · apply basisMem_mono (Int.dvd_refl (c : Int)) _ _ h
    · refine ⟨1,0,?_,?_,?_⟩
      · simp [P,BShape]
      · simp [P,BShape]
      · simpa only [P,BShape,Int.one_mul,Int.zero_mul,Int.add_zero,Int.neg_sub] using Int.dvd_neg.mpr hb1
    · refine ⟨1,-1,?_,?_,?_⟩
      · simp only [P,BShape,Int.one_mul,Int.neg_one_mul]; omega
      · simp only [P,BShape,Int.natCast_mul,Int.one_mul,Int.neg_one_mul]; omega
      · have hh := Int.dvd_sub hb2 hb1
        have he : (i : Int)-(1*(P.t1 : Int)+(-1)*(P.t2 : Int)) =
            (((intToFinP c ((τ : Int)-(i : Int))).val : Int)-((τ : Int)-(i : Int)))-
            (((intToFinP c (τ : Int)).val : Int)-(τ : Int)) := by
          dsimp [P,BShape]; omega
        change (c : Int) ∣ (i : Int)-(1*(P.t1 : Int)+(-1)*(P.t2 : Int))
        rwa [he]
  · apply basisMem_mono (Int.dvd_refl (c : Int)) _ _ h
    · exact ⟨1,0,by simp [P,BShape],by simp [P,BShape],by simpa [P,BShape] using hb1⟩
    · refine ⟨1,-1,?_,?_,?_⟩
      · simp only [P,BShape,Int.one_mul,Int.neg_one_mul]; omega
      · simp only [P,BShape,Int.natCast_mul,Int.one_mul,Int.neg_one_mul,Int.mul_neg]; omega
      · simpa only [P,BShape,Int.one_mul,Int.neg_one_mul,Int.add_neg_eq_sub] using hb2

/-- Normalize arbitrary rectangular twists through their actual modular residues. -/
theorem rectMem_mod_twists (c : Nat) [NeZero c] (a b τ i : Int) (h : H) :
    rectMem c a b τ i h ↔ rectMem c a b (intToFinP c τ).val (intToFinP c i).val h :=
  basis_congr c ⟨a,a,τ⟩ ⟨b,-b,i⟩
    ⟨a,a,(intToFinP c τ).val⟩ ⟨b,-b,(intToFinP c i).val⟩
    rfl rfl rfl rfl (intToFinP_dvd_sub c τ) (intToFinP_dvd_sub c i) h

/-- Normalizing the rhombic twist preserves both cocycle-corrected row residues. -/
theorem rhombMem_mod_twist (c : Nat) [NeZero c] (x y t : Int) (h : H) :
    rhombMem c x y t h ↔ rhombMem c x y (intToFinP c t).val h := by
  apply basis_congr c ⟨x,y,-t⟩ ⟨y,x,x*y+t⟩
    ⟨x,y,-((intToFinP c t).val : Int)⟩ ⟨y,x,x*y+(intToFinP c t).val⟩ rfl rfl rfl rfl _ _ h
  · have hh := Int.dvd_neg.mpr (intToFinP_dvd_sub c t)
    have he : -((intToFinP c t).val : Int)-(-t) = -(((intToFinP c t).val : Int)-t) := by omega
    rwa [he]
  · have he : x*y+((intToFinP c t).val : Int)-(x*y+t)=((intToFinP c t).val : Int)-t := by omega
    rw [he]
    exact intToFinP_dvd_sub c t

end Census.QC
