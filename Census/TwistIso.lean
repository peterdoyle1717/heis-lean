import Census.BasisLattice

namespace Census.QC

open Heisenberg

/-- Keep the plane and central period, and reverse both twists. -/
def oppositeShape (P : Shape) : Shape :=
  { P with
    t1 := (intToFinP P.m (-(P.t1 : Int))).val
    t2 := (intToFinP P.m (-(P.t2 : Int))).val
    t1_lt := (intToFinP P.m (-(P.t1 : Int))).isLt
    t2_lt := (intToFinP P.m (-(P.t2 : Int))).isLt }

theorem memN_opposite (P : Shape) (h : H) :
    memN P h ↔ memN (oppositeShape P) (iotaH h) := by
  let tx := ((oppositeShape P).t1 : Int)
  let ty := ((oppositeShape P).t2 : Int)
  have hx : (P.m : Int) ∣ tx+(P.t1 : Int) := by
    simpa only [Int.sub_neg] using intToFinP_dvd_sub P.m (-(P.t1 : Int))
  have hy : (P.m : Int) ∣ ty+(P.t2 : Int) := by
    simpa only [Int.sub_neg] using intToFinP_dvd_sub P.m (-(P.t2 : Int))
  constructor
  · rintro ⟨a,b,hi,hj,ht⟩
    refine ⟨-a,-b,?_,?_,?_⟩
    · change -h.i = (-a)*(P.e11 : Int)
      rw [hi,Int.neg_mul]
    · change -h.j = (-a)*(P.e12 : Int)+(-b)*(P.e22 : Int)
      rw [hj,Int.neg_mul,Int.neg_mul]; omega
    · change (P.m : Int) ∣ h.k-((-a)*tx+(-b)*ty)
      have hd := Int.dvd_add (Int.dvd_add ht (dvd_mul_left' hx a)) (dvd_mul_left' hy b)
      have he : h.k-((-a)*tx+(-b)*ty) =
          (h.k-(a*(P.t1 : Int)+b*(P.t2 : Int)))+a*(tx+(P.t1 : Int))+b*(ty+(P.t2 : Int)) := by
        simp only [Int.neg_mul,Int.mul_add]; omega
      rwa [he]
  · rintro ⟨a,b,hi,hj,ht⟩
    change -h.i = a*(P.e11 : Int) at hi
    change -h.j = a*(P.e12 : Int)+b*(P.e22 : Int) at hj
    change (P.m : Int) ∣ h.k-(a*tx+b*ty) at ht
    refine ⟨-a,-b,?_,?_,?_⟩
    · rw [Int.neg_mul]; omega
    · rw [Int.neg_mul,Int.neg_mul]; omega
    · have hd := Int.dvd_add (Int.dvd_add ht (dvd_mul_left' hx a)) (dvd_mul_left' hy b)
      have he : h.k-((-a)*(P.t1 : Int)+(-b)*(P.t2 : Int)) =
          (h.k-(a*tx+b*ty))+a*(tx+(P.t1 : Int))+b*(ty+(P.t2 : Int)) := by
        simp only [Int.neg_mul,Int.mul_add]; omega
      rwa [he]

/-- Descend the ambient antipode between two lattices it identifies. -/
def iotaBetween (P R : Shape) (_hN : ∀ h, memN P h ↔ memN R (iotaH h))
    (p : QC P) : QC R := reduceC R (iotaH (liftC p))

theorem iotaBetween_reduce (P R : Shape) (hN : ∀ h, memN P h ↔ memN R (iotaH h))
    (h : H) : iotaBetween P R hN (reduceC P h) = reduceC R (iotaH h) := by
  apply reduceC_eq_of_memN_diff
  rw [← iotaH_inv,← iotaH_mul]
  apply (hN _).mp
  apply memN_of_reduceC_eq
  exact reduceC_liftC _

theorem iotaBetween_mul (P R : Shape) (hN : ∀ h, memN P h ↔ memN R (iotaH h))
    (p q : QC P) : iotaBetween P R hN (p*q) = iotaBetween P R hN p * iotaBetween P R hN q := by
  rw [mul_def,iotaBetween_reduce,iotaH_mul,reduceC_mul]
  rfl

theorem iotaBetween_one (P R : Shape) (hN : ∀ h, memN P h ↔ memN R (iotaH h)) :
    iotaBetween P R hN 1 = 1 := by
  change reduceC R (iotaH (liftC 1)) = 1
  rw [liftC_one,iotaH_one,reduceC_one]

theorem iotaBetween_step (P R : Shape) (hN : ∀ h, memN P h ↔ memN R (iotaH h))
    (s : Step) : iotaBetween P R hN (evalStepC P s) = evalStepC R s.inv := by
  change iotaBetween P R hN (reduceC P (evalStepH s)) = _
  rw [iotaBetween_reduce,iotaH_evalStepH]
  rfl

theorem iota_reverse_lattice (P R : Shape) (hN : ∀ h, memN P h ↔ memN R (iotaH h))
    (h : H) : memN R h ↔ memN P (iotaH h) := by
  simpa only [iotaH_involutive] using (hN (iotaH h)).symm

theorem iotaBetween_roundtrip (P R : Shape) (hN : ∀ h, memN P h ↔ memN R (iotaH h))
    (p : QC P) :
    iotaBetween R P (iota_reverse_lattice P R hN) (iotaBetween P R hN p) = p := by
  change iotaBetween R P _ (reduceC R (iotaH (liftC p))) = p
  rw [iotaBetween_reduce,iotaH_involutive,reduceC_liftC]

theorem iotaBetween_adj (P R : Shape) (hN : ∀ h, memN P h ↔ memN R (iotaH h))
    {p q : QC P} (h : blackAdjC P p q) :
    blackAdjC R (iotaBetween P R hN p) (iotaBetween P R hN q) := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨s.inv,by rw [iotaBetween_mul,iotaBetween_step]⟩

theorem iotaBetween_adj_iff (P R : Shape) (hN : ∀ h, memN P h ↔ memN R (iotaH h))
    (p q : QC P) : blackAdjC P p q ↔ blackAdjC R (iotaBetween P R hN p) (iotaBetween P R hN q) := by
  refine ⟨iotaBetween_adj P R hN,?_⟩
  intro h
  have hd := iotaBetween_adj R P (iota_reverse_lattice P R hN) h
  rwa [iotaBetween_roundtrip,iotaBetween_roundtrip] at hd

def oppositeTo (P : Shape) : QC P → QC (oppositeShape P) := iotaBetween P _ (memN_opposite P)
def oppositeFrom (P : Shape) : QC (oppositeShape P) → QC P :=
  iotaBetween _ P (iota_reverse_lattice P _ (memN_opposite P))

theorem opposite_roundtrips (P : Shape) :
    (∀ p, oppositeFrom P (oppositeTo P p) = p) ∧
    (∀ q, oppositeTo P (oppositeFrom P q) = q) := by
  constructor
  · exact iotaBetween_roundtrip P _ _
  · intro q
    change iotaBetween P _ _ (reduceC P (iotaH (liftC q))) = q
    rw [iotaBetween_reduce,iotaH_involutive,reduceC_liftC]

theorem opposite_mul (P : Shape) (p q : QC P) :
    oppositeTo P (p*q) = oppositeTo P p * oppositeTo P q := iotaBetween_mul _ _ _ p q

theorem opposite_adj_iff (P : Shape) (p q : QC P) :
    blackAdjC P p q ↔ blackAdjC (oppositeShape P) (oppositeTo P p) (oppositeTo P q) :=
  iotaBetween_adj_iff _ _ _ p q

end Census.QC
