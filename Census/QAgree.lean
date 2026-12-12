import Census.XBFamilies
import Heisenberg.Final

/-! The principal quotient `Q n` is the census shape `XShape n 1`.
This bridge is optional: neither library root imports it. -/

namespace Census.QC.Principal

open Heisenberg

variable {n : Nat} [NeZero n]

abbrev shape (n : Nat) [NeZero n] : Shape :=
  XShape n 1 (Nat.pos_of_ne_zero (NeZero.ne n))

def toC (p : Q n) : QC (shape n) := ⟨p.i, p.j, p.k⟩

def fromC (p : QC (shape n)) : Q n := ⟨p.x, p.y, p.t⟩

theorem fromC_toC (p : Q n) : fromC (toC p) = p := rfl

theorem toC_fromC (p : QC (shape n)) : toC (fromC p) = p := rfl

/-- The two reduction formulas agree modulo `n`, including at `n = 1`. -/
theorem toC_reduce (h : H) : toC (Q.reduce n h) = reduceC (shape n) h := by
  apply QC.ext
  · rfl
  · change intToFinP n h.j = intToFinP n (h.j - h.i / (n : Int) * 0)
    rw [Int.mul_zero, Int.sub_zero]
  · change intToFinP n (h.k + h.i / (n : Int) - h.j / (n : Int)) =
      intToFinP n (h.k - h.i / (n : Int) * ((intToFinP n (-1)).val : Int) -
        (h.j - h.i / (n : Int) * 0) / (n : Int) * ((intToFinP n 1).val : Int))
    rw [Int.mul_zero, Int.sub_zero]
    symm
    apply intToFinP_eq_of_dvd_sub
    have ht1 := intToFinP_dvd_sub n (-1)
    have ht2 := intToFinP_dvd_sub n 1
    have hd1 := dvd_mul_left' ht1 (h.i / (n : Int))
    have hd2 := dvd_mul_left' ht2 (h.j / (n : Int))
    have hid :
        (h.k - h.i / (n : Int) * ((intToFinP n (-1)).val : Int) -
          h.j / (n : Int) * ((intToFinP n 1).val : Int)) -
          (h.k + h.i / (n : Int) - h.j / (n : Int)) =
        -(h.i / (n : Int) * (((intToFinP n (-1)).val : Int) - (-1))) -
          h.j / (n : Int) * (((intToFinP n 1).val : Int) - 1) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_neg, Int.mul_one, Int.mul_one]
      omega
    rw [hid]
    exact Int.dvd_sub (Int.dvd_neg.mpr hd1) hd2

theorem toC_mul (p q : Q n) : toC (p * q) = toC p * toC q := by
  have h := congrArg (toC (n := n)) (Q.reduce_mul n (Q.lift p) (Q.lift q))
  rw [Q.reduce_lift, Q.reduce_lift, toC_reduce] at h
  exact h.symm

theorem fromC_mul (p q : QC (shape n)) : fromC (p * q) = fromC p * fromC q := by
  have h := toC_mul (fromC p) (fromC q)
  rw [toC_fromC, toC_fromC] at h
  exact congrArg fromC h.symm

def qStep (n : Nat) [NeZero n] : Step → Q n
  | .Ap => Q.a n
  | .Am => Q.inv (Q.a n)
  | .Cp => Q.c n
  | .Cm => Q.inv (Q.c n)

theorem toC_qStep (s : Step) : toC (qStep n s) = evalStepC (shape n) s := by
  cases s
  · change toC (Q.a n) = reduceC (shape n) H.A
    rw [← Q.reduce_A, toC_reduce]
  · change toC (Q.inv (Q.a n)) = reduceC (shape n) H.A⁻¹
    rw [← Q.reduce_Ainv, toC_reduce]
  · change toC (Q.c n) = reduceC (shape n) H.C
    rw [← Q.reduce_C, toC_reduce]
  · change toC (Q.inv (Q.c n)) = reduceC (shape n) H.C⁻¹
    rw [← Q.reduce_Cinv, toC_reduce]

/-- The coordinate bijection is an isomorphism of the black Cayley graphs. -/
theorem blackAdj_iff (p q : Q n) :
    Q.blackAdjP n p q ↔ blackAdjC (shape n) (toC p) (toC q) := by
  constructor
  · intro h
    have key : ∀ s, q = p * qStep n s → blackAdjC (shape n) (toC p) (toC q) := by
      intro s hs
      exact ⟨s, by rw [hs, toC_mul, toC_qStep]⟩
    rcases h with h | h | h | h
    · exact key .Ap h
    · exact key .Am h
    · exact key .Cp h
    · exact key .Cm h
  · rintro ⟨s, hs⟩
    rw [← toC_qStep, ← toC_mul] at hs
    have hq : q = p * qStep n s := congrArg fromC hs
    cases s
    · exact Or.inl hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (Or.inl hq))
    · exact Or.inr (Or.inr (Or.inr hq))

end Census.QC.Principal
