/-
# Extraspecial.Algebra — group laws on `X k n` via the `reduce`/`lift` bridge

Self-contained.  No Mathlib (core Lean 4 only).

This packet transports the group laws of the integer cover `H k` (`Cover.lean`,
packet 3a) to the finite quotient `X k n`, using the section `lift : X k n → H k`
and the multiplicative reduction `reduce k n : H k → X k n`.  The pattern is the
rank-`k` generalization of the rank-1 `Heisenberg.Q.QAlgebra` bridge: `lift` is a
section of `reduce` (`reduce_lift`), so composing with `reduce_mul` carries
associativity, the unit laws, and inverses across, with **no** finite-coordinate
carry arithmetic.  The inverse on `X k n` is `reduce ∘ H.inv ∘ lift`.
-/

import Extraspecial.Cover

namespace Extraspecial

/-! ### The `reduce`/`lift` product bridge -/

/-- `reduce` of a product of two lifts is the underlying product (the homomorphism
property composed with the section identity). -/
theorem reduce_lift_mul (k n : Nat) [NeZero n] (x y : X k n) :
    reduce k n (lift x * lift y) = x * y := by
  rw [reduce_mul, reduce_lift, reduce_lift]

/-! ### Group laws transported from `H k` -/

/-- Associativity on `X k n`, via the `reduce`/`lift` bridge (no carry
arithmetic). -/
theorem mul_assoc_X (k n : Nat) [NeZero n] (x y w : X k n) :
    (x * y) * w = x * (y * w) := by
  calc (x * y) * w
      = (reduce k n (lift x) * reduce k n (lift y)) * reduce k n (lift w) := by
        rw [reduce_lift, reduce_lift, reduce_lift]
    _ = reduce k n ((lift x * lift y) * lift w) := by
        rw [← reduce_mul, ← reduce_mul]
    _ = reduce k n (lift x * (lift y * lift w)) := by rw [H.mul_assoc]
    _ = x * (y * w) := by
        rw [reduce_mul, reduce_mul, reduce_lift, reduce_lift, reduce_lift]

/-- Left identity on `X k n`. -/
theorem one_mul_X (k n : Nat) [NeZero n] (x : X k n) : (1 : X k n) * x = x := by
  calc (1 : X k n) * x
      = reduce k n (1 : H k) * reduce k n (lift x) := by rw [reduce_one, reduce_lift]
    _ = reduce k n ((1 : H k) * lift x) := by rw [← reduce_mul]
    _ = reduce k n (lift x) := by rw [H.one_mul]
    _ = x := by rw [reduce_lift]

/-- Right identity on `X k n`. -/
theorem mul_one_X (k n : Nat) [NeZero n] (x : X k n) : x * (1 : X k n) = x := by
  calc x * (1 : X k n)
      = reduce k n (lift x) * reduce k n (1 : H k) := by rw [reduce_one, reduce_lift]
    _ = reduce k n (lift x * (1 : H k)) := by rw [← reduce_mul]
    _ = reduce k n (lift x) := by rw [H.mul_one]
    _ = x := by rw [reduce_lift]

/-! ### Inverses on `X k n` transported from `H k` -/

/-- The inverse of `x : X k n` is the reduction of the `H`-inverse of its lift. -/
def invX (k n : Nat) [NeZero n] (x : X k n) : X k n := reduce k n (H.inv (lift x))

/-- Left inverse on `X k n`, via the `reduce`/`lift` bridge. -/
theorem invX_mul (k n : Nat) [NeZero n] (x : X k n) : invX k n x * x = 1 := by
  unfold invX
  calc reduce k n (H.inv (lift x)) * x
      = reduce k n (H.inv (lift x)) * reduce k n (lift x) := by rw [reduce_lift]
    _ = reduce k n (H.inv (lift x) * lift x) := by rw [← reduce_mul]
    _ = reduce k n (1 : H k) := by rw [H.inv_mul_self]
    _ = 1 := by rw [reduce_one]

/-- Right inverse on `X k n`, via the `reduce`/`lift` bridge. -/
theorem mul_invX (k n : Nat) [NeZero n] (x : X k n) : x * invX k n x = 1 := by
  unfold invX
  calc x * reduce k n (H.inv (lift x))
      = reduce k n (lift x) * reduce k n (H.inv (lift x)) := by rw [reduce_lift]
    _ = reduce k n (lift x * H.inv (lift x)) := by rw [← reduce_mul]
    _ = reduce k n (1 : H k) := by rw [H.mul_inv_self]
    _ = 1 := by rw [reduce_one]

/-! ### Left cancellation -/

/-- Left cancellation on `X k n`: `x * y = x * w → y = w`. -/
theorem left_cancel_X (k n : Nat) [NeZero n] {x y w : X k n} (h : x * y = x * w) :
    y = w := by
  calc y
      = (1 : X k n) * y := by rw [one_mul_X]
    _ = (invX k n x * x) * y := by rw [invX_mul]
    _ = invX k n x * (x * y) := by rw [mul_assoc_X]
    _ = invX k n x * (x * w) := by rw [h]
    _ = (invX k n x * x) * w := by rw [mul_assoc_X]
    _ = (1 : X k n) * w := by rw [invX_mul]
    _ = w := by rw [one_mul_X]

/-! ### Evaluation of a directed generator -/

/-- Evaluate a directed black generator `Step k` to its element of `X k n`. -/
def evalStep {k n : Nat} [NeZero n] : Step k → X k n
  | Step.Ap i => A i
  | Step.Am i => invX k n (A i)
  | Step.Cp i => C i
  | Step.Cm i => invX k n (C i)

end Extraspecial
