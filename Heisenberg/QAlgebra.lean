/-
# Heisenberg.QAlgebra — group laws on `Q n` via the `reduce`/`lift` bridge

Self-contained.  No Mathlib.  Core Lean 4 only.

`lift : Q n → H` is the canonical section sending a `Fin n` triple to the
integer triple with the same coordinates.  It is a *section* of `reduce`:
`reduce n (lift q) = q` (`reduce_lift`).  Composing with the homomorphism
property `reduce_mul` transports the associativity and unit laws of `H`
(`H.mul_assoc'`, `H.one_mul'`, `H.mul_one'`) to `Q n`, with **no** carry
arithmetic.
-/

import Heisenberg.Reduce

namespace Heisenberg

namespace Q

variable {n : Nat}

/-! ### The canonical section `lift : Q n → H` -/

/-- Lift a `Fin n` triple to the integer Heisenberg group by casting each
coordinate. -/
def lift [NeZero n] (q : Q n) : H :=
  ⟨(q.i.val : Int), (q.j.val : Int), (q.k.val : Int)⟩

/-- For `v : Fin n`, the `Int`-cast of `v.val` reduces back to `v`:
`(v.val : Int) emod n = v.val` (since `0 ≤ v.val < n`). -/
theorem intToFin_val_lift (n : Nat) [NeZero n] (v : Fin n) :
    intToFin n (v.val : Int) = v := by
  apply Fin.ext
  apply intToFin_val_eq_of_emod
  -- `(v.val : Int).emod n = v.val` because `0 ≤ v.val < n`.
  exact Int.emod_eq_of_lt (Int.natCast_nonneg v.val)
    (by exact_mod_cast v.isLt)

/-- For `v : Fin n`, the `Int`-cast of `v.val` has `ediv n = 0`
(since `0 ≤ v.val < n`). -/
theorem natCast_val_ediv (n : Nat) [NeZero n] (v : Fin n) :
    (v.val : Int) / (n : Int) = 0 := by
  apply Int.ediv_eq_zero_of_lt (Int.natCast_nonneg v.val)
  exact_mod_cast v.isLt

/-! ### `lift` is a section of `reduce` -/

/-- `reduce` recovers the original triple from its lift. -/
theorem reduce_lift (n : Nat) [NeZero n] (q : Q n) : reduce n (lift q) = q := by
  refine Q_ext ?_ ?_ ?_
  · -- i-coordinate: `intToFin n (q.i.val) = q.i`
    show intToFin n (lift q).i = q.i
    show intToFin n (q.i.val : Int) = q.i
    exact intToFin_val_lift n q.i
  · -- j-coordinate
    show intToFin n (lift q).j = q.j
    show intToFin n (q.j.val : Int) = q.j
    exact intToFin_val_lift n q.j
  · -- k-coordinate: the two `ediv` terms vanish, leaving `intToFin n (q.k.val)`.
    show intToFin n ((lift q).k + (lift q).i / (n : Int) - (lift q).j / (n : Int)) = q.k
    show intToFin n ((q.k.val : Int) + (q.i.val : Int) / (n : Int)
        - (q.j.val : Int) / (n : Int)) = q.k
    rw [natCast_val_ediv n q.i, natCast_val_ediv n q.j, Int.add_zero, Int.sub_zero]
    exact intToFin_val_lift n q.k

/-- `lift` sends the identity of `Q n` to the identity of `H`. -/
theorem lift_one (n : Nat) [NeZero n] : lift (Q.one n) = (1 : H) := by
  show (⟨((Q.one n).i.val : Int), ((Q.one n).j.val : Int), ((Q.one n).k.val : Int)⟩ : H)
      = ⟨0, 0, 0⟩
  rfl

/-! ### Group laws transported from `H` -/

/-- Associativity on `Q n`, via the `reduce`/`lift` bridge (no carry
arithmetic). -/
theorem mul_assoc_Q (n : Nat) [NeZero n] (x y z : Q n) :
    (x * y) * z = x * (y * z) := by
  calc (x * y) * z
      = (reduce n (lift x) * reduce n (lift y)) * reduce n (lift z) := by
        rw [reduce_lift, reduce_lift, reduce_lift]
    _ = reduce n ((lift x * lift y) * lift z) := by
        rw [← reduce_mul, ← reduce_mul]
    _ = reduce n (lift x * (lift y * lift z)) := by rw [H.mul_assoc']
    _ = x * (y * z) := by
        rw [reduce_mul, reduce_mul, reduce_lift, reduce_lift, reduce_lift]

/-- Left identity on `Q n`. -/
theorem one_mul_Q (n : Nat) [NeZero n] (x : Q n) : Q.one n * x = x := by
  calc Q.one n * x
      = reduce n (lift (Q.one n)) * reduce n (lift x) := by rw [reduce_lift, reduce_lift]
    _ = reduce n (lift (Q.one n) * lift x) := by rw [← reduce_mul]
    _ = reduce n ((1 : H) * lift x) := by rw [lift_one]
    _ = reduce n (lift x) := by rw [H.one_mul']
    _ = x := by rw [reduce_lift]

/-- Right identity on `Q n`. -/
theorem mul_one_Q (n : Nat) [NeZero n] (x : Q n) : x * Q.one n = x := by
  calc x * Q.one n
      = reduce n (lift x) * reduce n (lift (Q.one n)) := by rw [reduce_lift, reduce_lift]
    _ = reduce n (lift x * lift (Q.one n)) := by rw [← reduce_mul]
    _ = reduce n (lift x * (1 : H)) := by rw [lift_one]
    _ = reduce n (lift x) := by rw [H.mul_one']
    _ = x := by rw [reduce_lift]

/-! ### Inverses on `Q n` transported from `H` -/

/-- The inverse of `x : Q n` is the reduction of the `H`-inverse of its lift. -/
def invQ [NeZero n] (x : Q n) : Q n := reduce n (lift x)⁻¹

/-- Right inverse on `Q n`, via the `reduce`/`lift` bridge. -/
theorem mul_invQ_Q (n : Nat) [NeZero n] (x : Q n) : x * invQ x = Q.one n := by
  unfold invQ
  calc x * reduce n (lift x)⁻¹
      = reduce n (lift x) * reduce n (lift x)⁻¹ := by rw [reduce_lift n x]
    _ = reduce n (lift x * (lift x)⁻¹) := by rw [← reduce_mul]
    _ = reduce n (1 : H) := by rw [H.mul_inv_self']
    _ = Q.one n := by rw [reduce_one]

/-- Left inverse on `Q n`, via the `reduce`/`lift` bridge. -/
theorem invQ_mul_Q (n : Nat) [NeZero n] (x : Q n) : invQ x * x = Q.one n := by
  unfold invQ
  calc reduce n (lift x)⁻¹ * x
      = reduce n (lift x)⁻¹ * reduce n (lift x) := by rw [reduce_lift n x]
    _ = reduce n ((lift x)⁻¹ * lift x) := by rw [← reduce_mul]
    _ = reduce n (1 : H) := by rw [H.inv_mul_self']
    _ = Q.one n := by rw [reduce_one]

/-! ### Left cancellation -/

/-- Left cancellation on `Q n`: `p * x = p * y → x = y`. -/
theorem left_cancel_Q (n : Nat) [NeZero n] (p x y : Q n) (h : p * x = p * y) :
    x = y := by
  calc x
      = Q.one n * x := by rw [one_mul_Q]
    _ = (invQ p * p) * x := by rw [invQ_mul_Q]
    _ = invQ p * (p * x) := by rw [mul_assoc_Q]
    _ = invQ p * (p * y) := by rw [h]
    _ = (invQ p * p) * y := by rw [mul_assoc_Q]
    _ = Q.one n * y := by rw [invQ_mul_Q]
    _ = y := by rw [one_mul_Q]

/-- Left multiplication is injective: `p * x = p * y ↔ x = y`. -/
theorem left_mul_eq_left_mul_iff (n : Nat) [NeZero n] (p x y : Q n) :
    p * x = p * y ↔ x = y :=
  ⟨left_cancel_Q n p x y, fun h => by rw [h]⟩

end Q

end Heisenberg
