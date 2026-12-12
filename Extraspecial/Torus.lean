/-
# Extraspecial.Torus — the torus projection layer (a/c coordinates, central
coordinate dropped)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

This packet introduces the *torus* of `X k n`: the quotient by the central
subgroup, identified with the pair of horizontal-coordinate functions
`(a, c) : (Fin k → Fin n) × (Fin k → Fin n)`.  It defines:

  * the type `Torus k n := (Fin k → Fin n) × (Fin k → Fin n)`;
  * the projection `projT : X k n → Torus k n` (forget `z`);
  * the canonical section `torusLift : Torus k n → X k n` (set `z = 0`);
  * the projection-of-step action `torusStep : Step k → Torus k n → Torus k n`,
    defined coordinatewise by the `.a` / `.c` of `evalStep`.

The two anchor identities are
`projT (x * evalStep s) = torusStep s (projT x)` and the two zero-projection
lemmas `projT (Z k n) = (0, 0)`, `projT (invX k n (Z k n)) = (0, 0)`.  No
adjacency `Bool` is introduced here (deferred to the next torus packet).
-/

import Extraspecial.Basic
import Extraspecial.Algebra
import Extraspecial.Words

namespace Extraspecial

/-! ### The torus type and the projection -/

/-- The torus of `X k n`: the pair of horizontal-coordinate functions.
Order `n^{2k}`. -/
abbrev Torus (k n : Nat) : Type := (Fin k → Fin n) × (Fin k → Fin n)

/-- The torus projection: forget the central coordinate `z`. -/
def projT {k n : Nat} (x : X k n) : Torus k n := (x.a, x.c)

/-- The canonical section: lift a torus point by setting `z = 0`. -/
def torusLift {k n : Nat} [NeZero n] (v : Torus k n) : X k n :=
  ⟨v.1, v.2, (0 : Fin n)⟩

/-- The all-zero torus point `((fun _ => 0), (fun _ => 0))`.  This is the
projection of both `Z k n` and `invX k n (Z k n)` (any element of the central
subgroup projects to it). -/
def torusZero (k n : Nat) [NeZero n] : Torus k n :=
  ((fun _ => (0 : Fin n)), (fun _ => (0 : Fin n)))

/-- `projT` is a left inverse of `torusLift`. -/
theorem projT_lift {k n : Nat} [NeZero n] (v : Torus k n) :
    projT (torusLift v) = v := by
  rfl

/-! ### The torus step action and the projection-of-product identity -/

/-- The torus action of a directed black generator `s : Step k`: pointwise
addition of the `.a` / `.c` projections of `evalStep s`.  This is exactly the
projection of right-multiplication by `evalStep s` (`projT_mul_evalStep`). -/
def torusStep {k n : Nat} [NeZero n] (s : Step k) (v : Torus k n) : Torus k n :=
  ((fun j => v.1 j + (evalStep s).a j),
   (fun j => v.2 j + (evalStep s).c j))

/-- **Anchor:** the torus projection intertwines right-multiplication by
`evalStep s` with `torusStep s`.  The `Mul` definition on `X k n` reads
`(x * y).a = fun i => x.a i + y.a i` and `(x * y).c = fun i => x.c i + y.c i`
coordinatewise; the central coordinate gets dropped by `projT`. -/
theorem projT_mul_evalStep {k n : Nat} [NeZero n] (x : X k n) (s : Step k) :
    projT (x * evalStep s) = torusStep s (projT x) := by
  rfl

/-! ### Zero-projection lemmas for the central elements -/

/-- The central generator `Z k n = ⟨0, 0, 1⟩` projects to the zero torus point. -/
theorem projT_Z {k n : Nat} [NeZero n] :
    projT (Z k n) = torusZero k n := by
  rfl

/-- The `H`-inverse of the lift of `Z` has zero horizontal coordinates (the
horizontal part of `H.inv` is just per-block negation of zero), so its reduction
also has zero horizontal coordinates.  Hence the torus projection of
`invX k n (Z k n)` is the zero torus point. -/
theorem projT_invX_Z {k n : Nat} [NeZero k] [NeZero n] :
    projT (invX k n (Z k n)) = torusZero k n := by
  -- Unfold `invX` and compute the `a` and `c` coordinates of the result.
  unfold invX
  -- `reduce k n (H.inv (lift (Z k n)))` has `.a j = intToFin n (-0) = 0` and
  -- similarly for `.c`.  We prove `projT = torusZero` componentwise.
  apply Prod.ext
  · funext j
    -- `.a j = intToFin n (-((Z k n).a j).val) = intToFin n 0 = 0`.
    show intToFin n (-(((0 : Fin n) : Fin n).val : Int)) = (0 : Fin n)
    show intToFin n (- (0 : Int)) = (0 : Fin n)
    exact intToFin_zero n
  · funext j
    show intToFin n (-(((0 : Fin n) : Fin n).val : Int)) = (0 : Fin n)
    show intToFin n (- (0 : Int)) = (0 : Fin n)
    exact intToFin_zero n

end Extraspecial
