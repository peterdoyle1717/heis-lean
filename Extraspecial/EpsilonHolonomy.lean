/-
# Extraspecial.EpsilonHolonomy — ε-holonomy via commutator-square reconstruction (packet 9d-1)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

This packet establishes the rank-`k` commutator-square reconstruction bridge
under a rooted `BlackAut`: the four-step word `[s_d, s_e, s_{opp d}, s_{opp e}]`
evaluates to `Z^{ε d e}`, and a rooted `BlackAut` sends this evaluation to the
analogous evaluation in the image directions.  Combining with `qHolonomy_preserved`
(packet 9c-1) this yields `ε`-preservation up to the rooted-direction map.

The structure of the proof.

  * `evalStep_signedAxis_opposite` — `evalStep (signedAxisStep (opposite d))
    = invX k n (evalStep (signedAxisStep d))`.  The opposite of a signed axis
    is the formal inverse step, and the cover-side identity `H.evalStep_inv`
    together with `reduce_inv` carries that to the finite quotient.

  * `Z_mul_comm` / `invX_Z_mul_comm` / `zEpsPow_mul_comm` — centrality:
    `Z k n` and `invX k n (Z k n)` (and hence `zEpsPow k n e` for every `e`)
    commute with every `x : X k n`.  Direct coordinate verification using
    the explicit `Mul` definition of `X k n`.

  * `commWord d e := [s_d, s_e, s_{opp d}, s_{opp e}]` — the commutator-square
    word.

  * `evalWord_commWord` — the heart of T2.  The four-step product is
    `s_d · s_e · s_d⁻¹ · s_e⁻¹`; one application of
    `commute_epsilon_relation` turns the first two factors into
    `s_e · s_d · zEpsPow ε`, centrality pushes `zEpsPow ε` to the right of
    `s_d⁻¹`, and the two pairs `s_e · s_d · s_d⁻¹ · s_e⁻¹` cancel to `1`.

  * `maps_commWord_by_rootDirMap` — the meaty T3.  Step-by-step
    pinning of the four-edge black-graph walk via `black_neighbor_eq_of_proj`,
    using `axis_iter_preservation`-style projection identities at each step.

  * `epsilonHolonomy_preserved` — T4, obtained by combining T2 and T3.
-/

import Extraspecial.QHolonomy

namespace Extraspecial

/-! ### H1 — `signedAxisStep (opposite d) = invStep (signedAxisStep d)` (definitional) -/

/-- `signedAxisStep` carries `opposite` to the formal inverse step `invStep`.
Direct 4-case split on the signed axis. -/
theorem signedAxisStep_opposite {k : Nat} (d : SignedAxis k) :
    signedAxisStep (opposite d) = invStep (signedAxisStep d) := by
  rcases d with ⟨sd, axd⟩
  cases sd with
  | pos =>
    cases axd with
    | AAxis i => rfl
    | CAxis i => rfl
  | neg =>
    cases axd with
    | AAxis i => rfl
    | CAxis i => rfl

/-! ### H2 — `invX` is involutive -/

/-- The finite inverse is involutive: `invX k n (invX k n x) = x`. -/
theorem invX_invX (k n : Nat) [NeZero n] (x : X k n) :
    invX k n (invX k n x) = x := by
  -- Standard group argument: a = a * 1 = a * (a⁻¹ * a) = (a * a⁻¹) * a = 1 * a = a,
  -- but we need to get from invX (invX x) back to x using the two left-inverse
  -- identities `invX (invX x) * invX x = 1` and `invX x * x = 1`.
  calc invX k n (invX k n x)
      = invX k n (invX k n x) * (1 : X k n) := (mul_one_X k n _).symm
    _ = invX k n (invX k n x) * (invX k n x * x) := by rw [invX_mul]
    _ = (invX k n (invX k n x) * invX k n x) * x := by rw [mul_assoc_X]
    _ = (1 : X k n) * x := by rw [invX_mul]
    _ = x := one_mul_X k n x

/-! ### H3 — the X-side `evalStep` analog of `H.evalStep_inv` -/

/-- `evalStep (invStep s) = invX k n (evalStep s)`.  Bridged from
`H.evalStep_inv` via `reduce_evalStep` and `reduce_inv`. -/
theorem evalStep_invStep {k n : Nat} [NeZero n] (s : Step k) :
    (evalStep (invStep s) : X k n) = invX k n (evalStep s) := by
  -- evalStep (invStep s) = reduce (H.evalStep (invStep s)) = reduce (H.inv (H.evalStep s))
  --                     = invX (reduce (H.evalStep s)) = invX (evalStep s)
  rw [← reduce_evalStep k n (invStep s), H.evalStep_inv, reduce_inv,
      reduce_evalStep]

/-- Combined form: `evalStep (signedAxisStep (opposite d)) = invX k n
(evalStep (signedAxisStep d))`. -/
theorem evalStep_signedAxis_opposite {k n : Nat} [NeZero n] (d : SignedAxis k) :
    (evalStep (signedAxisStep (opposite d)) : X k n)
      = invX k n (evalStep (signedAxisStep d)) := by
  rw [signedAxisStep_opposite, evalStep_invStep]

/-! ### H4 — centrality of `Z k n`, `invX Z k n`, and `zEpsPow` -/

/-- `Z k n` commutes with every `x : X k n`.  Direct coordinate verification:
horizontal coordinates of `Z` are zero, so all cross / carry sums vanish, and
both products reduce to `⟨x.a, x.c, (1 + x.z) % n⟩`. -/
theorem Z_mul_comm (k n : Nat) [NeZero n] (x : X k n) :
    Z k n * x = x * Z k n := by
  -- Both sides have the same .a, .c, .z; we close coordinate-by-coordinate.
  apply X.ext
  · funext j
    show (0 : Fin n) + x.a j = x.a j + 0
    rw [Fin.zero_add, Fin.add_zero]
  · funext j
    show (0 : Fin n) + x.c j = x.c j + 0
    rw [Fin.zero_add, Fin.add_zero]
  · -- z-coordinate at the `.val` level.
    apply Fin.ext
    -- Unfold the `Mul` definition on both sides.  We unfold `(Z * x).z.val` and
    -- `(x * Z).z.val` to their explicit `% n` expressions.
    show ((Z k n).z.val + x.z.val
            + sumFin k (fun i => ((Z k n).a i).val * (x.c i).val)
            + sumFin k (fun i => (((Z k n).a i).val + (x.a i).val) / n)
            + k * n
            - sumFin k (fun i => (((Z k n).c i).val + (x.c i).val) / n)) % n
        = (x.z.val + (Z k n).z.val
            + sumFin k (fun i => (x.a i).val * ((Z k n).c i).val)
            + sumFin k (fun i => ((x.a i).val + ((Z k n).a i).val) / n)
            + k * n
            - sumFin k (fun i => ((x.c i).val + ((Z k n).c i).val) / n)) % n
    -- `Z k n` has `.a = .c = fun _ => 0` definitionally; we unfold those sums.
    have hZa : ∀ i, ((Z k n).a i).val = 0 := fun i => by show ((0 : Fin n).val) = 0; rfl
    have hZc : ∀ i, ((Z k n).c i).val = 0 := fun i => by show ((0 : Fin n).val) = 0; rfl
    have hcross_L : sumFin k (fun i => ((Z k n).a i).val * (x.c i).val) = 0 :=
      sumFin_eq_zero (fun i => by rw [hZa]; exact Nat.zero_mul _)
    have hcross_R : sumFin k (fun i => (x.a i).val * ((Z k n).c i).val) = 0 :=
      sumFin_eq_zero (fun i => by rw [hZc]; exact Nat.mul_zero _)
    have hcarryA_L : sumFin k (fun i => (((Z k n).a i).val + (x.a i).val) / n)
        = sumFin k (fun i => (x.a i).val / n) := by
      have : ∀ i, (((Z k n).a i).val + (x.a i).val) / n = (x.a i).val / n := by
        intro i; rw [hZa]; rw [Nat.zero_add]
      exact congrArg (sumFin k) (funext this)
    have hcarryA_R : sumFin k (fun i => ((x.a i).val + ((Z k n).a i).val) / n)
        = sumFin k (fun i => (x.a i).val / n) := by
      have : ∀ i, ((x.a i).val + ((Z k n).a i).val) / n = (x.a i).val / n := by
        intro i; rw [hZa]; rw [Nat.add_zero]
      exact congrArg (sumFin k) (funext this)
    have hcarryC_L : sumFin k (fun i => (((Z k n).c i).val + (x.c i).val) / n)
        = sumFin k (fun i => (x.c i).val / n) := by
      have : ∀ i, (((Z k n).c i).val + (x.c i).val) / n = (x.c i).val / n := by
        intro i; rw [hZc]; rw [Nat.zero_add]
      exact congrArg (sumFin k) (funext this)
    have hcarryC_R : sumFin k (fun i => ((x.c i).val + ((Z k n).c i).val) / n)
        = sumFin k (fun i => (x.c i).val / n) := by
      have : ∀ i, ((x.c i).val + ((Z k n).c i).val) / n = (x.c i).val / n := by
        intro i; rw [hZc]; rw [Nat.add_zero]
      exact congrArg (sumFin k) (funext this)
    rw [hcross_L, hcross_R, hcarryA_L, hcarryA_R, hcarryC_L, hcarryC_R]
    -- Both sides: ((Z).z.val + x.z.val + 0 + Σ x.a/n + kn - Σ x.c/n) % n
    --             = (x.z.val + (Z).z.val + 0 + Σ x.a/n + kn - Σ x.c/n) % n.
    -- The two numerators differ only by commutativity of the first two summands.
    congr 1
    omega

/-! ### Centrality of `invX (Z k n)` -/

/-- `invX k n (Z k n)` commutes with every `x : X k n`.  Derived from
`Z_mul_comm` by left-multiplying both sides by `invX Z` and right-multiplying
by `invX Z`. -/
theorem invX_Z_mul_comm (k n : Nat) [NeZero n] (x : X k n) :
    invX k n (Z k n) * x = x * invX k n (Z k n) := by
  -- Strategy: invX Z * x = invX Z * x * 1 = invX Z * x * (Z * invX Z)
  --        = invX Z * (x * Z) * invX Z = invX Z * (Z * x) * invX Z
  --        = (invX Z * Z) * x * invX Z = 1 * x * invX Z = x * invX Z.
  calc invX k n (Z k n) * x
      = invX k n (Z k n) * x * (1 : X k n) := (mul_one_X k n _).symm
    _ = invX k n (Z k n) * x * (Z k n * invX k n (Z k n)) := by rw [mul_invX]
    _ = invX k n (Z k n) * (x * (Z k n * invX k n (Z k n))) := by rw [mul_assoc_X]
    _ = invX k n (Z k n) * ((x * Z k n) * invX k n (Z k n)) := by rw [mul_assoc_X]
    _ = invX k n (Z k n) * ((Z k n * x) * invX k n (Z k n)) := by rw [← Z_mul_comm]
    _ = invX k n (Z k n) * (Z k n * (x * invX k n (Z k n))) := by rw [mul_assoc_X]
    _ = (invX k n (Z k n) * Z k n) * (x * invX k n (Z k n)) := by rw [mul_assoc_X]
    _ = (1 : X k n) * (x * invX k n (Z k n)) := by rw [invX_mul]
    _ = x * invX k n (Z k n) := one_mul_X k n _

/-! ### Centrality of `zEpsPow` -/

/-- `zEpsPow k n e` commutes with every `x : X k n`, for every `e : Int`.  Case
split on whether `e = 1`, `e = -1`, or otherwise (in which case `zEpsPow` is
`1`). -/
theorem zEpsPow_mul_comm (k n : Nat) [NeZero n] (e : Int) (x : X k n) :
    zEpsPow k n e * x = x * zEpsPow k n e := by
  unfold zEpsPow
  by_cases h1 : e = 1
  · rw [if_pos h1]; exact Z_mul_comm k n x
  · rw [if_neg h1]
    by_cases hm1 : e = -1
    · rw [if_pos hm1]; exact invX_Z_mul_comm k n x
    · rw [if_neg hm1]
      rw [one_mul_X, mul_one_X]

/-! ### T1 — the commutator-square word -/

/-- The commutator-square word `[s_d, s_e, s_{opp d}, s_{opp e}]`.  Evaluating
this word picks out `zEpsPow (ε d e)` (see `evalWord_commWord`). -/
def commWord {k : Nat} (d e : SignedAxis k) : Word k :=
  [signedAxisStep d, signedAxisStep e,
   signedAxisStep (opposite d), signedAxisStep (opposite e)]

/-! ### T2 — `evalWord (commWord d e) = zEpsPow (ε d e)` -/

/-- **T2.**  The commutator-square word evaluates to `zEpsPow (ε d e)`.

Proof.  Let `sd := evalStep (signedAxisStep d)`, `se := evalStep (signedAxisStep e)`.
Then by `evalStep_signedAxis_opposite`, `evalStep (signedAxisStep (opposite d))
= invX sd` and similarly for `e`.  We compute:

  evalWord (commWord d e)
    = sd * (se * (invX sd * (invX se * 1)))
    = sd * se * invX sd * invX se                          (associate)
    = (se * sd * zEpsPow (ε d e)) * invX sd * invX se      (commute_epsilon_relation)
    = se * sd * (zEpsPow (ε d e) * invX sd) * invX se      (associate)
    = se * sd * (invX sd * zEpsPow (ε d e)) * invX se      (zEpsPow_mul_comm)
    = se * (sd * invX sd) * zEpsPow (ε d e) * invX se      (associate)
    = se * 1 * zEpsPow (ε d e) * invX se                   (mul_invX)
    = se * zEpsPow (ε d e) * invX se                       (mul_one_X)
    = zEpsPow (ε d e) * (se * invX se)                     (zEpsPow_mul_comm + associate)
    = zEpsPow (ε d e) * 1                                  (mul_invX)
    = zEpsPow (ε d e)                                      (mul_one_X).
-/
theorem evalWord_commWord {k n : Nat} [NeZero n] (d e : SignedAxis k) :
    evalWord k n (commWord d e) = zEpsPow k n (epsilon d e) := by
  -- Abbreviate the four edge factors.
  let sd : X k n := evalStep (signedAxisStep d)
  let se : X k n := evalStep (signedAxisStep e)
  -- Identify the opposite-step factors with the inverses.
  have hopd : (evalStep (signedAxisStep (opposite d)) : X k n) = invX k n sd :=
    evalStep_signedAxis_opposite d
  have hope : (evalStep (signedAxisStep (opposite e)) : X k n) = invX k n se :=
    evalStep_signedAxis_opposite e
  -- Unfold `evalWord (commWord d e)` to the explicit product.
  show evalWord k n
        [signedAxisStep d, signedAxisStep e,
         signedAxisStep (opposite d), signedAxisStep (opposite e)]
      = zEpsPow k n (epsilon d e)
  rw [evalWord_cons, evalWord_cons, evalWord_cons, evalWord_cons, evalWord_nil]
  rw [mul_one_X]
  -- Goal: sd * (se * (evalStep (opp d) * evalStep (opp e))) = zEpsPow (ε d e).
  -- Substitute the opposite-step factors for the inverses.
  rw [hopd, hope]
  -- Goal: sd * (se * (invX sd * invX se)) = zEpsPow (ε d e).
  -- The commutator-relation: sd * se = se * sd * zEpsPow (ε d e).
  have hcomm : sd * se = se * sd * zEpsPow k n (epsilon d e) :=
    commute_epsilon_relation k n d e
  -- Compute the chain via algebraic manipulation.
  -- Step A.  Reassociate so `sd * se` is exposed on the left and apply `hcomm`.
  -- Current goal: sd * (se * (invX sd * invX se)) = zEpsPow (ε d e).
  rw [← mul_assoc_X k n sd se (invX k n sd * invX k n se)]
  -- Goal: sd * se * (invX sd * invX se) = zEpsPow (ε d e).
  rw [hcomm]
  -- Goal: se * sd * zEpsPow (ε d e) * (invX sd * invX se) = zEpsPow (ε d e).
  -- Step B.  Move the `zEpsPow (ε d e)` past `invX sd` (centrality).
  rw [mul_assoc_X k n (se * sd) (zEpsPow k n (epsilon d e))
        (invX k n sd * invX k n se)]
  -- Goal: se * sd * (zEpsPow (ε d e) * (invX sd * invX se)) = zEpsPow (ε d e).
  rw [← mul_assoc_X k n (zEpsPow k n (epsilon d e)) (invX k n sd) (invX k n se)]
  -- Goal: se * sd * (zEpsPow (ε d e) * invX sd * invX se) = zEpsPow (ε d e).
  rw [zEpsPow_mul_comm k n (epsilon d e) (invX k n sd)]
  -- Goal: se * sd * (invX sd * zEpsPow (ε d e) * invX se) = zEpsPow (ε d e).
  -- Step C.  Cancel `sd * invX sd`.
  rw [mul_assoc_X k n (invX k n sd) (zEpsPow k n (epsilon d e)) (invX k n se)]
  -- Goal: se * sd * (invX sd * (zEpsPow (ε d e) * invX se)) = zEpsPow (ε d e).
  rw [← mul_assoc_X k n (se * sd) (invX k n sd)
        (zEpsPow k n (epsilon d e) * invX k n se)]
  -- Goal: se * sd * invX sd * (zEpsPow (ε d e) * invX se) = zEpsPow (ε d e).
  rw [mul_assoc_X k n se sd (invX k n sd)]
  -- Goal: se * (sd * invX sd) * (zEpsPow (ε d e) * invX se) = zEpsPow (ε d e).
  rw [mul_invX]
  -- Goal: se * 1 * (zEpsPow (ε d e) * invX se) = zEpsPow (ε d e).
  rw [mul_one_X]
  -- Goal: se * (zEpsPow (ε d e) * invX se) = zEpsPow (ε d e).
  -- Step D.  Move `zEpsPow (ε d e)` past `invX se`, then cancel `se * invX se`.
  rw [zEpsPow_mul_comm k n (epsilon d e) (invX k n se)]
  -- Goal: se * (invX se * zEpsPow (ε d e)) = zEpsPow (ε d e).
  rw [← mul_assoc_X k n se (invX k n se) (zEpsPow k n (epsilon d e))]
  -- Goal: se * invX se * zEpsPow (ε d e) = zEpsPow (ε d e).
  rw [mul_invX]
  -- Goal: 1 * zEpsPow (ε d e) = zEpsPow (ε d e).
  rw [one_mul_X]

/-! ### Torus-side helper: backstepping at a diagonal -/

/-- `torusStep s_{opp d} (torusDiagonal d e) = signedAxisPoint e`.  Use the
symmetric form of the diagonal, then `torusStep_opposite_cancel`. -/
theorem torusStep_opposite_torusDiagonal {k n : Nat} [NeZero n]
    (d e : SignedAxis k) :
    torusStep (signedAxisStep (opposite d)) (torusDiagonal d e : Torus k n)
      = signedAxisPoint e := by
  -- `torusDiagonal d e = torusStep s_d (signedAxisPoint e)` by `torusStep_comm`.
  have hsymm : (torusDiagonal d e : Torus k n)
      = torusStep (signedAxisStep d) (signedAxisPoint e) := by
    show torusStep (signedAxisStep e) (signedAxisPoint d)
        = torusStep (signedAxisStep d) (signedAxisPoint e)
    unfold signedAxisPoint
    exact torusStep_comm _ _ _
  rw [hsymm]
  exact torusStep_opposite_cancel d (signedAxisPoint e)

/-- `torusStep s_{opp e} (signedAxisPoint e) = torusZero`.  Direct consequence
of `torusStep_opposite_cancel`. -/
theorem torusStep_opposite_signedAxisPoint_self {k n : Nat} [NeZero n]
    (e : SignedAxis k) :
    torusStep (signedAxisStep (opposite e)) (signedAxisPoint e : Torus k n)
      = torusZero k n := by
  -- `signedAxisPoint e = torusStep s_e torusZero` by definition.
  show torusStep (signedAxisStep (opposite e))
        (torusStep (signedAxisStep e) (torusZero k n)) = torusZero k n
  exact torusStep_opposite_cancel e (torusZero k n)

/-! ### T3 — degenerate `commWord` simplifications -/

/-- **Algebraic collapse: `commWord d d` evaluates to `1`.**

`evalWord [s_d, s_d, s_{opp d}, s_{opp d}] = sd * sd * invX sd * invX sd
= sd * (sd * invX sd) * invX sd = sd * 1 * invX sd = sd * invX sd = 1`. -/
theorem evalWord_commWord_diagonal_eq_one {k n : Nat} [NeZero n]
    (d : SignedAxis k) : evalWord k n (commWord d d) = (1 : X k n) := by
  let sd : X k n := evalStep (signedAxisStep d)
  have hopd : (evalStep (signedAxisStep (opposite d)) : X k n) = invX k n sd :=
    evalStep_signedAxis_opposite d
  show evalWord k n
        [signedAxisStep d, signedAxisStep d,
         signedAxisStep (opposite d), signedAxisStep (opposite d)]
      = (1 : X k n)
  rw [evalWord_cons, evalWord_cons, evalWord_cons, evalWord_cons, evalWord_nil]
  rw [mul_one_X]
  rw [hopd]
  -- Goal: sd * (sd * (invX sd * invX sd)) = 1.
  -- Cancel inside-out: collapse `sd * (invX sd * invX sd)` to `invX sd`, then
  -- `sd * invX sd = 1`.
  rw [← mul_assoc_X k n sd (invX k n sd) (invX k n sd)]
  -- Goal: sd * ((sd * invX sd) * invX sd) = 1.
  rw [mul_invX]
  -- Goal: sd * (1 * invX sd) = 1.
  rw [one_mul_X]
  -- Goal: sd * invX sd = 1.
  exact mul_invX k n sd

/-- **Algebraic collapse: `commWord d (opposite d)` evaluates to `1`.**

`evalWord [s_d, s_{opp d}, s_{opp d}, s_d] = sd * invX sd * invX sd * sd
= sd * (invX sd * (invX sd * sd)) = sd * (invX sd * 1) = sd * invX sd = 1`. -/
theorem evalWord_commWord_opposite_eq_one {k n : Nat} [NeZero n]
    (d : SignedAxis k) :
    evalWord k n (commWord d (opposite d)) = (1 : X k n) := by
  let sd : X k n := evalStep (signedAxisStep d)
  have hopd : (evalStep (signedAxisStep (opposite d)) : X k n) = invX k n sd :=
    evalStep_signedAxis_opposite d
  have hoppd : (evalStep (signedAxisStep (opposite (opposite d))) : X k n)
      = sd := by
    rw [opposite_opposite]
  show evalWord k n
        [signedAxisStep d, signedAxisStep (opposite d),
         signedAxisStep (opposite d), signedAxisStep (opposite (opposite d))]
      = (1 : X k n)
  rw [evalWord_cons, evalWord_cons, evalWord_cons, evalWord_cons, evalWord_nil]
  rw [mul_one_X]
  rw [hopd, hoppd]
  -- Goal: sd * (invX sd * (invX sd * sd)) = 1.
  rw [invX_mul]
  rw [mul_one_X]
  exact mul_invX k n sd

/-! ### T3 — `maps_commWord_by_rootDirMap` -/

/-- **T3: commutator-square reconstruction.**  For a rooted `BlackAut` φ at
`n ≥ 5`, φ sends `evalWord (commWord d e)` to `evalWord (commWord (dM d)
(dM e))`, where `dM = rootDirMap (toTorusAut φ) ...`.

Proof outline.  Let `F = toTorusAut φ`, `dM = rootDirMap F`.  Split into
nondegenerate (`d ≠ e` and `e ≠ opposite d`) and degenerate cases.

* **Degenerate `d = e`.**  Both sides equal `1` by `evalWord_commWord_diagonal_eq_one`.
* **Degenerate `e = opposite d`.**  Both sides equal `1` by
  `evalWord_commWord_opposite_eq_one` (RHS uses `rootDirMap_preserves_opposite`
  to identify `dM (opposite d) = opposite (dM d)`).
* **Nondegenerate.**  The four-edge black-graph walk
    `1 → sd → sd · se → sd · se · invX sd → sd · se · invX sd · invX se`
  has images
    `1 → sd' → sd' · se' → sd' · se' · invX sd' → sd' · se' · invX sd' · invX se'`
  identified one edge at a time by `black_neighbor_eq_of_proj`.  The matching
  projections are:
  - Edge 1: `projT (φ sd) = signedAxisPoint (dM d) = torusStep s_{dM d} torusZero`
    via `rootDirMap_spec`.
  - Edge 2: `projT (φ (sd·se)) = F (torusDiagonal d e) = torusDiagonal (dM d) (dM e)
    = torusStep s_{dM e} (signedAxisPoint (dM d))` via `torusMap_diagonal`
    (uses the nondegenerate hypothesis).
  - Edge 3: `projT (φ (sd·se·invX sd)) = F (signedAxisPoint e) = signedAxisPoint (dM e)
    = torusStep s_{opp (dM d)} (torusDiagonal (dM d) (dM e))`, where the first
    step is `torusStep_opposite_torusDiagonal` applied at `(d, e)` and pulled
    through `F` via `rootDirMap_spec`.
  - Edge 4: `projT (φ (sd·se·invX sd·invX se)) = F (torusZero) = torusZero
    = torusStep s_{opp (dM e)} (signedAxisPoint (dM e))` by
    `torusStep_opposite_signedAxisPoint_self` at `dM e`. -/
theorem maps_commWord_by_rootDirMap
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) (hroot : IsRooted φ)
    (d e : SignedAxis k) :
    φ.toFun (evalWord k n (commWord d e)) =
      evalWord k n
        (commWord
          (rootDirMap (BlackAut.toTorusAut hn φ)
            (BlackAut.toTorusAut_rooted hn hroot) hn d)
          (rootDirMap (BlackAut.toTorusAut hn φ)
            (BlackAut.toTorusAut_rooted hn hroot) hn e)) := by
  -- Abbreviate.
  let F : TorusAut k n := BlackAut.toTorusAut hn φ
  let hF : F.Rooted := BlackAut.toTorusAut_rooted hn hroot
  let dM : SignedAxis k → SignedAxis k := fun x => rootDirMap F hF hn x
  -- We split on the (d, e) configuration.
  by_cases hde : d = e
  · -- Degenerate: `d = e`, so `commWord d e = commWord d d` and image is also `commWord (dM d) (dM d)`.
    subst hde
    rw [evalWord_commWord_diagonal_eq_one]
    rw [hroot]
    exact (evalWord_commWord_diagonal_eq_one (dM d)).symm
  · by_cases hne_opp : e = opposite d
    · -- Degenerate: `e = opposite d`, so `commWord d e = commWord d (opp d)` and
      -- image is `commWord (dM d) (dM (opp d)) = commWord (dM d) (opposite (dM d))`.
      subst hne_opp
      rw [evalWord_commWord_opposite_eq_one]
      rw [hroot]
      -- RHS: evalWord (commWord (dM d) (dM (opposite d))).
      -- `dM (opposite d) = opposite (dM d)` by `rootDirMap_preserves_opposite`.
      rw [rootDirMap_preserves_opposite F hF hn d]
      exact (evalWord_commWord_opposite_eq_one (dM d)).symm
    · -- Nondegenerate: `d ≠ e` and `e ≠ opposite d`.  The four-step pinning.
      -- Names for the four edges and their image directions.
      let s_d : Step k := signedAxisStep d
      let s_e : Step k := signedAxisStep e
      let s_opd : Step k := signedAxisStep (opposite d)
      let s_ope : Step k := signedAxisStep (opposite e)
      let s_dM_d : Step k := signedAxisStep (dM d)
      let s_dM_e : Step k := signedAxisStep (dM e)
      let s_opdM_d : Step k := signedAxisStep (opposite (dM d))
      let s_opdM_e : Step k := signedAxisStep (opposite (dM e))
      let sd : X k n := evalStep s_d
      let se : X k n := evalStep s_e
      let sd' : X k n := evalStep s_dM_d
      let se' : X k n := evalStep s_dM_e
      -- The opposite-edge identifications.
      have hopd_X : (evalStep s_opd : X k n) = invX k n sd :=
        evalStep_signedAxis_opposite d
      have hope_X : (evalStep s_ope : X k n) = invX k n se :=
        evalStep_signedAxis_opposite e
      have hopdM_d_X : (evalStep s_opdM_d : X k n) = invX k n sd' :=
        evalStep_signedAxis_opposite (dM d)
      have hopdM_e_X : (evalStep s_opdM_e : X k n) = invX k n se' :=
        evalStep_signedAxis_opposite (dM e)
      -- The four edge endpoints, both source-side and image-side.
      -- p_0 = 1, p_1 = sd, p_2 = sd*se, p_3 = sd*se*invX sd, p_4 = sd*se*invX sd*invX se.
      -- q_0 = 1, q_1 = sd', q_2 = sd'*se', q_3 = sd'*se'*invX sd', q_4 = sd'*se'*invX sd'*invX se'.
      -- Each step traces a black edge `p_i → p_{i+1} = p_i * evalStep s_{...}`.

      -- Edge 1: 1 → sd.
      let p1 : X k n := sd
      let q1 : X k n := sd'
      have hadj1 : blackAdjP k n (1 : X k n) p1 := ⟨s_d, by show p1 = 1 * evalStep s_d; rw [one_mul_X]⟩
      have hadjQ1 : blackAdjP k n (φ.toFun (1 : X k n)) (φ.toFun p1) :=
        (φ.map_black 1 p1).mp hadj1
      -- Edge 1: projection identity.
      have hproj1 : projT (φ.toFun p1 : X k n)
          = torusStep s_dM_d (projT (φ.toFun (1 : X k n))) := by
        -- projT (φ p1) = torusMap φ (projT p1) = F (projT sd) = F (signedAxisPoint d)
        --             = signedAxisPoint (dM d) = torusStep s_dM_d torusZero
        --             = torusStep s_dM_d (projT 1) = torusStep s_dM_d (projT (φ 1)).
        rw [← torusMap_proj hn φ]
        -- Goal: F (projT p1) = torusStep s_dM_d (projT (φ 1)).
        show F.toFun (projT (sd : X k n)) = torusStep s_dM_d (projT (φ.toFun (1 : X k n)))
        rw [hroot]
        -- Goal: F (projT sd) = torusStep s_dM_d (projT 1).
        have hp1 : projT (sd : X k n) = signedAxisPoint d := by
          show projT (evalStep s_d : X k n) = signedAxisPoint d
          exact projT_evalStep_signedAxis d
        rw [hp1]
        -- Goal: F (signedAxisPoint d) = torusStep s_dM_d (projT 1).
        rw [rootDirMap_spec F hF hn d]
        -- Goal: signedAxisPoint (dM d) = torusStep s_dM_d (projT 1).
        show signedAxisPoint (dM d) = torusStep s_dM_d (projT (1 : X k n))
        -- projT 1 = torusZero by definitional equality.
        rfl
      -- Edge 1: φ p1 = φ 1 * evalStep s_dM_d = 1 * sd' = sd'.
      have hφ1 : φ.toFun p1 = q1 := by
        have := black_neighbor_eq_of_proj hn hadjQ1 hproj1
        -- this : φ p1 = φ 1 * evalStep s_dM_d.
        rw [this, hroot, one_mul_X]

      -- Edge 2: sd → sd*se.
      let p2 : X k n := sd * se
      let q2 : X k n := sd' * se'
      have hadj2 : blackAdjP k n p1 p2 := ⟨s_e, rfl⟩
      have hadjQ2 : blackAdjP k n (φ.toFun p1) (φ.toFun p2) :=
        (φ.map_black p1 p2).mp hadj2
      have hproj2 : projT (φ.toFun p2 : X k n)
          = torusStep s_dM_e (projT (φ.toFun p1)) := by
        rw [hφ1]
        rw [← torusMap_proj hn φ]
        show F.toFun (projT (p2 : X k n)) = torusStep s_dM_e (projT (q1 : X k n))
        -- projT p2 = torusStep s_e (projT sd) = torusStep s_e (signedAxisPoint d) = torusDiagonal d e.
        have hp2 : projT (p2 : X k n) = torusDiagonal d e := by
          show projT (sd * se : X k n) = torusDiagonal d e
          show projT (sd * evalStep s_e : X k n) = torusDiagonal d e
          rw [projT_mul_evalStep]
          show torusStep s_e (projT (sd : X k n)) = torusDiagonal d e
          rw [show projT (sd : X k n) = signedAxisPoint d from
                projT_evalStep_signedAxis d]
          rfl
        rw [hp2]
        -- Goal: F (torusDiagonal d e) = torusStep s_dM_e (projT q1).
        rw [torusMap_diagonal F hF hn hde hne_opp]
        -- Goal: torusDiagonal (dM d) (dM e) = torusStep s_dM_e (projT q1).
        -- projT q1 = projT sd' = signedAxisPoint (dM d).
        have hq1 : projT (q1 : X k n) = signedAxisPoint (dM d) := by
          show projT (evalStep s_dM_d : X k n) = signedAxisPoint (dM d)
          exact projT_evalStep_signedAxis (dM d)
        rw [hq1]
        -- Goal: torusDiagonal (dM d) (dM e) = torusStep s_dM_e (signedAxisPoint (dM d)).
        rfl
      -- Edge 2: φ p2 = φ p1 * evalStep s_dM_e = sd' * se' = q2.
      have hφ2 : φ.toFun p2 = q2 := by
        have := black_neighbor_eq_of_proj hn hadjQ2 hproj2
        rw [this, hφ1]

      -- Edge 3: sd*se → sd*se*invX sd.  The forward direction uses `evalStep s_opd = invX sd`.
      let p3 : X k n := sd * se * invX k n sd
      let q3 : X k n := sd' * se' * invX k n sd'
      -- The black edge p2 → p3 uses `s_opd`.
      have hadj3 : blackAdjP k n p2 p3 := by
        refine ⟨s_opd, ?_⟩
        show p3 = p2 * evalStep s_opd
        show sd * se * invX k n sd = sd * se * evalStep s_opd
        rw [hopd_X]
      have hadjQ3 : blackAdjP k n (φ.toFun p2) (φ.toFun p3) :=
        (φ.map_black p2 p3).mp hadj3
      have hproj3 : projT (φ.toFun p3 : X k n)
          = torusStep s_opdM_d (projT (φ.toFun p2)) := by
        rw [hφ2]
        rw [← torusMap_proj hn φ]
        show F.toFun (projT (p3 : X k n)) = torusStep s_opdM_d (projT (q2 : X k n))
        -- projT p3 = torusStep s_opd (projT p2) = torusStep s_opd (torusDiagonal d e)
        --        = signedAxisPoint e (by torusStep_opposite_torusDiagonal).
        have hp2_proj : projT (p2 : X k n) = torusDiagonal d e := by
          show projT (sd * se : X k n) = torusDiagonal d e
          show projT (sd * evalStep s_e : X k n) = torusDiagonal d e
          rw [projT_mul_evalStep]
          show torusStep s_e (projT (sd : X k n)) = torusDiagonal d e
          rw [show projT (sd : X k n) = signedAxisPoint d from
                projT_evalStep_signedAxis d]
          rfl
        have hp3_proj : projT (p3 : X k n) = signedAxisPoint e := by
          show projT (sd * se * invX k n sd : X k n) = signedAxisPoint e
          show projT (p2 * invX k n sd : X k n) = signedAxisPoint e
          have h_eq : (invX k n sd : X k n) = evalStep s_opd := hopd_X.symm
          rw [h_eq]
          rw [projT_mul_evalStep]
          rw [hp2_proj]
          exact torusStep_opposite_torusDiagonal d e
        rw [hp3_proj]
        -- Goal: F (signedAxisPoint e) = torusStep s_opdM_d (projT q2).
        rw [rootDirMap_spec F hF hn e]
        -- Goal: signedAxisPoint (dM e) = torusStep s_opdM_d (projT q2).
        -- projT q2 = torusDiagonal (dM d) (dM e).
        have hq2_proj : projT (q2 : X k n) = torusDiagonal (dM d) (dM e) := by
          show projT (sd' * se' : X k n) = torusDiagonal (dM d) (dM e)
          show projT (sd' * evalStep s_dM_e : X k n) = torusDiagonal (dM d) (dM e)
          rw [projT_mul_evalStep]
          show torusStep s_dM_e (projT (sd' : X k n)) = torusDiagonal (dM d) (dM e)
          rw [show projT (sd' : X k n) = signedAxisPoint (dM d) from
                projT_evalStep_signedAxis (dM d)]
          rfl
        rw [hq2_proj]
        -- Goal: signedAxisPoint (dM e) = torusStep s_opdM_d (torusDiagonal (dM d) (dM e)).
        exact (torusStep_opposite_torusDiagonal (dM d) (dM e)).symm
      -- Edge 3: φ p3 = φ p2 * evalStep s_opdM_d = q2 * invX sd' = q3.
      have hφ3 : φ.toFun p3 = q3 := by
        have := black_neighbor_eq_of_proj hn hadjQ3 hproj3
        rw [this, hφ2, hopdM_d_X]

      -- Edge 4: p3 → p4 := p3 * invX se = p3 * evalStep s_ope.
      let p4 : X k n := sd * se * invX k n sd * invX k n se
      let q4 : X k n := sd' * se' * invX k n sd' * invX k n se'
      have hadj4 : blackAdjP k n p3 p4 := by
        refine ⟨s_ope, ?_⟩
        show p4 = p3 * evalStep s_ope
        show sd * se * invX k n sd * invX k n se = sd * se * invX k n sd * evalStep s_ope
        rw [hope_X]
      have hadjQ4 : blackAdjP k n (φ.toFun p3) (φ.toFun p4) :=
        (φ.map_black p3 p4).mp hadj4
      have hproj4 : projT (φ.toFun p4 : X k n)
          = torusStep s_opdM_e (projT (φ.toFun p3)) := by
        rw [hφ3]
        rw [← torusMap_proj hn φ]
        show F.toFun (projT (p4 : X k n)) = torusStep s_opdM_e (projT (q3 : X k n))
        -- projT p4 = torusStep s_ope (projT p3) = torusStep s_ope (signedAxisPoint e) = torusZero.
        have hp3_proj : projT (p3 : X k n) = signedAxisPoint e := by
          show projT (sd * se * invX k n sd : X k n) = signedAxisPoint e
          show projT (p2 * invX k n sd : X k n) = signedAxisPoint e
          have h_eq : (invX k n sd : X k n) = evalStep s_opd := hopd_X.symm
          rw [h_eq]
          rw [projT_mul_evalStep]
          rw [show projT (p2 : X k n) = torusDiagonal d e from by
                show projT (sd * evalStep s_e : X k n) = torusDiagonal d e
                rw [projT_mul_evalStep]
                rw [show projT (sd : X k n) = signedAxisPoint d from
                      projT_evalStep_signedAxis d]
                rfl]
          exact torusStep_opposite_torusDiagonal d e
        have hp4_proj : projT (p4 : X k n) = torusZero k n := by
          show projT (sd * se * invX k n sd * invX k n se : X k n) = torusZero k n
          show projT (p3 * invX k n se : X k n) = torusZero k n
          have h_eq : (invX k n se : X k n) = evalStep s_ope := hope_X.symm
          rw [h_eq]
          rw [projT_mul_evalStep]
          rw [hp3_proj]
          exact torusStep_opposite_signedAxisPoint_self e
        rw [hp4_proj]
        -- Goal: F torusZero = torusStep s_opdM_e (projT q3).
        rw [show F.toFun (torusZero k n) = torusZero k n from hF]
        -- Goal: torusZero = torusStep s_opdM_e (projT q3).
        -- projT q3 = signedAxisPoint (dM e).
        have hq3_proj : projT (q3 : X k n) = signedAxisPoint (dM e) := by
          show projT (sd' * se' * invX k n sd' : X k n) = signedAxisPoint (dM e)
          have h_eq : (invX k n sd' : X k n) = evalStep s_opdM_d := hopdM_d_X.symm
          rw [h_eq]
          rw [projT_mul_evalStep]
          rw [show projT (sd' * se' : X k n) = torusDiagonal (dM d) (dM e) from by
                show projT (sd' * evalStep s_dM_e : X k n) = torusDiagonal (dM d) (dM e)
                rw [projT_mul_evalStep]
                rw [show projT (sd' : X k n) = signedAxisPoint (dM d) from
                      projT_evalStep_signedAxis (dM d)]
                rfl]
          exact torusStep_opposite_torusDiagonal (dM d) (dM e)
        rw [hq3_proj]
        -- Goal: torusZero = torusStep s_opdM_e (signedAxisPoint (dM e)).
        exact (torusStep_opposite_signedAxisPoint_self (dM e)).symm
      -- Edge 4: φ p4 = φ p3 * evalStep s_opdM_e = q3 * invX se' = q4.
      have hφ4 : φ.toFun p4 = q4 := by
        have := black_neighbor_eq_of_proj hn hadjQ4 hproj4
        rw [this, hφ3, hopdM_e_X]

      -- Conclude: rewrite evalWord (commWord d e) to p4 and evalWord (commWord (dM d) (dM e)) to q4.
      have hLHS_eq : evalWord k n (commWord d e) = p4 := by
        show evalWord k n
              [s_d, s_e, s_opd, s_ope]
            = sd * se * invX k n sd * invX k n se
        rw [evalWord_cons, evalWord_cons, evalWord_cons, evalWord_cons, evalWord_nil]
        rw [mul_one_X]
        rw [hopd_X, hope_X]
        -- Goal: sd * (se * (invX sd * invX se)) = sd * se * invX sd * invX se.
        rw [← mul_assoc_X k n sd se (invX k n sd * invX k n se)]
        rw [← mul_assoc_X k n (sd * se) (invX k n sd) (invX k n se)]
      have hRHS_eq : evalWord k n (commWord (dM d) (dM e)) = q4 := by
        show evalWord k n
              [s_dM_d, s_dM_e, s_opdM_d, s_opdM_e]
            = sd' * se' * invX k n sd' * invX k n se'
        rw [evalWord_cons, evalWord_cons, evalWord_cons, evalWord_cons, evalWord_nil]
        rw [mul_one_X]
        rw [hopdM_d_X, hopdM_e_X]
        rw [← mul_assoc_X k n sd' se' (invX k n sd' * invX k n se')]
        rw [← mul_assoc_X k n (sd' * se') (invX k n sd') (invX k n se')]
      rw [hLHS_eq, hRHS_eq]
      exact hφ4

/-! ### T4 — ε-holonomy preservation -/

/-- **T4: `epsilonHolonomy_preserved`.**  Under a rooted `BlackAut` at
`n ≥ 5`, `φ (zEpsPow (ε d e))` equals `zEpsPow (ε (rootDirMap ... d)
(rootDirMap ... e))`.

Proof.  Rewrite both sides via `evalWord_commWord` and apply
`maps_commWord_by_rootDirMap`. -/
theorem epsilonHolonomy_preserved
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) (hroot : IsRooted φ) (d e : SignedAxis k) :
    φ.toFun (zEpsPow k n (epsilon d e)) =
      zEpsPow k n
        (epsilon (rootDirMap (BlackAut.toTorusAut hn φ)
          (BlackAut.toTorusAut_rooted hn hroot) hn d)
          (rootDirMap (BlackAut.toTorusAut hn φ)
            (BlackAut.toTorusAut_rooted hn hroot) hn e)) := by
  -- Rewrite both `zEpsPow` factors as `evalWord (commWord _ _)` via T2.
  rw [← evalWord_commWord d e]
  rw [← evalWord_commWord]
  -- Apply T3.
  exact maps_commWord_by_rootDirMap hn φ hroot d e

/-! ### Packet 9d-2 — `epsilon` preservation cases -/

/-! #### T1 — `epsilon d e ∈ {-1, 0, 1}` -/

/-- `signVal s ∈ {-1, 1}` for every `Sign s`.  Direct 2-case split. -/
private theorem signVal_eq_one_or_neg_one (s : Sign) :
    signVal s = 1 ∨ signVal s = -1 := by
  cases s with
  | pos => exact Or.inl rfl
  | neg => exact Or.inr rfl

/-- `signVal sd * signVal se ∈ {-1, 1}` for every pair of signs. -/
private theorem signVal_mul_eq_one_or_neg_one (sd se : Sign) :
    signVal sd * signVal se = 1 ∨ signVal sd * signVal se = -1 := by
  rcases signVal_eq_one_or_neg_one sd with hd | hd
  all_goals rcases signVal_eq_one_or_neg_one se with he | he
  all_goals rw [hd, he]
  · exact Or.inl rfl
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inl (by decide)

/-- **T1.**  `epsilon d e ∈ {-1, 0, 1}` for every pair of signed axes.  Case-split
on the axis kinds; AA and CC give `0`, AC and CA with distinct block indices give
`0`, and the same-block AC/CA cases give `±1` via `signVal_mul_eq_one_or_neg_one`. -/
theorem epsilon_eq_neg_one_or_zero_or_one {k : Nat} (d e : SignedAxis k) :
    epsilon d e = -1 ∨ epsilon d e = 0 ∨ epsilon d e = 1 := by
  rcases d with ⟨sd, axd⟩
  rcases e with ⟨se, axe⟩
  cases axd with
  | AAxis id =>
    cases axe with
    | AAxis ie =>
      -- AA: ε = 0.
      exact Or.inr (Or.inl (epsilon_AAxis_AAxis sd se id ie))
    | CAxis ie =>
      -- AC: ε = if id = ie then signVal sd * signVal se else 0.
      by_cases hij : id = ie
      · rw [epsilon_AAxis_CAxis, if_pos hij]
        rcases signVal_mul_eq_one_or_neg_one sd se with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · rw [epsilon_AAxis_CAxis, if_neg hij]
        exact Or.inr (Or.inl rfl)
  | CAxis id =>
    cases axe with
    | AAxis ie =>
      -- CA: ε = if id = ie then -(signVal sd * signVal se) else 0.
      by_cases hij : id = ie
      · rw [epsilon_CAxis_AAxis, if_pos hij]
        rcases signVal_mul_eq_one_or_neg_one sd se with h | h
        · rw [h]; exact Or.inl (by decide)
        · rw [h]; exact Or.inr (Or.inr (by decide))
      · rw [epsilon_CAxis_AAxis, if_neg hij]
        exact Or.inr (Or.inl rfl)
    | CAxis ie =>
      -- CC: ε = 0.
      exact Or.inr (Or.inl (epsilon_CAxis_CAxis sd se id ie))

/-! #### T2 — `zEpsPow 1 ≠ zEpsPow (-1)` -/

/-- **T2.**  `zEpsPow k n 1 ≠ zEpsPow k n (-1)`.  This is `Z k n ≠ invX k n (Z k n)`,
which is `Z_ne_invX_Z` from packet 9c-1. -/
theorem zEpsPow_one_ne_neg_one {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) :
    zEpsPow k n 1 ≠ zEpsPow k n (-1) := by
  rw [zEpsPow_one, zEpsPow_neg_one]
  exact Z_ne_invX_Z (by omega : 3 ≤ n)

/-! #### T3 — `Z ≠ 1` (i.e. `zEpsPow 1 ≠ zEpsPow 0`) -/

/-- `Z k n ≠ (1 : X k n)` for `n ≥ 2`.  The `.z` coordinates are `1 % n` and
`0` respectively, which differ when `n ≥ 2`. -/
private theorem Z_ne_one {k n : Nat} [NeZero n] (h2 : 2 ≤ n) :
    Z k n ≠ (1 : X k n) := by
  intro h
  -- `.z` values must agree.
  have hz : ((Z k n).z).val = ((1 : X k n).z).val := by rw [h]
  -- LHS = 1 % n; RHS = 0.
  have hLHS : ((Z k n).z).val = 1 % n := rfl
  have hRHS : ((1 : X k n).z).val = 0 := rfl
  rw [hLHS, hRHS] at hz
  have h1mod : (1 : Nat) % n = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hz
  exact absurd hz (by decide)

/-- **T3.**  `zEpsPow k n 1 ≠ zEpsPow k n 0`.  Equivalent to `Z k n ≠ 1`. -/
theorem zEpsPow_one_ne_zero {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) :
    zEpsPow k n 1 ≠ zEpsPow k n 0 := by
  rw [zEpsPow_one, zEpsPow_zero]
  exact Z_ne_one (by omega : 2 ≤ n)

/-! #### T4 — `invX Z ≠ 1` (i.e. `zEpsPow (-1) ≠ zEpsPow 0`) -/

/-- `invX k n (Z k n) ≠ (1 : X k n)` for `n ≥ 2`.  If `invX Z = 1`, then
`invX Z * Z = 1 * Z = Z`, but `invX Z * Z = 1` by `invX_mul`, giving `Z = 1`,
contradicting `Z_ne_one`. -/
private theorem invX_Z_ne_one {k n : Nat} [NeZero n] (h2 : 2 ≤ n) :
    invX k n (Z k n) ≠ (1 : X k n) := by
  intro h
  -- invX Z * Z = 1 (by invX_mul); but rewrite invX Z = 1 then 1 * Z = Z.
  have hLHS : invX k n (Z k n) * Z k n = (1 : X k n) := invX_mul k n (Z k n)
  rw [h, one_mul_X] at hLHS
  -- hLHS : Z k n = 1.
  exact Z_ne_one h2 hLHS

/-- **T4.**  `zEpsPow k n (-1) ≠ zEpsPow k n 0`.  Equivalent to `invX Z ≠ 1`. -/
theorem zEpsPow_neg_one_ne_zero {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) :
    zEpsPow k n (-1) ≠ zEpsPow k n 0 := by
  rw [zEpsPow_neg_one, zEpsPow_zero]
  exact invX_Z_ne_one (by omega : 2 ≤ n)

/-! #### T5 — `epsilon_preservation_cases` -/

/-- **T5: `epsilon_preservation_cases`.**  Under a rooted `BlackAut` at `n ≥ 5`,
either:
  * `φ Z = Z` and `epsilon (dM d) (dM e) = epsilon d e` for every `d, e`; or
  * `φ Z = invX Z` and `epsilon (dM d) (dM e) = -epsilon d e` for every `d, e`,
where `dM = rootDirMap (toTorusAut φ) ...`.

Proof.  Split on `rooted_maps_Z_cases` (φ Z ∈ {Z, invX Z}).  In each branch,
apply `epsilonHolonomy_preserved` to derive
`φ (zEpsPow (epsilon d e)) = zEpsPow (epsilon (dM d) (dM e))`, then case-split
on `epsilon d e ∈ {-1, 0, 1}` via `epsilon_eq_neg_one_or_zero_or_one`.  In each
source case, rewrite the LHS via `zEpsPow_one`/`zEpsPow_neg_one`/`zEpsPow_zero`
and the hypothesis on `φ` to a concrete element of `{Z, invX Z, 1}`; then
case-split on the target `epsilon (dM d) (dM e) ∈ {-1, 0, 1}` and use the
distinctness lemmas T2-T4 to rule out the bad combinations.  Exactly one target
ε survives per (outer, source) pair, and the resulting equation
`epsilon (dM d) (dM e) = ±epsilon d e` is small integer arithmetic. -/
theorem epsilon_preservation_cases
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) (hroot : IsRooted φ) :
    (φ.toFun (Z k n) = Z k n ∧
      ∀ d e,
        epsilon (rootDirMap (BlackAut.toTorusAut hn φ)
          (BlackAut.toTorusAut_rooted hn hroot) hn d)
        (rootDirMap (BlackAut.toTorusAut hn φ)
          (BlackAut.toTorusAut_rooted hn hroot) hn e)
        = epsilon d e) ∨
    (φ.toFun (Z k n) = invX k n (Z k n) ∧
      ∀ d e,
        epsilon (rootDirMap (BlackAut.toTorusAut hn φ)
          (BlackAut.toTorusAut_rooted hn hroot) hn d)
        (rootDirMap (BlackAut.toTorusAut hn φ)
          (BlackAut.toTorusAut_rooted hn hroot) hn e)
        = - epsilon d e) := by
  -- Abbreviate dM.
  let dM : SignedAxis k → SignedAxis k :=
    fun d => rootDirMap (BlackAut.toTorusAut hn φ)
      (BlackAut.toTorusAut_rooted hn hroot) hn d
  -- The base identity from epsilonHolonomy_preserved (9d-1).
  have hEH : ∀ d e : SignedAxis k,
      φ.toFun (zEpsPow k n (epsilon d e)) = zEpsPow k n (epsilon (dM d) (dM e)) :=
    fun d e => epsilonHolonomy_preserved hn φ hroot d e
  -- Case-split on φ Z.
  rcases rooted_maps_Z_cases hn hroot with hZcase | hZcase
  · -- φ Z = Z.  Also have φ (invX Z) = invX Z.
    have hZinv : φ.toFun (invX k n (Z k n)) = invX k n (Z k n) :=
      rooted_maps_invX_Z_of_Z hn hroot hZcase
    refine Or.inl ⟨hZcase, ?_⟩
    intro d e
    have hφde := hEH d e
    -- Case on source ε.
    rcases epsilon_eq_neg_one_or_zero_or_one d e with hsrc | hsrc | hsrc
    · -- ε d e = -1.
      rw [hsrc] at hφde
      -- LHS = φ (invX Z) = invX Z.
      rw [zEpsPow_neg_one] at hφde
      rw [hZinv] at hφde
      -- hφde : invX Z = zEpsPow k n (ε (dM d) (dM e)).
      -- Case on target ε.
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · rw [htgt, hsrc]
      · -- target ε = 0: zEpsPow 0 = 1, contradicts invX Z = 1.
        exfalso
        rw [htgt, zEpsPow_zero] at hφde
        exact (invX_Z_ne_one (by omega : 2 ≤ n)) hφde
      · -- target ε = 1: zEpsPow 1 = Z, contradicts invX Z = Z.
        exfalso
        rw [htgt, zEpsPow_one] at hφde
        exact (Z_ne_invX_Z (by omega : 3 ≤ n)) hφde.symm
    · -- ε d e = 0.
      rw [hsrc] at hφde
      -- LHS = φ 1 = 1 (by hroot).
      rw [zEpsPow_zero] at hφde
      rw [hroot] at hφde
      -- hφde : 1 = zEpsPow k n (ε (dM d) (dM e)).
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · -- target ε = -1: zEpsPow (-1) = invX Z, contradicts 1 = invX Z.
        exfalso
        rw [htgt, zEpsPow_neg_one] at hφde
        exact (invX_Z_ne_one (by omega : 2 ≤ n)) hφde.symm
      · rw [htgt, hsrc]
      · -- target ε = 1: zEpsPow 1 = Z, contradicts 1 = Z.
        exfalso
        rw [htgt, zEpsPow_one] at hφde
        exact (Z_ne_one (by omega : 2 ≤ n)) hφde.symm
    · -- ε d e = 1.
      rw [hsrc] at hφde
      -- LHS = φ Z = Z.
      rw [zEpsPow_one] at hφde
      rw [hZcase] at hφde
      -- hφde : Z = zEpsPow k n (ε (dM d) (dM e)).
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · -- target ε = -1: zEpsPow (-1) = invX Z, contradicts Z = invX Z.
        exfalso
        rw [htgt, zEpsPow_neg_one] at hφde
        exact (Z_ne_invX_Z (by omega : 3 ≤ n)) hφde
      · -- target ε = 0: zEpsPow 0 = 1, contradicts Z = 1.
        exfalso
        rw [htgt, zEpsPow_zero] at hφde
        exact (Z_ne_one (by omega : 2 ≤ n)) hφde
      · rw [htgt, hsrc]
  · -- φ Z = invX Z.  Also have φ (invX Z) = Z.
    have hZinv : φ.toFun (invX k n (Z k n)) = Z k n :=
      rooted_maps_invX_Z_of_invX_Z hn hroot hZcase
    refine Or.inr ⟨hZcase, ?_⟩
    intro d e
    have hφde := hEH d e
    rcases epsilon_eq_neg_one_or_zero_or_one d e with hsrc | hsrc | hsrc
    · -- ε d e = -1.
      rw [hsrc] at hφde
      -- LHS = φ (invX Z) = Z.
      rw [zEpsPow_neg_one] at hφde
      rw [hZinv] at hφde
      -- hφde : Z = zEpsPow k n (ε (dM d) (dM e)).
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · -- target ε = -1: zEpsPow (-1) = invX Z, contradicts Z = invX Z.
        exfalso
        rw [htgt, zEpsPow_neg_one] at hφde
        exact (Z_ne_invX_Z (by omega : 3 ≤ n)) hφde
      · -- target ε = 0: contradicts Z = 1.
        exfalso
        rw [htgt, zEpsPow_zero] at hφde
        exact (Z_ne_one (by omega : 2 ≤ n)) hφde
      · -- target ε = 1: matches.  -ε d e = -(-1) = 1.
        rw [htgt, hsrc]; decide
    · -- ε d e = 0.
      rw [hsrc] at hφde
      rw [zEpsPow_zero] at hφde
      rw [hroot] at hφde
      -- hφde : 1 = zEpsPow k n (ε (dM d) (dM e)).
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · exfalso
        rw [htgt, zEpsPow_neg_one] at hφde
        exact (invX_Z_ne_one (by omega : 2 ≤ n)) hφde.symm
      · rw [htgt, hsrc]; decide
      · exfalso
        rw [htgt, zEpsPow_one] at hφde
        exact (Z_ne_one (by omega : 2 ≤ n)) hφde.symm
    · -- ε d e = 1.
      rw [hsrc] at hφde
      -- LHS = φ Z = invX Z.
      rw [zEpsPow_one] at hφde
      rw [hZcase] at hφde
      -- hφde : invX Z = zEpsPow k n (ε (dM d) (dM e)).
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · -- target ε = -1: matches.  -ε d e = -1.
        rw [htgt, hsrc]
      · exfalso
        rw [htgt, zEpsPow_zero] at hφde
        exact (invX_Z_ne_one (by omega : 2 ≤ n)) hφde
      · -- target ε = 1: zEpsPow 1 = Z, contradicts invX Z = Z.
        exfalso
        rw [htgt, zEpsPow_one] at hφde
        exact (Z_ne_invX_Z (by omega : 3 ≤ n)) hφde.symm

end Extraspecial
