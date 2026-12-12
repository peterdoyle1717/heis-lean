/-
# Extraspecial.TorusMap — descent of `BlackAut` to a map on the torus

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

This packet descends a black-graph automorphism `φ : BlackAut k n` to a map
`torusMap φ : Torus k n → Torus k n` on the torus quotient and shows that
`torusMap φ` preserves projected black adjacency `torusAdj`.

  * `torusMap φ v := projT (φ.toFun (torusLift v))` — the descended map.
  * `torusMap_proj` — `torusMap φ (projT p) = projT (φ.toFun p)`, using
    `BlackAut.preserves_same_proj` (from `RedFiber.lean`).
  * `torusAdj` — projected black adjacency on the torus, as a `Prop`
    existential `∃ s : Step k, w = torusStep s v`.
  * `torusMap_preserves_adj` — forward preservation: if `torusAdj v w` then
    `torusAdj (torusMap φ v) (torusMap φ w)`.

The proof of `torusMap_preserves_adj` lifts `v, w` along `torusLift`, uses
the black edge `p → p * evalStep s` to get (via `φ.map_black`) a step `t`
with `φ.toFun (p * evalStep s) = φ.toFun p * evalStep t`, then projects back
to the torus via `projT_mul_evalStep` and `torusMap_proj`.
-/

import Extraspecial.RedFiber

namespace Extraspecial

/-! ### Descent of `BlackAut` to the torus -/

/-- **The descended map.**  Lift `v` to `X k n` via `torusLift`, apply `φ`,
then project back to the torus via `projT`.  Composing `torusLift` with
`projT` is *not* the identity on `X k n`; the choice of lift is fixed
(`z = 0`).  Correctness — that the result depends only on `projT (torusLift v)`,
not on the lift itself — is encoded in `torusMap_proj`. -/
def torusMap {k n : Nat} [NeZero n] (φ : BlackAut k n) (v : Torus k n) : Torus k n :=
  projT (φ.toFun (torusLift v))

/-! ### The descended map respects `projT` -/

/-- **Descent identity.**  `torusMap φ (projT p) = projT (φ.toFun p)`.

Unfold `torusMap` to `projT (φ.toFun (torusLift (projT p)))`.  Both
`torusLift (projT p)` and `p` have the same torus projection
(`projT_lift`), so `BlackAut.preserves_same_proj` carries this through `φ`. -/
theorem torusMap_proj {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) (p : X k n) :
    torusMap φ (projT p) = projT (φ.toFun p) := by
  unfold torusMap
  -- Same-projection witness for `torusLift (projT p)` and `p`.
  have hsame : projT (torusLift (projT p)) = projT p := projT_lift (projT p)
  exact φ.preserves_same_proj k n hn (torusLift (projT p)) p hsame

/-! ### Projected black adjacency on the torus -/

/-- **Projected black adjacency.**  `torusAdj v w` says `w` is reached from `v`
by some directed black generator on the torus.  Equivalently, `w` is the
projection of `p * evalStep s` for any lift `p` of `v` (this follows from
`projT_mul_evalStep`). -/
def torusAdj {k n : Nat} [NeZero n] (v w : Torus k n) : Prop :=
  ∃ s : Step k, w = torusStep s v

/-! ### Forward preservation of `torusAdj` by `torusMap` -/

/-- **`torusMap` preserves projected black adjacency (forward).**

If `torusAdj v w`, then `torusAdj (torusMap φ v) (torusMap φ w)`.

Proof outline.  Let `p := torusLift v`.  From `w = torusStep s v` we get
`w = projT (p * evalStep s)` (by `projT_lift` and `projT_mul_evalStep`).
Hence
  `torusMap φ w = torusMap φ (projT (p * evalStep s)) = projT (φ.toFun (p * evalStep s))`
(by `torusMap_proj`).  The black edge `p → p * evalStep s` is mapped by
`φ.map_black` to a black edge `φ.toFun p → φ.toFun (p * evalStep s)`, which
must be of the form `φ.toFun p → φ.toFun p * evalStep t` for some step `t`.
Then
  `torusMap φ w = projT (φ.toFun p * evalStep t) = torusStep t (projT (φ.toFun p))`
(by `projT_mul_evalStep`).  And `projT (φ.toFun p) = torusMap φ v` (by
`torusMap_proj` again, since `projT p = v` from `projT_lift`).  Combining,
`torusMap φ w = torusStep t (torusMap φ v)`, i.e., `torusAdj (torusMap φ v)
(torusMap φ w)`. -/
theorem torusMap_preserves_adj {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) {v w : Torus k n} (h : torusAdj v w) :
    torusAdj (torusMap φ v) (torusMap φ w) := by
  -- Unpack the adjacency witness on the torus side.
  obtain ⟨s, hsw⟩ := h
  -- Fix the canonical lift of `v` and record its projection.
  let p : X k n := torusLift v
  have hpv : projT p = v := projT_lift v
  -- `w = projT (p * evalStep s)` via `projT_mul_evalStep` and `projT p = v`.
  have hw_proj : w = projT (p * evalStep s) := by
    rw [projT_mul_evalStep, hpv]; exact hsw
  -- `torusMap φ w = projT (φ.toFun (p * evalStep s))`, via `torusMap_proj`.
  have hmap_w : torusMap φ w = projT (φ.toFun (p * evalStep s)) := by
    rw [hw_proj]
    exact torusMap_proj hn φ (p * evalStep s)
  -- The black edge `p → p * evalStep s` lifts to a black edge under `φ`.
  have hadjP : blackAdjP k n p (p * evalStep s) := ⟨s, rfl⟩
  have hadjP' : blackAdjP k n (φ.toFun p) (φ.toFun (p * evalStep s)) :=
    (φ.map_black p (p * evalStep s)).mp hadjP
  obtain ⟨t, ht⟩ := hadjP'
  -- `ht : φ.toFun (p * evalStep s) = φ.toFun p * evalStep t`.
  -- Project: `torusMap φ w = projT (φ.toFun p * evalStep t)
  --                       = torusStep t (projT (φ.toFun p))`.
  have hmap_w' : torusMap φ w = torusStep t (projT (φ.toFun p)) := by
    rw [hmap_w, ht, projT_mul_evalStep]
  -- And `projT (φ.toFun p) = torusMap φ v` (via `torusMap_proj` and `projT p = v`).
  have hmap_v : torusMap φ v = projT (φ.toFun p) := by
    have hh := torusMap_proj hn φ p
    rw [hpv] at hh
    exact hh
  -- Conclude.
  refine ⟨t, ?_⟩
  rw [hmap_w', hmap_v]

/-! ### Optional: full iff via `BlackAut.inv`

The reverse direction is obtained by applying the forward lemma to the
inverse automorphism `BlackAut.inv k n φ` and cancelling `φ.invFun ∘ φ.toFun`
via `φ.left_inv`.  We need the auxiliary identity that `torusMap` of the
inverse cancels `torusMap φ` on torus points; this follows from the fact
that `φ.invFun` cancels `φ.toFun` on the *lift*, combined with
`BlackAut.preserves_same_proj` for the resulting mismatch in lifts. -/

/-- `torusMap` of the inverse cancels `torusMap φ`.  Concretely,
`torusMap (BlackAut.inv k n φ) (torusMap φ v) = v` for every torus point.

Proof.  Let `p := torusLift v`, so `projT p = v`.  By `torusMap_proj`
(twice), `torusMap (BlackAut.inv k n φ) (torusMap φ v)
  = torusMap (BlackAut.inv k n φ) (projT (φ.toFun p))
  = projT ((BlackAut.inv k n φ).toFun (φ.toFun p))
  = projT (φ.invFun (φ.toFun p))
  = projT p = v`,
using `φ.left_inv` at the second-to-last step. -/
theorem torusMap_inv_left {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) (v : Torus k n) :
    torusMap (BlackAut.inv k n φ) (torusMap φ v) = v := by
  let p : X k n := torusLift v
  have hpv : projT p = v := projT_lift v
  -- `torusMap φ v = projT (φ.toFun p)`.
  have hmap_v : torusMap φ v = projT (φ.toFun p) := by
    have hh := torusMap_proj hn φ p
    rw [hpv] at hh
    exact hh
  -- `torusMap (BlackAut.inv k n φ) (projT (φ.toFun p))
  --   = projT ((BlackAut.inv k n φ).toFun (φ.toFun p))`.
  have hmap_inv := torusMap_proj (k := k) (n := n) hn (BlackAut.inv k n φ) (φ.toFun p)
  -- `(BlackAut.inv k n φ).toFun = φ.invFun` definitionally.
  have hinv_apply : (BlackAut.inv k n φ).toFun (φ.toFun p) = φ.invFun (φ.toFun p) := rfl
  -- `φ.invFun (φ.toFun p) = p`.
  have hcancel : φ.invFun (φ.toFun p) = p := φ.left_inv p
  -- Chain.
  rw [hmap_v, hmap_inv, hinv_apply, hcancel, hpv]

/-- Symmetric cancellation: `torusMap φ (torusMap (BlackAut.inv k n φ) v) = v`. -/
theorem torusMap_inv_right {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) (v : Torus k n) :
    torusMap φ (torusMap (BlackAut.inv k n φ) v) = v := by
  -- Same structure as `torusMap_inv_left`, swapping `φ` and `BlackAut.inv k n φ`.
  let p : X k n := torusLift v
  have hpv : projT p = v := projT_lift v
  have hmap_v : torusMap (BlackAut.inv k n φ) v = projT (φ.invFun p) := by
    have hh := torusMap_proj (k := k) (n := n) hn (BlackAut.inv k n φ) p
    rw [hpv] at hh
    -- `(BlackAut.inv k n φ).toFun p = φ.invFun p` definitionally.
    exact hh
  have hmap_outer := torusMap_proj hn φ (φ.invFun p)
  -- `φ.toFun (φ.invFun p) = p`.
  have hcancel : φ.toFun (φ.invFun p) = p := φ.right_inv p
  rw [hmap_v, hmap_outer, hcancel, hpv]

/-- **`torusMap` preserves projected black adjacency (iff).**

Forward is `torusMap_preserves_adj`.  Reverse: apply `torusMap_preserves_adj`
to `BlackAut.inv k n φ` on the descended pair, and cancel using
`torusMap_inv_left`. -/
theorem torusMap_adj_iff {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) (v w : Torus k n) :
    torusAdj v w ↔ torusAdj (torusMap φ v) (torusMap φ w) := by
  constructor
  · exact torusMap_preserves_adj hn φ
  · intro h
    -- Apply forward preservation to the inverse on the descended pair.
    have hback := torusMap_preserves_adj hn (BlackAut.inv k n φ) h
    -- Cancel via `torusMap_inv_left`.
    rw [torusMap_inv_left hn φ v, torusMap_inv_left hn φ w] at hback
    exact hback

end Extraspecial
