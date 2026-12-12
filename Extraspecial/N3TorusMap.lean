/-
# Extraspecial.N3TorusMap — torus descent of `BlackAut` at `n = 3` (cert-free)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

This packet (N3-4b) is the `n = 3` analogue of `TorusMap.lean`'s hn-gated
descent layer, with the `5 ≤ n` hypothesis dropped throughout.  The general-`n`
definitions `torusMap` (the descended map) and `torusAdj` (projected black
adjacency on the torus) are reused verbatim from `TorusMap.lean`; only the
lemmas that consumed `hn : 5 ≤ n` are re-proved, replacing
`φ.preserves_same_proj k n hn` with the cert-free `n = 3` replacement
`BlackAut.preserves_same_proj_n3` from `N3Fiber.lean`.

  * `torusMap_proj_n3` — `torusMap φ (projT p) = projT (φ.toFun p)`, now via
    `preserves_same_proj_n3` (no `hn`).
  * `torusMap_preserves_adj_n3` — forward preservation of `torusAdj`.
  * `torusMap_inv_left_n3` / `torusMap_inv_right_n3` — the two cancellation laws
    against `torusMap (BlackAut.inv k 3 φ)`.
  * `torusMap_adj_iff_n3` — the `torusAdj` iff.
  * `BlackAut.toTorusAut_n3` — the `BlackAut k 3 → TorusAut k 3` bridge.
  * `BlackAut.toTorusAut_rooted_n3` — descent of `IsRooted φ` to
    `(toTorusAut_n3 φ).Rooted`.

The proofs are line-for-line the `TorusMap.lean` / `TorusRigidity.lean` /
`QHolonomy.lean` originals with `n := 3`, `hn` removed, and the same-proj /
hn-gated lemmas swapped for their `_n3` counterparts.
-/

import Extraspecial.N3Fiber
import Extraspecial.TorusRigidity

namespace Extraspecial

/-! ### The descended map respects `projT` at `n = 3` -/

/-- **Descent identity at `n = 3`** (cert-free; no `5 ≤ n`).  Mirror of
`torusMap_proj`, replacing `φ.preserves_same_proj k n hn` with the cert-free
`φ.preserves_same_proj_n3`. -/
theorem torusMap_proj_n3 {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (p : X k 3) :
    torusMap φ (projT p) = projT (φ.toFun p) := by
  unfold torusMap
  -- Same-projection witness for `torusLift (projT p)` and `p`.
  have hsame : projT (torusLift (projT p)) = projT p := projT_lift (projT p)
  exact φ.preserves_same_proj_n3 (torusLift (projT p)) p hsame

/-! ### Forward preservation of `torusAdj` by `torusMap` at `n = 3` -/

/-- **`torusMap` preserves projected black adjacency (forward) at `n = 3`.**
Mirror of `torusMap_preserves_adj`, replacing every `torusMap_proj hn φ …` with
`torusMap_proj_n3 φ …`. -/
theorem torusMap_preserves_adj_n3 {k : Nat} [NeZero k]
    (φ : BlackAut k 3) {v w : Torus k 3} (h : torusAdj v w) :
    torusAdj (torusMap φ v) (torusMap φ w) := by
  -- Unpack the adjacency witness on the torus side.
  obtain ⟨s, hsw⟩ := h
  -- Fix the canonical lift of `v` and record its projection.
  let p : X k 3 := torusLift v
  have hpv : projT p = v := projT_lift v
  -- `w = projT (p * evalStep s)` via `projT_mul_evalStep` and `projT p = v`.
  have hw_proj : w = projT (p * evalStep s) := by
    rw [projT_mul_evalStep, hpv]; exact hsw
  -- `torusMap φ w = projT (φ.toFun (p * evalStep s))`, via `torusMap_proj_n3`.
  have hmap_w : torusMap φ w = projT (φ.toFun (p * evalStep s)) := by
    rw [hw_proj]
    exact torusMap_proj_n3 φ (p * evalStep s)
  -- The black edge `p → p * evalStep s` lifts to a black edge under `φ`.
  have hadjP : blackAdjP k 3 p (p * evalStep s) := ⟨s, rfl⟩
  have hadjP' : blackAdjP k 3 (φ.toFun p) (φ.toFun (p * evalStep s)) :=
    (φ.map_black p (p * evalStep s)).mp hadjP
  obtain ⟨t, ht⟩ := hadjP'
  -- `ht : φ.toFun (p * evalStep s) = φ.toFun p * evalStep t`.
  -- Project: `torusMap φ w = projT (φ.toFun p * evalStep t)
  --                       = torusStep t (projT (φ.toFun p))`.
  have hmap_w' : torusMap φ w = torusStep t (projT (φ.toFun p)) := by
    rw [hmap_w, ht, projT_mul_evalStep]
  -- And `projT (φ.toFun p) = torusMap φ v` (via `torusMap_proj_n3` and `projT p = v`).
  have hmap_v : torusMap φ v = projT (φ.toFun p) := by
    have hh := torusMap_proj_n3 φ p
    rw [hpv] at hh
    exact hh
  -- Conclude.
  refine ⟨t, ?_⟩
  rw [hmap_w', hmap_v]

/-! ### Inverse cancellation at `n = 3` -/

/-- **`torusMap` of the inverse cancels `torusMap φ` at `n = 3`.**  Mirror of
`torusMap_inv_left`, with `torusMap_proj hn` replaced by `torusMap_proj_n3`. -/
theorem torusMap_inv_left_n3 {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (v : Torus k 3) :
    torusMap (BlackAut.inv k 3 φ) (torusMap φ v) = v := by
  let p : X k 3 := torusLift v
  have hpv : projT p = v := projT_lift v
  -- `torusMap φ v = projT (φ.toFun p)`.
  have hmap_v : torusMap φ v = projT (φ.toFun p) := by
    have hh := torusMap_proj_n3 φ p
    rw [hpv] at hh
    exact hh
  -- `torusMap (BlackAut.inv k 3 φ) (projT (φ.toFun p))
  --   = projT ((BlackAut.inv k 3 φ).toFun (φ.toFun p))`.
  have hmap_inv := torusMap_proj_n3 (k := k) (BlackAut.inv k 3 φ) (φ.toFun p)
  -- `(BlackAut.inv k 3 φ).toFun = φ.invFun` definitionally.
  have hinv_apply : (BlackAut.inv k 3 φ).toFun (φ.toFun p) = φ.invFun (φ.toFun p) := rfl
  -- `φ.invFun (φ.toFun p) = p`.
  have hcancel : φ.invFun (φ.toFun p) = p := φ.left_inv p
  -- Chain.
  rw [hmap_v, hmap_inv, hinv_apply, hcancel, hpv]

/-- Symmetric cancellation at `n = 3`: `torusMap φ (torusMap (BlackAut.inv k 3 φ) v) = v`.
Mirror of `torusMap_inv_right`, with `torusMap_proj hn` replaced by
`torusMap_proj_n3`. -/
theorem torusMap_inv_right_n3 {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (v : Torus k 3) :
    torusMap φ (torusMap (BlackAut.inv k 3 φ) v) = v := by
  -- Same structure as `torusMap_inv_left_n3`, swapping `φ` and `BlackAut.inv k 3 φ`.
  let p : X k 3 := torusLift v
  have hpv : projT p = v := projT_lift v
  have hmap_v : torusMap (BlackAut.inv k 3 φ) v = projT (φ.invFun p) := by
    have hh := torusMap_proj_n3 (k := k) (BlackAut.inv k 3 φ) p
    rw [hpv] at hh
    -- `(BlackAut.inv k 3 φ).toFun p = φ.invFun p` definitionally.
    exact hh
  have hmap_outer := torusMap_proj_n3 φ (φ.invFun p)
  -- `φ.toFun (φ.invFun p) = p`.
  have hcancel : φ.toFun (φ.invFun p) = p := φ.right_inv p
  rw [hmap_v, hmap_outer, hcancel, hpv]

/-- **`torusMap` preserves projected black adjacency (iff) at `n = 3`.**  Mirror
of `torusMap_adj_iff`, with `torusMap_preserves_adj hn` replaced by
`torusMap_preserves_adj_n3` and `torusMap_inv_left hn` by `torusMap_inv_left_n3`. -/
theorem torusMap_adj_iff_n3 {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (v w : Torus k 3) :
    torusAdj v w ↔ torusAdj (torusMap φ v) (torusMap φ w) := by
  constructor
  · exact torusMap_preserves_adj_n3 φ
  · intro h
    -- Apply forward preservation to the inverse on the descended pair.
    have hback := torusMap_preserves_adj_n3 (BlackAut.inv k 3 φ) h
    -- Cancel via `torusMap_inv_left_n3`.
    rw [torusMap_inv_left_n3 φ v, torusMap_inv_left_n3 φ w] at hback
    exact hback

/-! ### Descent of `BlackAut` to `TorusAut` at `n = 3` -/

/-- **A `BlackAut k 3` descends to a `TorusAut k 3`** (cert-free; no `5 ≤ n`).
Mirror of `BlackAut.toTorusAut` (TorusRigidity) with the `_n3` inverse/adjacency
lemmas. -/
def BlackAut.toTorusAut_n3 {k : Nat} [NeZero k] (φ : BlackAut k 3) : TorusAut k 3 where
  toFun := torusMap φ
  invFun := torusMap (BlackAut.inv k 3 φ)
  left_inv := torusMap_inv_left_n3 φ
  right_inv := torusMap_inv_right_n3 φ
  map_adj := fun {v w} => torusMap_adj_iff_n3 φ v w

/-! ### Rooted descent at `n = 3` -/

/-- **The torus image of a rooted `BlackAut k 3` is rooted** (cert-free; no
`5 ≤ n`).  Mirror of `BlackAut.toTorusAut_rooted` (QHolonomy) with
`toTorusAut_n3`; the original proof body uses no `hn`. -/
theorem BlackAut.toTorusAut_rooted_n3 {k : Nat} [NeZero k] {φ : BlackAut k 3}
    (hroot : IsRooted φ) :
    (BlackAut.toTorusAut_n3 φ).Rooted := by
  -- Unfold the goal: `(toTorusAut_n3 φ).toFun (torusZero k 3) = torusZero k 3`.
  show torusMap φ (torusZero k 3) = torusZero k 3
  -- Unfold `torusMap` and `torusLift (torusZero) = 1`.
  show projT (φ.toFun (torusLift (torusZero k 3))) = torusZero k 3
  -- `torusLift (torusZero k 3) = (1 : X k 3)` by definitional equality.
  show projT (φ.toFun (1 : X k 3)) = torusZero k 3
  rw [hroot]
  -- `projT (1 : X k 3) = torusZero k 3` by definitional equality.
  rfl

end Extraspecial
