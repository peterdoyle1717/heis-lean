import Extraspecial.Words
import Extraspecial.Graph

/-!
# Extraspecial.SubholoDefs — the rank-k subholomorphy API (Phase 1)

The graph-cover packaging target for the principal quotient `X k n`, mirroring
the rank-1 `Census.AutGS` / `Census.subholoBlack` (`Census/Subholo.lean`):

* `Extraspecial.AutGS k n` — a group automorphism of `X k n` preserving the
  black generating set `S = {Ap, Am, Cp, Cm}` (the `maps_S` field).
* `Extraspecial.subholoBlack k n` — every *rooted* black-graph automorphism is
  induced by such a group automorphism.
* `Extraspecial.word_transport` — a **box step law** (a fixed re-labelling
  `σ : Step k → Step k` of the right-steps) transports along every word. Pure
  word algebra; the engine of `subholoBlack_of_box_step` (next packet).

This packet contains only the definitions and the pure word-transport induction;
no `5 ≤ n` geometry. The box step law it consumes is supplied later from the
torus reconstruction (`maps_axis_word_by_rootDirMap` / the arbitrary-base step
law).

G1 design audit: `notes/codex-consults/2026-06-15-g1-rankk-subholo.md`
(Codex session 019ecdf6, APPROVED — mirror rank-1; box-step architecture;
`AutGS` as a general structure, not the explicit generated subgroup).
-/

namespace Extraspecial

/-- A **group automorphism of `X k n` preserving the black generating set `S`**
(the `maps_S` field: each generator maps to a generator). The rank-k analog of
`Census.AutGS`. The target object of subholomorphy. -/
structure AutGS (k n : Nat) [NeZero n] where
  toFun : X k n → X k n
  invFun : X k n → X k n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_mul : ∀ p q, toFun (p * q) = toFun p * toFun q
  maps_S : ∀ s : Step k, ∃ s' : Step k, toFun (evalStep s) = evalStep s'

/-- **Subholomorphy** of the rank-k black graph: every rooted automorphism is
induced by a group automorphism preserving `S`. Mirror of
`Census.subholoBlack`. -/
def subholoBlack (k n : Nat) [NeZero n] : Prop :=
  ∀ φ : BlackAut k n, IsRooted φ →
    ∃ ψ : AutGS k n, ∀ g : X k n, φ.toFun g = ψ.toFun g

/-- **Word transport under a box step law.** If an automorphism `φ` re-labels
every right-step by a fixed `σ : Step k → Step k`, then it re-labels every
right-*word* by `σ` (mapped over the list). Pure induction on the word — no
metric or `5 ≤ n` input. -/
theorem word_transport (k n : Nat) [NeZero n] (φ : BlackAut k n)
    (σ : Step k → Step k)
    (hstep : ∀ (p : X k n) (s : Step k),
      φ.toFun (p * evalStep s) = φ.toFun p * evalStep (σ s)) :
    ∀ (w : Word k) (p : X k n),
      φ.toFun (p * evalWord k n w) = φ.toFun p * evalWord k n (w.map σ) := by
  intro w
  induction w with
  | nil =>
    intro p
    rw [evalWord_nil, mul_one_X, List.map_nil, evalWord_nil, mul_one_X]
  | cons s w ih =>
    intro p
    have hassoc : p * evalWord k n (s :: w) = (p * evalStep s) * evalWord k n w := by
      rw [evalWord_cons, ← mul_assoc_X]
    rw [hassoc, ih (p * evalStep s), hstep p s, List.map_cons, evalWord_cons,
      mul_assoc_X]

end Extraspecial
