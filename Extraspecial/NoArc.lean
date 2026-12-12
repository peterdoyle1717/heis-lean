/-
# Extraspecial.NoArc — black graph is not arc-transitive (packet 10a)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

This packet derives the half-transitivity negation: the rank-`k` black Cayley
graph of `X k n` (`n ≥ 5`) is *not* arc-transitive.

  * `arcTransitiveBlack k n` — the candidate property: for any two ordered
    black-adjacent pairs `(p, q)` and `(r, s)`, there is a `BlackAut k n`
    sending the first to the second.

  * `not_arcTransitiveBlack` — the deliverable.  Assuming `arcTransitiveBlack`,
    apply the property to the two ordered arcs `(1, A 0)` and `(1, invX (A 0))`
    (both edges from the identity vertex), giving a rooted `BlackAut φ` that
    swaps `A 0` with its inverse.  Descend to the torus and apply
    `rootDirMap_Apos_ne_Aneg` (packet 9e) — a contradiction.

Outline of the proof.

  1. From `ha : arcTransitiveBlack k n` and the two arcs
     `blackAdjP_one_A 0 : blackAdjP 1 (A 0)` and
     `blackAdjP_one_invA 0 : blackAdjP 1 (invX (A 0))`, obtain `φ` with
     `φ.toFun 1 = 1` (so `IsRooted φ`) and `φ.toFun (A 0) = invX (A 0)`.

  2. Set `σ := rootDirMap (toTorusAut hn φ) ...`.  Compute
     `σ (pos, AAxis 0)` via the chain

       torusMap φ (signedAxisPoint (pos, AAxis 0))
         = torusMap φ (projT (A 0))                [projT_A_eq_signedAxisPoint]
         = projT (φ.toFun (A 0))                   [torusMap_proj]
         = projT (invX k n (A 0))                  [hflip]
         = signedAxisPoint (neg, AAxis 0)          [projT_invX_A_eq_signedAxisPoint]

     and the `rootDirMap_spec` identity

       torusMap φ (signedAxisPoint (pos, AAxis 0))
         = signedAxisPoint (σ (pos, AAxis 0)).

     `signedAxisPoint_inj hn` gives `σ (pos, AAxis 0) = (neg, AAxis 0)`.

  3. `rootDirMap_Apos_ne_Aneg hn φ hroot 0 0` produces the contradiction.

The bridging helpers H1 / H2 (`projT_A_eq_signedAxisPoint`,
`projT_invX_A_eq_signedAxisPoint`) follow from `projT_evalStep_signedAxis`
applied to `(Sign.pos, Axis.AAxis i)` / `(Sign.neg, Axis.AAxis i)`, using
`evalStep (Step.Ap i) = A i` and `evalStep (Step.Am i) = invX k n (A i)`
definitionally.
-/

import Extraspecial.LinearFinish

namespace Extraspecial

/-! ### H1 — `projT (A i) = signedAxisPoint (pos, AAxis i)` -/

/-- The torus projection of the positive `a`-generator `A i` is the positive
`A`-axis point. -/
theorem projT_A_eq_signedAxisPoint {k n : Nat} [NeZero n] (i : Fin k) :
    projT (A i : X k n) = signedAxisPoint ((Sign.pos, Axis.AAxis i) : SignedAxis k) := by
  -- `evalStep (Step.Ap i) = A i` definitionally, so this is
  -- `projT_evalStep_signedAxis` at `(pos, AAxis i)`.
  exact projT_evalStep_signedAxis (Sign.pos, Axis.AAxis i)

/-! ### H2 — `projT (invX (A i)) = signedAxisPoint (neg, AAxis i)` -/

/-- The torus projection of the inverse of the positive `a`-generator is the
negative `A`-axis point. -/
theorem projT_invX_A_eq_signedAxisPoint {k n : Nat} [NeZero n] (i : Fin k) :
    projT (invX k n (A i) : X k n) =
      signedAxisPoint ((Sign.neg, Axis.AAxis i) : SignedAxis k) := by
  -- `evalStep (Step.Am i) = invX k n (A i)` definitionally, so this is
  -- `projT_evalStep_signedAxis` at `(neg, AAxis i)`.
  exact projT_evalStep_signedAxis (Sign.neg, Axis.AAxis i)

/-! ### H3 — `blackAdjP 1 (A i)` and H4 — `blackAdjP 1 (invX (A i))` -/

/-- The identity is black-adjacent to the positive `a`-generator `A i`, via the
directed black step `Ap i`. -/
theorem blackAdjP_one_A {k n : Nat} [NeZero n] (i : Fin k) :
    blackAdjP k n (1 : X k n) (A i) := by
  -- Witness step: `Ap i`.  `1 * evalStep (Ap i) = 1 * A i = A i` by `one_mul_X`.
  refine ⟨Step.Ap i, ?_⟩
  -- Goal: `A i = 1 * evalStep (Step.Ap i)`.  `evalStep (Ap i) = A i`
  -- definitionally; `1 * A i = A i` by `one_mul_X`.
  show A i = 1 * (A i : X k n)
  exact (one_mul_X k n (A i)).symm

/-- The identity is black-adjacent to the inverse of `A i`, via the directed
black step `Am i`. -/
theorem blackAdjP_one_invA {k n : Nat} [NeZero n] (i : Fin k) :
    blackAdjP k n (1 : X k n) (invX k n (A i)) := by
  -- Witness step: `Am i`.  `1 * evalStep (Am i) = 1 * invX (A i) = invX (A i)`.
  refine ⟨Step.Am i, ?_⟩
  show invX k n (A i) = 1 * (invX k n (A i) : X k n)
  exact (one_mul_X k n (invX k n (A i))).symm

/-! ### The arc-transitivity property -/

/-- **Arc-transitivity for the black Cayley graph.**  Every two ordered black
arcs are related by some black-graph automorphism. -/
def arcTransitiveBlack (k n : Nat) [NeZero k] [NeZero n] : Prop :=
  ∀ {p q r s : X k n},
    blackAdjP k n p q →
    blackAdjP k n r s →
    ∃ φ : BlackAut k n, φ.toFun p = r ∧ φ.toFun q = s

/-! ### The target theorem -/

/-- **Packet 10a: the black Cayley graph of `X k n` is not arc-transitive**
(for `n ≥ 5`).

If it were, there would be a `BlackAut φ` fixing the identity vertex and
swapping the arc `(1, A 0)` with `(1, invX (A 0))`.  Such a `φ` is rooted
(`hroot : φ.toFun 1 = 1`) and satisfies `hflip : φ.toFun (A 0) = invX (A 0)`.
Descending `φ` to a rooted `TorusAut` and consulting `rootDirMap`, the
chain

    torusMap φ (signedAxisPoint (pos, AAxis 0))
      = projT (φ.toFun (A 0))             — `torusMap_proj` + H1
      = projT (invX (A 0))                — `hflip`
      = signedAxisPoint (neg, AAxis 0)    — H2

combined with `rootDirMap_spec` and `signedAxisPoint_inj hn` shows
`σ (pos, AAxis 0) = (neg, AAxis 0)`, contradicting
`rootDirMap_Apos_ne_Aneg` (packet 9e). -/
theorem not_arcTransitiveBlack
    (k n : Nat) [NeZero k] [NeZero n] (hn : 5 ≤ n) :
    ¬ arcTransitiveBlack k n := by
  intro ha
  -- Step 1: the two arcs `(1, A 0)` and `(1, invX (A 0))`.
  -- We need a `Fin k` index for `A 0`; supply `⟨0, NeZero.pos k⟩`.
  let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
  have h1 : blackAdjP k n (1 : X k n) (A i0) := blackAdjP_one_A i0
  have h2 : blackAdjP k n (1 : X k n) (invX k n (A i0)) := blackAdjP_one_invA i0
  -- Step 2: apply arc-transitivity to obtain `φ`.
  obtain ⟨φ, hroot_raw, hflip⟩ := ha h1 h2
  -- `hroot_raw : φ.toFun 1 = 1` is exactly `IsRooted φ`.
  have hroot : IsRooted φ := hroot_raw
  -- Step 3: set `σ`.
  let F : TorusAut k n := BlackAut.toTorusAut hn φ
  let hF : F.Rooted := BlackAut.toTorusAut_rooted hn hroot
  let σ : SignedAxis k → SignedAxis k := rootDirMap F hF hn
  -- Step 4: compute `σ (pos, AAxis i0) = (neg, AAxis i0)`.
  -- Chain (a): `torusMap φ (signedAxisPoint (pos, AAxis i0))
  --           = projT (φ.toFun (A i0)) = projT (invX (A i0))
  --           = signedAxisPoint (neg, AAxis i0)`.
  have hchain :
      torusMap φ (signedAxisPoint ((Sign.pos, Axis.AAxis i0) : SignedAxis k)) =
        signedAxisPoint ((Sign.neg, Axis.AAxis i0) : SignedAxis k) := by
    calc torusMap φ (signedAxisPoint ((Sign.pos, Axis.AAxis i0) : SignedAxis k))
        = torusMap φ (projT (A i0 : X k n)) := by rw [projT_A_eq_signedAxisPoint]
      _ = projT (φ.toFun (A i0 : X k n)) := torusMap_proj hn φ (A i0)
      _ = projT (invX k n (A i0) : X k n) := by rw [hflip]
      _ = signedAxisPoint ((Sign.neg, Axis.AAxis i0) : SignedAxis k) :=
            projT_invX_A_eq_signedAxisPoint i0
  -- Chain (b): `torusMap φ = F.toFun` (rfl), and `rootDirMap_spec` gives
  -- `F.toFun (signedAxisPoint d) = signedAxisPoint (σ d)`.
  have hspec :
      torusMap φ (signedAxisPoint ((Sign.pos, Axis.AAxis i0) : SignedAxis k)) =
        signedAxisPoint (σ ((Sign.pos, Axis.AAxis i0) : SignedAxis k)) := by
    -- `F.toFun = torusMap φ` definitionally.
    show F.toFun (signedAxisPoint ((Sign.pos, Axis.AAxis i0) : SignedAxis k)) =
      signedAxisPoint (rootDirMap F hF hn ((Sign.pos, Axis.AAxis i0) : SignedAxis k))
    exact rootDirMap_spec F hF hn ((Sign.pos, Axis.AAxis i0) : SignedAxis k)
  -- Combine: `signedAxisPoint (σ (pos, AAxis i0)) = signedAxisPoint (neg, AAxis i0)`.
  have hpts :
      signedAxisPoint (σ ((Sign.pos, Axis.AAxis i0) : SignedAxis k)) =
        (signedAxisPoint ((Sign.neg, Axis.AAxis i0) : SignedAxis k) : Torus k n) :=
    hspec.symm.trans hchain
  -- `signedAxisPoint_inj hn` collapses to `σ (pos, AAxis i0) = (neg, AAxis i0)`.
  have hσ : σ ((Sign.pos, Axis.AAxis i0) : SignedAxis k) =
      ((Sign.neg, Axis.AAxis i0) : SignedAxis k) :=
    signedAxisPoint_inj hn hpts
  -- Step 5: `rootDirMap_Apos_ne_Aneg` produces the contradiction.
  exact rootDirMap_Apos_ne_Aneg hn φ hroot i0 i0 hσ

end Extraspecial
