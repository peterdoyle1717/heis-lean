/-
# Extraspecial.N3NoArc — black graph is not arc-transitive at n = 3 (packet N3-6d)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

Cert-free analogue of `Extraspecial.NoArc.not_arcTransitiveBlack`: the rank-`k`
black Cayley graph of `X k 3` is *not* arc-transitive.  No `5 ≤ n` hypothesis.

This is a clean mirror of the `n ≥ 5` template `not_arcTransitiveBlack`
(`Extraspecial/NoArc.lean`).  The five-step proof is reproduced verbatim with
the `_n3` swaps and `hn` dropped:

  * `arcTransitiveBlack k 3` — the candidate property (reused, n-general).

  * `not_arcTransitiveBlack_n3` — the deliverable.  Assuming `arcTransitiveBlack`,
    apply the property to the two ordered arcs `(1, A 0)` and `(1, invX (A 0))`
    (both edges from the identity vertex), giving a rooted `BlackAut φ` that
    swaps `A 0` with its inverse.  Descend to the torus via `toTorusAut_n3` and
    apply `rootDirMap_Apos_ne_Aneg_n3` (packet N3 LinearFinish) — a contradiction.

Outline of the proof (n = 3, no `hn`).

  1. From `ha : arcTransitiveBlack k 3` and the two arcs
     `blackAdjP_one_A 0 : blackAdjP 1 (A 0)` and
     `blackAdjP_one_invA 0 : blackAdjP 1 (invX (A 0))`, obtain `φ` with
     `φ.toFun 1 = 1` (so `IsRooted φ`) and `φ.toFun (A 0) = invX (A 0)`.

  2. Set `σ := rootDirMap_n3 (toTorusAut_n3 φ) ...`.  Compute
     `σ (pos, AAxis 0)` via the chain

       torusMap φ (signedAxisPoint (pos, AAxis 0))
         = projT (φ.toFun (A 0))             — `torusMap_proj_n3` + H1
         = projT (invX (A 0))                — `hflip`
         = signedAxisPoint (neg, AAxis 0)    — H2

     combined with `rootDirMap_n3_spec` and `signedAxisPoint_inj_n3`, yielding
     `σ (pos, AAxis 0) = (neg, AAxis 0)`.

  3. `rootDirMap_Apos_ne_Aneg_n3` (packet N3-9e analogue) gives a contradiction.
-/
import Extraspecial.N3LinearFinish
import Extraspecial.NoArc

namespace Extraspecial

/-! ### The target theorem (n = 3, cert-free) -/

/-- **Packet N3-6d: the black Cayley graph of `X k 3` is not arc-transitive**
(cert-free; no `5 ≤ n`).

Clean mirror of `not_arcTransitiveBlack`.  If `arcTransitiveBlack k 3` held,
there would be a `BlackAut φ` fixing the identity vertex and swapping the arc
`(1, A 0)` with `(1, invX (A 0))`.  Such a `φ` is rooted
(`hroot : φ.toFun 1 = 1`) and satisfies `hflip : φ.toFun (A 0) = invX (A 0)`.
Descending `φ` to a rooted `TorusAut` via `toTorusAut_n3` and consulting
`rootDirMap_n3`, the chain

    torusMap φ (signedAxisPoint (pos, AAxis 0))
      = projT (φ.toFun (A 0))             — `torusMap_proj_n3` + H1
      = projT (invX (A 0))                — `hflip`
      = signedAxisPoint (neg, AAxis 0)    — H2

combined with `rootDirMap_n3_spec` and `signedAxisPoint_inj_n3` shows
`σ (pos, AAxis 0) = (neg, AAxis 0)`, contradicting
`rootDirMap_Apos_ne_Aneg_n3` (packet N3 LinearFinish). -/
theorem not_arcTransitiveBlack_n3 (k : Nat) [NeZero k] : ¬ arcTransitiveBlack k 3 := by
  intro ha
  -- Step 1: the two arcs `(1, A 0)` and `(1, invX (A 0))`.
  -- We need a `Fin k` index for `A 0`; supply `⟨0, NeZero.pos k⟩`.
  let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
  have h1 : blackAdjP k 3 (1 : X k 3) (A i0) := blackAdjP_one_A i0
  have h2 : blackAdjP k 3 (1 : X k 3) (invX k 3 (A i0)) := blackAdjP_one_invA i0
  -- Step 2: apply arc-transitivity to obtain `φ`.
  obtain ⟨φ, hroot_raw, hflip⟩ := ha h1 h2
  -- `hroot_raw : φ.toFun 1 = 1` is exactly `IsRooted φ`.
  have hroot : IsRooted φ := hroot_raw
  -- Step 3: set `σ`.
  let F : TorusAut k 3 := BlackAut.toTorusAut_n3 φ
  let hF : F.Rooted := BlackAut.toTorusAut_rooted_n3 hroot
  let σ : SignedAxis k → SignedAxis k := rootDirMap_n3 F hF
  -- Step 4: compute `σ (pos, AAxis i0) = (neg, AAxis i0)`.
  -- Chain (a): `torusMap φ (signedAxisPoint (pos, AAxis i0))
  --           = projT (φ.toFun (A i0)) = projT (invX (A i0))
  --           = signedAxisPoint (neg, AAxis i0)`.
  have hchain :
      torusMap φ (signedAxisPoint ((Sign.pos, Axis.AAxis i0) : SignedAxis k)) =
        signedAxisPoint ((Sign.neg, Axis.AAxis i0) : SignedAxis k) := by
    calc torusMap φ (signedAxisPoint ((Sign.pos, Axis.AAxis i0) : SignedAxis k))
        = torusMap φ (projT (A i0 : X k 3)) := by rw [projT_A_eq_signedAxisPoint]
      _ = projT (φ.toFun (A i0 : X k 3)) := torusMap_proj_n3 φ (A i0)
      _ = projT (invX k 3 (A i0) : X k 3) := by rw [hflip]
      _ = signedAxisPoint ((Sign.neg, Axis.AAxis i0) : SignedAxis k) :=
            projT_invX_A_eq_signedAxisPoint i0
  -- Chain (b): `torusMap φ = F.toFun` (rfl), and `rootDirMap_n3_spec` gives
  -- `F.toFun (signedAxisPoint d) = signedAxisPoint (σ d)`.
  have hspec :
      torusMap φ (signedAxisPoint ((Sign.pos, Axis.AAxis i0) : SignedAxis k)) =
        signedAxisPoint (σ ((Sign.pos, Axis.AAxis i0) : SignedAxis k)) := by
    -- `F.toFun = torusMap φ` definitionally.
    show F.toFun (signedAxisPoint ((Sign.pos, Axis.AAxis i0) : SignedAxis k)) =
      signedAxisPoint (rootDirMap_n3 F hF ((Sign.pos, Axis.AAxis i0) : SignedAxis k))
    exact rootDirMap_n3_spec F hF ((Sign.pos, Axis.AAxis i0) : SignedAxis k)
  -- Combine: `signedAxisPoint (σ (pos, AAxis i0)) = signedAxisPoint (neg, AAxis i0)`.
  have hpts :
      signedAxisPoint (σ ((Sign.pos, Axis.AAxis i0) : SignedAxis k)) =
        (signedAxisPoint ((Sign.neg, Axis.AAxis i0) : SignedAxis k) : Torus k 3) :=
    hspec.symm.trans hchain
  -- `signedAxisPoint_inj_n3` collapses to `σ (pos, AAxis i0) = (neg, AAxis i0)`.
  have hσ : σ ((Sign.pos, Axis.AAxis i0) : SignedAxis k) =
      ((Sign.neg, Axis.AAxis i0) : SignedAxis k) :=
    signedAxisPoint_inj_n3 hpts
  -- Step 5: `rootDirMap_Apos_ne_Aneg_n3` produces the contradiction.
  exact rootDirMap_Apos_ne_Aneg_n3 φ hroot i0 i0 hσ

end Extraspecial
