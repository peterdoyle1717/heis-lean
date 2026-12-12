/-
# Extraspecial.N3RootDir — the n = 3 root-direction map (packet N3-5b-2)

Self-contained.  No Mathlib (core Lean 4 only).  No `native_decide`, no
`maxHeartbeats` override.  The only nonconstructive ingredient is
`Classical.choice`, entering through the `noncomputable` `rootDirMap_n3`
(exactly as in the `n ≥ 5` `rootDirMap`); everything stays cert-free re
`native_decide`.

This packet ports the `n ≥ 5` root-direction-map cluster of `TorusRigidity`
(`rootDirMap` … `rootDirMap_preserves_opposite`, lines ~1725–1848) down to
`n = 3`, *cert-free*: there is no `5 ≤ n` hypothesis.  The neighbour helper and
the `Classical.choose` definition/specification are `n`-general and are mirrored
verbatim; the bijectivity and opposite-preservation proofs swap the two
`5 ≤ n`-gated geometry inputs for their cert-free `n = 3` analogues:

  * `signedAxisPoint_inj hn`  →  `signedAxisPoint_inj_n3`
    (`N3Rigidity`, a bare `Function.Injective`, consuming the point equality
    directly);
  * `oppositeAtOrigin_iff hn`  →  `oppositeAtOrigin_iff_n3`
    (`N3Opposite`).

All `TorusAut`-level inputs (`origin_torusAdj_iff_signedAxis`,
`TorusAut.map_oppositeAtOrigin`, `TorusAut.inv`, `TorusAut.inv_rooted`,
`TorusAut.injective`, `right_inv`, `Rooted`) are `n`-general and reused directly.
The private `rootDirMap_neighbour` of `TorusRigidity` is re-derived locally as
`rootDirMap_neighbour_n3` (its proof is `n`-general and uses no `hn`).

The `n ≥ 5` originals are untouched; this file only adds the `_n3` variants.
-/

import Extraspecial.N3Opposite

namespace Extraspecial

/-! ### The root-direction map and its specification (`n = 3`) -/

/-- **Helper (`n = 3`).**  If `F` is rooted and `d : SignedAxis k`, then
`F (signedAxisPoint d)` is a `torusAdj`-neighbour of `torusZero`.

`signedAxisPoint d` is a neighbour of the origin (by
`origin_torusAdj_iff_signedAxis` reverse direction).  Apply `F.map_adj`
forward and use `hF` on the LHS endpoint.  Re-derives the `n`-general (private)
`TorusRigidity.rootDirMap_neighbour` verbatim. -/
private theorem rootDirMap_neighbour_n3 {k : Nat} [NeZero k]
    {F : TorusAut k 3} (hF : F.Rooted) (d : SignedAxis k) :
    torusAdj (torusZero k 3) (F.toFun (signedAxisPoint d)) := by
  -- `torusAdj (torusZero) (signedAxisPoint d)` from the reverse direction of
  -- `origin_torusAdj_iff_signedAxis`.
  have hd : torusAdj (torusZero k 3) (signedAxisPoint d) :=
    (origin_torusAdj_iff_signedAxis (signedAxisPoint d)).mpr ⟨d, rfl⟩
  -- Apply `F.map_adj`.
  have hF_d : torusAdj (F.toFun (torusZero k 3)) (F.toFun (signedAxisPoint d)) :=
    F.map_adj.mp hd
  -- Rewrite the LHS via `hF`.
  rw [hF] at hF_d
  exact hF_d

/-- **The root-direction map (`n = 3`).**  For a rooted `TorusAut F`,
`rootDirMap_n3 F hF d` is the unique signed axis `d'` such that
`F (signedAxisPoint d) = signedAxisPoint d'`.  Defined via `Classical.choose`
on the existential from `origin_torusAdj_iff_signedAxis`.  Cert-free analogue of
`TorusRigidity.rootDirMap`; no `5 ≤ n` hypothesis. -/
noncomputable def rootDirMap_n3 {k : Nat} [NeZero k] (F : TorusAut k 3)
    (hF : F.Rooted) (d : SignedAxis k) : SignedAxis k :=
  Classical.choose
    ((origin_torusAdj_iff_signedAxis (F.toFun (signedAxisPoint d))).mp
      (rootDirMap_neighbour_n3 hF d))

/-- **Specification of `rootDirMap_n3`.**  `F (signedAxisPoint d) = signedAxisPoint
(rootDirMap_n3 F hF d)`. -/
theorem rootDirMap_n3_spec {k : Nat} [NeZero k] (F : TorusAut k 3)
    (hF : F.Rooted) (d : SignedAxis k) :
    F.toFun (signedAxisPoint d) = signedAxisPoint (rootDirMap_n3 F hF d) :=
  Classical.choose_spec
    ((origin_torusAdj_iff_signedAxis (F.toFun (signedAxisPoint d))).mp
      (rootDirMap_neighbour_n3 hF d))

/-! ### Bijectivity of `rootDirMap_n3` -/

/-- **Injectivity of `rootDirMap_n3`.**  If `rootDirMap_n3 d = rootDirMap_n3 e`,
then both `F (signedAxisPoint d)` and `F (signedAxisPoint e)` equal the same
`signedAxisPoint`, so `F (signedAxisPoint d) = F (signedAxisPoint e)`, then
`signedAxisPoint d = signedAxisPoint e` by `F.injective`, then `d = e` by
`signedAxisPoint_inj_n3`. -/
theorem rootDirMap_n3_injective {k : Nat} [NeZero k] (F : TorusAut k 3)
    (hF : F.Rooted) :
    Function.Injective (rootDirMap_n3 F hF) := by
  intro d e hde
  have hFd : F.toFun (signedAxisPoint d) = signedAxisPoint (rootDirMap_n3 F hF d) :=
    rootDirMap_n3_spec F hF d
  have hFe : F.toFun (signedAxisPoint e) = signedAxisPoint (rootDirMap_n3 F hF e) :=
    rootDirMap_n3_spec F hF e
  rw [hde] at hFd
  have hFeq : F.toFun (signedAxisPoint d) = F.toFun (signedAxisPoint e) := hFd.trans hFe.symm
  have hpts : (signedAxisPoint d : Torus k 3) = signedAxisPoint e := F.injective hFeq
  exact signedAxisPoint_inj_n3 hpts

/-- **Surjectivity of `rootDirMap_n3`.**  Given `d' : SignedAxis k`, set
`d := rootDirMap_n3 F.inv (inv_rooted hF) d'`.  Then by `rootDirMap_n3_spec` on
`F.inv`,
  `F.invFun (signedAxisPoint d') = signedAxisPoint d`,
and applying `F.toFun` to both sides and using `F.right_inv`,
  `signedAxisPoint d' = F.toFun (signedAxisPoint d) = signedAxisPoint (rootDirMap_n3 F hF d)`.
Then `signedAxisPoint_inj_n3` gives `d' = rootDirMap_n3 d`. -/
theorem rootDirMap_n3_surjective {k : Nat} [NeZero k] (F : TorusAut k 3)
    (hF : F.Rooted) :
    Function.Surjective (rootDirMap_n3 F hF) := by
  intro d'
  -- Preimage candidate uses the inverse `TorusAut`.
  let Finv : TorusAut k 3 := TorusAut.inv F
  have hFinv_rooted : Finv.Rooted := TorusAut.inv_rooted hF
  refine ⟨rootDirMap_n3 Finv hFinv_rooted d', ?_⟩
  -- `Finv.toFun (signedAxisPoint d') = signedAxisPoint (rootDirMap_n3 Finv ... d')`,
  -- and `Finv.toFun = F.invFun` definitionally.
  have hinv_spec :
      Finv.toFun (signedAxisPoint d') =
        signedAxisPoint (rootDirMap_n3 Finv hFinv_rooted d') :=
    rootDirMap_n3_spec Finv hFinv_rooted d'
  have hinv_apply : Finv.toFun (signedAxisPoint d') = F.invFun (signedAxisPoint d') := rfl
  rw [hinv_apply] at hinv_spec
  -- Apply `F.toFun` to both sides; use `F.right_inv` to cancel.
  have happly : F.toFun (F.invFun (signedAxisPoint d')) =
      F.toFun (signedAxisPoint (rootDirMap_n3 Finv hFinv_rooted d')) := by
    rw [hinv_spec]
  rw [F.right_inv] at happly
  -- `signedAxisPoint d' = signedAxisPoint (rootDirMap_n3 F hF (rootDirMap_n3 Finv ... d'))`.
  have hFd : F.toFun (signedAxisPoint (rootDirMap_n3 Finv hFinv_rooted d')) =
      signedAxisPoint (rootDirMap_n3 F hF (rootDirMap_n3 Finv hFinv_rooted d')) :=
    rootDirMap_n3_spec F hF (rootDirMap_n3 Finv hFinv_rooted d')
  rw [hFd] at happly
  -- Conclude by `signedAxisPoint_inj_n3`.
  exact (signedAxisPoint_inj_n3 happly).symm

/-- **`rootDirMap_n3` is a bijection of `SignedAxis k`** — packaged as the pair
of `Injective`/`Surjective`, since core Lean has no `Function.Bijective`. -/
theorem rootDirMap_n3_bijective {k : Nat} [NeZero k] (F : TorusAut k 3)
    (hF : F.Rooted) :
    Function.Injective (rootDirMap_n3 F hF) ∧ Function.Surjective (rootDirMap_n3 F hF) :=
  ⟨rootDirMap_n3_injective F hF, rootDirMap_n3_surjective F hF⟩

/-! ### `rootDirMap_n3` commutes with `opposite` -/

/-- **`rootDirMap_n3` is a signed permutation: it commutes with `opposite`.**

By `oppositeAtOrigin_iff_n3` reverse direction (instantiated at `d` and `opposite d`),
`(signedAxisPoint d, signedAxisPoint (opposite d))` satisfies `oppositeAtOrigin`.
A rooted `TorusAut` preserves `oppositeAtOrigin` (`map_oppositeAtOrigin`), so
`(F (signedAxisPoint d), F (signedAxisPoint (opposite d)))` satisfies
`oppositeAtOrigin`.  By `rootDirMap_n3_spec`, these are
`(signedAxisPoint (rootDirMap_n3 d), signedAxisPoint (rootDirMap_n3 (opposite d)))`.
Then `oppositeAtOrigin_iff_n3` forward direction gives
`rootDirMap_n3 (opposite d) = opposite (rootDirMap_n3 d)`. -/
theorem rootDirMap_n3_preserves_opposite {k : Nat} [NeZero k]
    (F : TorusAut k 3) (hF : F.Rooted) (d : SignedAxis k) :
    rootDirMap_n3 F hF (opposite d) = opposite (rootDirMap_n3 F hF d) := by
  -- (i) `(signedAxisPoint d, signedAxisPoint (opposite d))` is `oppositeAtOrigin`.
  have hopp : oppositeAtOrigin (signedAxisPoint d : Torus k 3) (signedAxisPoint (opposite d)) :=
    (oppositeAtOrigin_iff_n3 d (opposite d)).mpr rfl
  -- (ii) `F` preserves `oppositeAtOrigin`.
  have hFopp : oppositeAtOrigin (F.toFun (signedAxisPoint d : Torus k 3))
      (F.toFun (signedAxisPoint (opposite d))) :=
    TorusAut.map_oppositeAtOrigin hF hopp
  -- (iii) Rewrite by `rootDirMap_n3_spec`.
  rw [rootDirMap_n3_spec F hF d, rootDirMap_n3_spec F hF (opposite d)] at hFopp
  -- (iv) Now apply `oppositeAtOrigin_iff_n3` forward direction.
  have hd' : rootDirMap_n3 F hF (opposite d) = opposite (rootDirMap_n3 F hF d) :=
    (oppositeAtOrigin_iff_n3 (rootDirMap_n3 F hF d) (rootDirMap_n3 F hF (opposite d))).mp hFopp
  exact hd'

end Extraspecial
