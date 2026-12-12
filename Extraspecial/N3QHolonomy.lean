/-
# Extraspecial.N3QHolonomy — q-holonomy at `n = 3` (packet N3-6a)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

Cert-free `n = 3` mirror of `Extraspecial.QHolonomy`.  Establishes the
`qSign`-holonomy layer at `n = 3`: a rooted `BlackAut k 3` sends the central
red point `Z` to `Z` or `invX Z`, and `qSign` is preserved (up to a global
sign) under `rootDirMap_n3`.

The development mirrors the `5 ≤ n` originals with the standard `_n3` swaps:

  * `BlackAut.toTorusAut hn φ` → `BlackAut.toTorusAut_n3 φ`;
  * `BlackAut.toTorusAut_rooted hn hroot` → `BlackAut.toTorusAut_rooted_n3 hroot`;
  * `rootDirMap … hn` → `rootDirMap_n3 …`;
  * `torusMap_proj hn φ` → `torusMap_proj_n3 φ`;
  * `axis_iter_preservation F hF hn …` → `axis_iter_preservation_n3 F hF …`;
  * `black_neighbor_eq_of_proj hn …` → `black_neighbor_eq_of_proj_n3 …`;
  * the `5 ≤ n` hypothesis `hn` is dropped throughout.

The ONE non-mechanical change is the `Z`-cases route.  The originals
`rooted_maps_Z_cases` / `rooted_maps_invX_Z_cases` go through the Phase-3
native-cert `redPred`/`root_red` machinery; at `n = 3` we use instead the
graph-local `red3` predicate (`N3Red`/`N3Straight`), keeping the axiom
footprint FOUNDATIONAL (no native certs).

The n-general helpers `qSign_eq_one_or_neg_one`, `Z_ne_invX_Z`, `evalWord_axis_n`,
`zEpsPow_one`/`zEpsPow_neg_one`, `projT_evalWord_replicate`,
`evalWord_replicate_succ`, `projT_mul_evalStep`, `torusStepIter` are reused
directly from the earlier packets (transitively imported via `N3Diagonal`).
-/

import Extraspecial.N3Diagonal
import Extraspecial.N3AxisCycle

namespace Extraspecial

/-! ### Main target — reconstruction of axis words under a rooted `BlackAut k 3` -/

/-- **Axis-word reconstruction under a rooted `BlackAut k 3`** (cert-free; no
`5 ≤ n`).  Mirror of `maps_axis_word_by_rootDirMap` (QHolonomy) with the `_n3`
swaps.  If `φ : BlackAut k 3` is rooted (fixes `1 : X k 3`) and `d : SignedAxis k`,
then for every `r : Nat`, `φ` sends the axis word in direction `d` to the axis
word in the image direction `rootDirMap_n3 (toTorusAut_n3 φ) … d`. -/
theorem maps_axis_word_by_rootDirMap_n3
    {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (hroot : IsRooted φ)
    (d : SignedAxis k) (r : Nat) :
    φ.toFun (evalWord k 3 (List.replicate r (signedAxisStep d))) =
      evalWord k 3 (List.replicate r
        (signedAxisStep (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
          (BlackAut.toTorusAut_rooted_n3 hroot) d))) := by
  -- Abbreviate the descended automorphism, its rootedness, and the image
  -- direction.  These match the literal expressions in the goal definitionally.
  let F : TorusAut k 3 := BlackAut.toTorusAut_n3 φ
  let hF : F.Rooted := BlackAut.toTorusAut_rooted_n3 hroot
  let d' : SignedAxis k := rootDirMap_n3 F hF d
  -- Induction on `r`.
  induction r with
  | zero =>
    -- Both sides are `1 : X k 3`; LHS uses `hroot`.
    show φ.toFun 1 = 1
    exact hroot
  | succ r ih =>
    -- Name the prefix: `p = evalWord (replicate r (signedAxisStep d))`.
    let p : X k 3 := evalWord k 3 (List.replicate r (signedAxisStep d))
    -- The IH (in terms of `p`).
    have hih : φ.toFun p = evalWord k 3 (List.replicate r (signedAxisStep d')) := ih
    -- Black adjacency `p → p * evalStep s` (with `s = signedAxisStep d`).
    have hadjP : blackAdjP k 3 p (p * evalStep (signedAxisStep d)) :=
      ⟨signedAxisStep d, rfl⟩
    -- Push through `φ`.
    have hadjQ : blackAdjP k 3 (φ.toFun p)
        (φ.toFun (p * evalStep (signedAxisStep d))) :=
      (φ.map_black p (p * evalStep (signedAxisStep d))).mp hadjP
    -- Projection of `p` matches the `r`th torus iterate.
    have hproj_p : projT p = torusStepIter (signedAxisStep d) r (torusZero k 3) :=
      projT_evalWord_replicate d r
    -- Image projection: `projT (φ p) = torusStepIter s' r torusZero`,
    -- via `torusMap_proj_n3` and `axis_iter_preservation_n3`.
    have hF_q : projT (φ.toFun p)
        = torusStepIter (signedAxisStep d') r (torusZero k 3) := by
      -- `projT (φ p) = torusMap φ (projT p) = F (projT p)`.
      rw [← torusMap_proj_n3 φ, hproj_p]
      -- `F (torusStepIter s r torusZero) = torusStepIter s' r torusZero`.
      exact axis_iter_preservation_n3 F hF d r
    -- The key projection chain: `projT (φ (p * evalStep s)) = torusStep s'
    -- (projT (φ p))`.
    have hproj_chain : projT (φ.toFun (p * evalStep (signedAxisStep d)))
        = torusStep (signedAxisStep d') (projT (φ.toFun p)) := by
      -- LHS = `torusMap φ (projT (p * evalStep s))`  [torusMap_proj_n3, reversed]
      --     = `torusMap φ (torusStep s (projT p))`   [projT_mul_evalStep]
      --     = `F (torusStepIter s (r+1) torusZero)`  [hproj_p + def of iter]
      --     = `torusStepIter s' (r+1) torusZero`     [axis_iter_preservation_n3]
      --     = `torusStep s' (torusStepIter s' r torusZero)` [def of iter]
      --     = `torusStep s' (projT (φ p))`           [hF_q, reversed]
      rw [← torusMap_proj_n3 φ, projT_mul_evalStep, hproj_p]
      show F.toFun (torusStepIter (signedAxisStep d) (r+1) (torusZero k 3))
        = torusStep (signedAxisStep d')
            (projT (φ.toFun p))
      rw [axis_iter_preservation_n3 F hF d (r+1)]
      show torusStep (signedAxisStep d')
              (torusStepIter (signedAxisStep d') r (torusZero k 3))
        = torusStep (signedAxisStep d') (projT (φ.toFun p))
      rw [hF_q]
    -- Apply `black_neighbor_eq_of_proj_n3`: from black adjacency + matching
    -- projection identity, conclude the X-level multiplication.
    have hφ_mul : φ.toFun (p * evalStep (signedAxisStep d))
        = φ.toFun p * evalStep (signedAxisStep d') :=
      black_neighbor_eq_of_proj_n3 (signedAxisStep d') hadjQ hproj_chain
    -- Reduce the main goal.
    -- LHS = φ (evalWord (replicate (r+1) s))
    --     = φ (p * evalStep s)                 [evalWord_replicate_succ + def of p]
    --     = φ p * evalStep s'                  [hφ_mul]
    --     = evalWord (replicate r s') * evalStep s'  [ih]
    --     = evalWord (replicate (r+1) s')      [evalWord_replicate_succ, reversed]
    show φ.toFun (evalWord k 3 (List.replicate (r+1) (signedAxisStep d))) =
      evalWord k 3 (List.replicate (r+1) (signedAxisStep d'))
    rw [evalWord_replicate_succ]
    -- The `evalWord (replicate r (signedAxisStep d))` is `p` definitionally.
    show φ.toFun (p * evalStep (signedAxisStep d))
      = evalWord k 3 (List.replicate (r+1) (signedAxisStep d'))
    rw [hφ_mul, hih, evalWord_replicate_succ]

/-! ### `φ` preserves `zEpsPow (qSign d)` up to the image direction -/

/-- **`qHolonomy_preserved_n3`** (cert-free; no `5 ≤ n`).  Under a rooted
`BlackAut k 3`, `φ (zEpsPow (qSign d))` equals `zEpsPow (qSign (rootDirMap_n3 … d))`.
Mirror of `qHolonomy_preserved`: apply `maps_axis_word_by_rootDirMap_n3` at
`r = 3`; both sides reduce via `evalWord_axis_n` to the target. -/
theorem qHolonomy_preserved_n3
    {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (hroot : IsRooted φ) (d : SignedAxis k) :
    φ.toFun (zEpsPow k 3 (qSign d)) =
      zEpsPow k 3
        (qSign (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
          (BlackAut.toTorusAut_rooted_n3 hroot) d)) := by
  -- Apply the reconstruction at r = 3.
  have hword := maps_axis_word_by_rootDirMap_n3 φ hroot d 3
  -- Rewrite LHS via evalWord_axis_n.
  rw [evalWord_axis_n] at hword
  -- Rewrite RHS via evalWord_axis_n.
  rw [evalWord_axis_n] at hword
  exact hword

/-! ### Under a rooted `BlackAut k 3`, `φ Z ∈ {Z, invX Z}` (red3 route) -/

/-- **`rooted_maps_Z_cases_n3`** (cert-free; no `5 ≤ n`).  If `φ : BlackAut k 3`
is rooted, then `φ.toFun (Z k 3)` is either `Z k 3` or `invX k 3 (Z k 3)`.

The `n = 3` route replaces the Phase-3 `redPred`/`root_red` machinery by the
graph-local `red3` predicate: `red3 1 Z` holds (`red3_of_Z 1`, after `one_mul_X`),
`φ` preserves `red3` (`BlackAut.maps_red3_iff`), `hroot` collapses `φ 1 = 1`, and
`red3_iff_z` characterises `φ Z ∈ {1·Z, 1·invX Z} = {Z, invX Z}`. -/
theorem rooted_maps_Z_cases_n3
    {k : Nat} [NeZero k] {φ : BlackAut k 3}
    (hroot : IsRooted φ) :
    φ.toFun (Z k 3) = Z k 3 ∨ φ.toFun (Z k 3) = invX k 3 (Z k 3) := by
  -- red3 1 Z holds (graph-local; from red3_of_Z at p = 1, simplifying 1 * Z = Z).
  have h1Z : red3 (1 : X k 3) (Z k 3) := by
    have h := red3_of_Z (1 : X k 3)
    rwa [one_mul_X] at h
  -- Push through φ via maps_red3_iff.
  have hφ : red3 (φ.toFun (1 : X k 3)) (φ.toFun (Z k 3)) :=
    (φ.maps_red3_iff (1 : X k 3) (Z k 3)).mp h1Z
  -- Use rootedness.
  rw [hroot] at hφ
  -- Apply red3_iff_z: φ Z = 1 * Z ∨ φ Z = 1 * invX Z.
  have hcases := (red3_iff_z (1 : X k 3) (φ.toFun (Z k 3))).mp hφ
  rwa [one_mul_X, one_mul_X] at hcases

/-- **`rooted_maps_invX_Z_cases_n3`** (cert-free; no `5 ≤ n`).  Under a rooted
`BlackAut k 3`, `φ (invX Z) ∈ {Z, invX Z}`.  Same `red3` route as
`rooted_maps_Z_cases_n3` but starting from `red3 1 (invX Z)` (`red3_of_invX_Z 1`,
after `one_mul_X`). -/
theorem rooted_maps_invX_Z_cases_n3
    {k : Nat} [NeZero k] {φ : BlackAut k 3}
    (hroot : IsRooted φ) :
    φ.toFun (invX k 3 (Z k 3)) = Z k 3 ∨
      φ.toFun (invX k 3 (Z k 3)) = invX k 3 (Z k 3) := by
  have h1Zinv : red3 (1 : X k 3) (invX k 3 (Z k 3)) := by
    have h := red3_of_invX_Z (1 : X k 3)
    rwa [one_mul_X] at h
  have hφ : red3 (φ.toFun (1 : X k 3)) (φ.toFun (invX k 3 (Z k 3))) :=
    (φ.maps_red3_iff (1 : X k 3) (invX k 3 (Z k 3))).mp h1Zinv
  rw [hroot] at hφ
  have hcases := (red3_iff_z (1 : X k 3) (φ.toFun (invX k 3 (Z k 3)))).mp hφ
  rwa [one_mul_X, one_mul_X] at hcases

/-! ### Injectivity packaging: `φ (invX Z)` is determined by `φ Z` -/

/-- **`rooted_maps_invX_Z_of_Z_n3`** (cert-free; no `5 ≤ n`).  If `φ : BlackAut k 3`
is rooted and `φ Z = Z`, then `φ (invX Z) = invX Z`.  Mirror of
`rooted_maps_invX_Z_of_Z`: the `Z`-branch of `rooted_maps_invX_Z_cases_n3`
contradicts via `φ.injective` and `Z_ne_invX_Z`. -/
theorem rooted_maps_invX_Z_of_Z_n3
    {k : Nat} [NeZero k] {φ : BlackAut k 3}
    (hroot : IsRooted φ) (hφZ : φ.toFun (Z k 3) = Z k 3) :
    φ.toFun (invX k 3 (Z k 3)) = invX k 3 (Z k 3) := by
  rcases rooted_maps_invX_Z_cases_n3 hroot with hcase | hcase
  · -- φ (invX Z) = Z; combine with hφZ to get φ (invX Z) = φ Z; inject to get invX Z = Z.
    exfalso
    have heq : φ.toFun (invX k 3 (Z k 3)) = φ.toFun (Z k 3) := by rw [hcase, hφZ]
    have hZZ : invX k 3 (Z k 3) = Z k 3 := φ.injective heq
    exact (Z_ne_invX_Z (by omega : 3 ≤ 3)) hZZ.symm
  · exact hcase

/-- **`rooted_maps_invX_Z_of_invX_Z_n3`** (cert-free; no `5 ≤ n`).  If
`φ : BlackAut k 3` is rooted and `φ Z = invX Z`, then `φ (invX Z) = Z`.  Mirror of
`rooted_maps_invX_Z_of_invX_Z` (dual injectivity argument). -/
theorem rooted_maps_invX_Z_of_invX_Z_n3
    {k : Nat} [NeZero k] {φ : BlackAut k 3}
    (hroot : IsRooted φ) (hφZ : φ.toFun (Z k 3) = invX k 3 (Z k 3)) :
    φ.toFun (invX k 3 (Z k 3)) = Z k 3 := by
  rcases rooted_maps_invX_Z_cases_n3 hroot with hcase | hcase
  · exact hcase
  · -- φ (invX Z) = invX Z = φ Z; inject to get invX Z = Z.
    exfalso
    have heq : φ.toFun (invX k 3 (Z k 3)) = φ.toFun (Z k 3) := by rw [hcase, hφZ]
    have hZZ : invX k 3 (Z k 3) = Z k 3 := φ.injective heq
    exact (Z_ne_invX_Z (by omega : 3 ≤ 3)) hZZ.symm

/-! ### qSign preservation cases (binary disjunct) -/

/-- **`qSign_preservation_cases_n3`** (cert-free; no `5 ≤ n`).  Under a rooted
`BlackAut k 3`, either:
  * `φ Z = Z` and `qSign (rootDirMap_n3 … d) = qSign d` for every `d`; or
  * `φ Z = invX Z` and `qSign (rootDirMap_n3 … d) = -qSign d` for every `d`.

Mirror of `qSign_preservation_cases`: split on `rooted_maps_Z_cases_n3`, use
`qHolonomy_preserved_n3` + `qSign_eq_one_or_neg_one` + `zEpsPow_one`/`zEpsPow_neg_one`
+ `rooted_maps_invX_Z_of_Z_n3`/`rooted_maps_invX_Z_of_invX_Z_n3`; contradictory
subcases close via `Z_ne_invX_Z`. -/
theorem qSign_preservation_cases_n3
    {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (hroot : IsRooted φ) :
    (φ.toFun (Z k 3) = Z k 3 ∧
      ∀ d, qSign (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
        (BlackAut.toTorusAut_rooted_n3 hroot) d) = qSign d) ∨
    (φ.toFun (Z k 3) = invX k 3 (Z k 3) ∧
      ∀ d, qSign (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
        (BlackAut.toTorusAut_rooted_n3 hroot) d) = - qSign d) := by
  -- Abbreviate the image direction.
  let dM : SignedAxis k → SignedAxis k :=
    fun d => rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
      (BlackAut.toTorusAut_rooted_n3 hroot) d
  -- The basic identity from qHolonomy_preserved_n3.
  have hQH : ∀ d : SignedAxis k,
      φ.toFun (zEpsPow k 3 (qSign d)) = zEpsPow k 3 (qSign (dM d)) :=
    fun d => qHolonomy_preserved_n3 φ hroot d
  -- Case-split on φ Z.
  rcases rooted_maps_Z_cases_n3 hroot with hZcase | hZcase
  · -- φ Z = Z.  Also have φ (invX Z) = invX Z by injectivity packaging.
    have hZinv : φ.toFun (invX k 3 (Z k 3)) = invX k 3 (Z k 3) :=
      rooted_maps_invX_Z_of_Z_n3 hroot hZcase
    -- Show qSign (dM d) = qSign d for every d.
    refine Or.inl ⟨hZcase, ?_⟩
    intro d
    -- Build the φ-identity at d.
    have hφd := hQH d
    -- Case-split on qSign d and qSign (dM d).
    rcases qSign_eq_one_or_neg_one d with hd | hd
    · -- qSign d = 1.
      rw [hd] at hφd
      -- LHS = φ (zEpsPow 1) = φ Z = Z.
      rw [zEpsPow_one] at hφd
      rw [hZcase] at hφd
      -- hφd : Z = zEpsPow k 3 (qSign (dM d))
      rcases qSign_eq_one_or_neg_one (dM d) with hdm | hdm
      · -- qSign (dM d) = 1 — matches; rewrite goal.
        rw [hdm, hd]
      · -- qSign (dM d) = -1: zEpsPow (-1) = invX Z, contradiction Z = invX Z.
        rw [hdm, zEpsPow_neg_one] at hφd
        exact absurd hφd (Z_ne_invX_Z (by omega : 3 ≤ 3))
    · -- qSign d = -1.
      rw [hd] at hφd
      -- LHS = φ (zEpsPow (-1)) = φ (invX Z) = invX Z.
      rw [zEpsPow_neg_one] at hφd
      rw [hZinv] at hφd
      -- hφd : invX Z = zEpsPow k 3 (qSign (dM d))
      rcases qSign_eq_one_or_neg_one (dM d) with hdm | hdm
      · -- qSign (dM d) = 1: zEpsPow 1 = Z, so invX Z = Z, contradiction.
        rw [hdm, zEpsPow_one] at hφd
        exact absurd hφd.symm (Z_ne_invX_Z (by omega : 3 ≤ 3))
      · rw [hdm, hd]
  · -- φ Z = invX Z.  Also have φ (invX Z) = Z by injectivity packaging.
    have hZinv : φ.toFun (invX k 3 (Z k 3)) = Z k 3 :=
      rooted_maps_invX_Z_of_invX_Z_n3 hroot hZcase
    refine Or.inr ⟨hZcase, ?_⟩
    intro d
    have hφd := hQH d
    rcases qSign_eq_one_or_neg_one d with hd | hd
    · -- qSign d = 1.
      rw [hd] at hφd
      rw [zEpsPow_one] at hφd
      rw [hZcase] at hφd
      -- hφd : invX Z = zEpsPow k 3 (qSign (dM d))
      rcases qSign_eq_one_or_neg_one (dM d) with hdm | hdm
      · -- qSign (dM d) = 1: zEpsPow 1 = Z, contradiction invX Z = Z.
        rw [hdm, zEpsPow_one] at hφd
        exact absurd hφd.symm (Z_ne_invX_Z (by omega : 3 ≤ 3))
      · -- qSign (dM d) = -1: matches.  Show -qSign d = -1 = qSign (dM d).
        rw [hdm, hd]
    · -- qSign d = -1.
      rw [hd] at hφd
      rw [zEpsPow_neg_one] at hφd
      rw [hZinv] at hφd
      -- hφd : Z = zEpsPow k 3 (qSign (dM d))
      rcases qSign_eq_one_or_neg_one (dM d) with hdm | hdm
      · -- matches: qSign (dM d) = 1, -qSign d = 1.
        rw [hdm, hd]; decide
      · -- contradiction: zEpsPow (-1) = invX Z = Z.
        rw [hdm, zEpsPow_neg_one] at hφd
        exact absurd hφd (Z_ne_invX_Z (by omega : 3 ≤ 3))

end Extraspecial
