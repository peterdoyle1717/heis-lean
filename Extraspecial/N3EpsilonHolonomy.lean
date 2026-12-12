/-
# Extraspecial.N3EpsilonHolonomy — ε-holonomy at `n = 3` (packet N3-6b)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

Cert-free `n = 3` mirror of `Extraspecial.EpsilonHolonomy`.  Establishes the
commutator-square ε-holonomy layer at `n = 3`: a rooted `BlackAut k 3` sends the
four-step word `[s_d, s_e, s_{opp d}, s_{opp e}]` evaluation to the analogous
evaluation in the rooted-direction-mapped image directions, hence preserves the
commutator-square `ε` up to the `rootDirMap_n3` image (and a global sign tied to
where `φ` sends the central red point `Z`).

The development mirrors the `5 ≤ n` originals with the standard `_n3` swaps:

  * `torusMap_diagonal F hF hn hde hne_opp` → `torusMap_diagonal_n3 F hF hde hne_opp`
    (`d e` implicit on both; the `5 ≤ n` argument is dropped);
  * `BlackAut.toTorusAut hn φ` → `BlackAut.toTorusAut_n3 φ`;
  * `BlackAut.toTorusAut_rooted hn hroot` → `BlackAut.toTorusAut_rooted_n3 hroot`;
  * `rootDirMap … hn` → `rootDirMap_n3 …` (and `_spec` / `_preserves_opposite`);
  * `black_neighbor_eq_of_proj hn …` → `black_neighbor_eq_of_proj_n3 s …`
    (the `n = 3` version takes the `Step` argument explicitly);
  * `torusMap_proj hn φ` → `torusMap_proj_n3 φ`;
  * `rooted_maps_Z_cases hn hroot` → `rooted_maps_Z_cases_n3 hroot`
    (and the `invX_Z` companions);
  * `Z_ne_invX_Z (… : 3 ≤ n)` → `Z_ne_invX_Z (by omega : 3 ≤ 3)`;
  * the `5 ≤ n` hypothesis `hn` is dropped throughout.

The n-general public helpers `commWord`, `evalWord_commWord`,
`evalWord_commWord_diagonal_eq_one`, `evalWord_commWord_opposite_eq_one`,
`torusStep_opposite_torusDiagonal`, `torusStep_opposite_signedAxisPoint_self`,
`evalStep_signedAxis_opposite`, `epsilon_eq_neg_one_or_zero_or_one`, `Z_ne_invX_Z`,
`zEpsPow_one`/`zEpsPow_neg_one`/`zEpsPow_zero`, `projT_evalStep_signedAxis`,
`projT_mul_evalStep`, `torusAdj_signedAxisPoint_torusDiagonal` are reused directly
(transitively imported via `N3QHolonomy`).  Only the `5 ≤ n`-carrying or `private`
helpers (`Z_ne_one`, `invX_Z_ne_one`) are re-mirrored locally as `_n3` variants.
-/

import Extraspecial.N3QHolonomy

namespace Extraspecial

/-! ### T3 — `maps_commWord_by_rootDirMap_n3` -/

/-- **T3: commutator-square reconstruction at `n = 3`.**  For a rooted
`BlackAut k 3` φ, φ sends `evalWord (commWord d e)` to `evalWord (commWord (dM d)
(dM e))`, where `dM = rootDirMap_n3 (toTorusAut_n3 φ) ...`.

Cert-free mirror of `maps_commWord_by_rootDirMap` with the `_n3` swaps (note:
`black_neighbor_eq_of_proj_n3` takes the `Step` argument explicitly, and
`torusMap_diagonal_n3` takes `d e` implicit). -/
theorem maps_commWord_by_rootDirMap_n3
    {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (hroot : IsRooted φ)
    (d e : SignedAxis k) :
    φ.toFun (evalWord k 3 (commWord d e)) =
      evalWord k 3
        (commWord
          (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
            (BlackAut.toTorusAut_rooted_n3 hroot) d)
          (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
            (BlackAut.toTorusAut_rooted_n3 hroot) e)) := by
  -- Abbreviate.
  let F : TorusAut k 3 := BlackAut.toTorusAut_n3 φ
  let hF : F.Rooted := BlackAut.toTorusAut_rooted_n3 hroot
  let dM : SignedAxis k → SignedAxis k := fun x => rootDirMap_n3 F hF x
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
      -- `dM (opposite d) = opposite (dM d)` by `rootDirMap_n3_preserves_opposite`.
      rw [rootDirMap_n3_preserves_opposite F hF d]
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
      let sd : X k 3 := evalStep s_d
      let se : X k 3 := evalStep s_e
      let sd' : X k 3 := evalStep s_dM_d
      let se' : X k 3 := evalStep s_dM_e
      -- The opposite-edge identifications.
      have hopd_X : (evalStep s_opd : X k 3) = invX k 3 sd :=
        evalStep_signedAxis_opposite d
      have hope_X : (evalStep s_ope : X k 3) = invX k 3 se :=
        evalStep_signedAxis_opposite e
      have hopdM_d_X : (evalStep s_opdM_d : X k 3) = invX k 3 sd' :=
        evalStep_signedAxis_opposite (dM d)
      have hopdM_e_X : (evalStep s_opdM_e : X k 3) = invX k 3 se' :=
        evalStep_signedAxis_opposite (dM e)
      -- The four edge endpoints, both source-side and image-side.
      -- p_0 = 1, p_1 = sd, p_2 = sd*se, p_3 = sd*se*invX sd, p_4 = sd*se*invX sd*invX se.
      -- q_0 = 1, q_1 = sd', q_2 = sd'*se', q_3 = sd'*se'*invX sd', q_4 = sd'*se'*invX sd'*invX se'.
      -- Each step traces a black edge `p_i → p_{i+1} = p_i * evalStep s_{...}`.

      -- Edge 1: 1 → sd.
      let p1 : X k 3 := sd
      let q1 : X k 3 := sd'
      have hadj1 : blackAdjP k 3 (1 : X k 3) p1 := ⟨s_d, by show p1 = 1 * evalStep s_d; rw [one_mul_X]⟩
      have hadjQ1 : blackAdjP k 3 (φ.toFun (1 : X k 3)) (φ.toFun p1) :=
        (φ.map_black 1 p1).mp hadj1
      -- Edge 1: projection identity.
      have hproj1 : projT (φ.toFun p1 : X k 3)
          = torusStep s_dM_d (projT (φ.toFun (1 : X k 3))) := by
        -- projT (φ p1) = torusMap φ (projT p1) = F (projT sd) = F (signedAxisPoint d)
        --             = signedAxisPoint (dM d) = torusStep s_dM_d torusZero
        --             = torusStep s_dM_d (projT 1) = torusStep s_dM_d (projT (φ 1)).
        rw [← torusMap_proj_n3 φ]
        -- Goal: F (projT p1) = torusStep s_dM_d (projT (φ 1)).
        show F.toFun (projT (sd : X k 3)) = torusStep s_dM_d (projT (φ.toFun (1 : X k 3)))
        rw [hroot]
        -- Goal: F (projT sd) = torusStep s_dM_d (projT 1).
        have hp1 : projT (sd : X k 3) = signedAxisPoint d := by
          show projT (evalStep s_d : X k 3) = signedAxisPoint d
          exact projT_evalStep_signedAxis d
        rw [hp1]
        -- Goal: F (signedAxisPoint d) = torusStep s_dM_d (projT 1).
        rw [rootDirMap_n3_spec F hF d]
        -- Goal: signedAxisPoint (dM d) = torusStep s_dM_d (projT 1).
        show signedAxisPoint (dM d) = torusStep s_dM_d (projT (1 : X k 3))
        -- projT 1 = torusZero by definitional equality.
        rfl
      -- Edge 1: φ p1 = φ 1 * evalStep s_dM_d = 1 * sd' = sd'.
      have hφ1 : φ.toFun p1 = q1 := by
        have := black_neighbor_eq_of_proj_n3 s_dM_d hadjQ1 hproj1
        -- this : φ p1 = φ 1 * evalStep s_dM_d.
        rw [this, hroot, one_mul_X]

      -- Edge 2: sd → sd*se.
      let p2 : X k 3 := sd * se
      let q2 : X k 3 := sd' * se'
      have hadj2 : blackAdjP k 3 p1 p2 := ⟨s_e, rfl⟩
      have hadjQ2 : blackAdjP k 3 (φ.toFun p1) (φ.toFun p2) :=
        (φ.map_black p1 p2).mp hadj2
      have hproj2 : projT (φ.toFun p2 : X k 3)
          = torusStep s_dM_e (projT (φ.toFun p1)) := by
        rw [hφ1]
        rw [← torusMap_proj_n3 φ]
        show F.toFun (projT (p2 : X k 3)) = torusStep s_dM_e (projT (q1 : X k 3))
        -- projT p2 = torusStep s_e (projT sd) = torusStep s_e (signedAxisPoint d) = torusDiagonal d e.
        have hp2 : projT (p2 : X k 3) = torusDiagonal d e := by
          show projT (sd * se : X k 3) = torusDiagonal d e
          show projT (sd * evalStep s_e : X k 3) = torusDiagonal d e
          rw [projT_mul_evalStep]
          show torusStep s_e (projT (sd : X k 3)) = torusDiagonal d e
          rw [show projT (sd : X k 3) = signedAxisPoint d from
                projT_evalStep_signedAxis d]
          rfl
        rw [hp2]
        -- Goal: F (torusDiagonal d e) = torusStep s_dM_e (projT q1).
        rw [torusMap_diagonal_n3 F hF hde hne_opp]
        -- Goal: torusDiagonal (dM d) (dM e) = torusStep s_dM_e (projT q1).
        -- projT q1 = projT sd' = signedAxisPoint (dM d).
        have hq1 : projT (q1 : X k 3) = signedAxisPoint (dM d) := by
          show projT (evalStep s_dM_d : X k 3) = signedAxisPoint (dM d)
          exact projT_evalStep_signedAxis (dM d)
        rw [hq1]
        -- Goal: torusDiagonal (dM d) (dM e) = torusStep s_dM_e (signedAxisPoint (dM d)).
        rfl
      -- Edge 2: φ p2 = φ p1 * evalStep s_dM_e = sd' * se' = q2.
      have hφ2 : φ.toFun p2 = q2 := by
        have := black_neighbor_eq_of_proj_n3 s_dM_e hadjQ2 hproj2
        rw [this, hφ1]

      -- Edge 3: sd*se → sd*se*invX sd.  The forward direction uses `evalStep s_opd = invX sd`.
      let p3 : X k 3 := sd * se * invX k 3 sd
      let q3 : X k 3 := sd' * se' * invX k 3 sd'
      -- The black edge p2 → p3 uses `s_opd`.
      have hadj3 : blackAdjP k 3 p2 p3 := by
        refine ⟨s_opd, ?_⟩
        show p3 = p2 * evalStep s_opd
        show sd * se * invX k 3 sd = sd * se * evalStep s_opd
        rw [hopd_X]
      have hadjQ3 : blackAdjP k 3 (φ.toFun p2) (φ.toFun p3) :=
        (φ.map_black p2 p3).mp hadj3
      have hproj3 : projT (φ.toFun p3 : X k 3)
          = torusStep s_opdM_d (projT (φ.toFun p2)) := by
        rw [hφ2]
        rw [← torusMap_proj_n3 φ]
        show F.toFun (projT (p3 : X k 3)) = torusStep s_opdM_d (projT (q2 : X k 3))
        -- projT p3 = torusStep s_opd (projT p2) = torusStep s_opd (torusDiagonal d e)
        --        = signedAxisPoint e (by torusStep_opposite_torusDiagonal).
        have hp2_proj : projT (p2 : X k 3) = torusDiagonal d e := by
          show projT (sd * se : X k 3) = torusDiagonal d e
          show projT (sd * evalStep s_e : X k 3) = torusDiagonal d e
          rw [projT_mul_evalStep]
          show torusStep s_e (projT (sd : X k 3)) = torusDiagonal d e
          rw [show projT (sd : X k 3) = signedAxisPoint d from
                projT_evalStep_signedAxis d]
          rfl
        have hp3_proj : projT (p3 : X k 3) = signedAxisPoint e := by
          show projT (sd * se * invX k 3 sd : X k 3) = signedAxisPoint e
          show projT (p2 * invX k 3 sd : X k 3) = signedAxisPoint e
          have h_eq : (invX k 3 sd : X k 3) = evalStep s_opd := hopd_X.symm
          rw [h_eq]
          rw [projT_mul_evalStep]
          rw [hp2_proj]
          exact torusStep_opposite_torusDiagonal d e
        rw [hp3_proj]
        -- Goal: F (signedAxisPoint e) = torusStep s_opdM_d (projT q2).
        rw [rootDirMap_n3_spec F hF e]
        -- Goal: signedAxisPoint (dM e) = torusStep s_opdM_d (projT q2).
        -- projT q2 = torusDiagonal (dM d) (dM e).
        have hq2_proj : projT (q2 : X k 3) = torusDiagonal (dM d) (dM e) := by
          show projT (sd' * se' : X k 3) = torusDiagonal (dM d) (dM e)
          show projT (sd' * evalStep s_dM_e : X k 3) = torusDiagonal (dM d) (dM e)
          rw [projT_mul_evalStep]
          show torusStep s_dM_e (projT (sd' : X k 3)) = torusDiagonal (dM d) (dM e)
          rw [show projT (sd' : X k 3) = signedAxisPoint (dM d) from
                projT_evalStep_signedAxis (dM d)]
          rfl
        rw [hq2_proj]
        -- Goal: signedAxisPoint (dM e) = torusStep s_opdM_d (torusDiagonal (dM d) (dM e)).
        exact (torusStep_opposite_torusDiagonal (dM d) (dM e)).symm
      -- Edge 3: φ p3 = φ p2 * evalStep s_opdM_d = q2 * invX sd' = q3.
      have hφ3 : φ.toFun p3 = q3 := by
        have := black_neighbor_eq_of_proj_n3 s_opdM_d hadjQ3 hproj3
        rw [this, hφ2, hopdM_d_X]

      -- Edge 4: p3 → p4 := p3 * invX se = p3 * evalStep s_ope.
      let p4 : X k 3 := sd * se * invX k 3 sd * invX k 3 se
      let q4 : X k 3 := sd' * se' * invX k 3 sd' * invX k 3 se'
      have hadj4 : blackAdjP k 3 p3 p4 := by
        refine ⟨s_ope, ?_⟩
        show p4 = p3 * evalStep s_ope
        show sd * se * invX k 3 sd * invX k 3 se = sd * se * invX k 3 sd * evalStep s_ope
        rw [hope_X]
      have hadjQ4 : blackAdjP k 3 (φ.toFun p3) (φ.toFun p4) :=
        (φ.map_black p3 p4).mp hadj4
      have hproj4 : projT (φ.toFun p4 : X k 3)
          = torusStep s_opdM_e (projT (φ.toFun p3)) := by
        rw [hφ3]
        rw [← torusMap_proj_n3 φ]
        show F.toFun (projT (p4 : X k 3)) = torusStep s_opdM_e (projT (q3 : X k 3))
        -- projT p4 = torusStep s_ope (projT p3) = torusStep s_ope (signedAxisPoint e) = torusZero.
        have hp3_proj : projT (p3 : X k 3) = signedAxisPoint e := by
          show projT (sd * se * invX k 3 sd : X k 3) = signedAxisPoint e
          show projT (p2 * invX k 3 sd : X k 3) = signedAxisPoint e
          have h_eq : (invX k 3 sd : X k 3) = evalStep s_opd := hopd_X.symm
          rw [h_eq]
          rw [projT_mul_evalStep]
          rw [show projT (p2 : X k 3) = torusDiagonal d e from by
                show projT (sd * evalStep s_e : X k 3) = torusDiagonal d e
                rw [projT_mul_evalStep]
                rw [show projT (sd : X k 3) = signedAxisPoint d from
                      projT_evalStep_signedAxis d]
                rfl]
          exact torusStep_opposite_torusDiagonal d e
        have hp4_proj : projT (p4 : X k 3) = torusZero k 3 := by
          show projT (sd * se * invX k 3 sd * invX k 3 se : X k 3) = torusZero k 3
          show projT (p3 * invX k 3 se : X k 3) = torusZero k 3
          have h_eq : (invX k 3 se : X k 3) = evalStep s_ope := hope_X.symm
          rw [h_eq]
          rw [projT_mul_evalStep]
          rw [hp3_proj]
          exact torusStep_opposite_signedAxisPoint_self e
        rw [hp4_proj]
        -- Goal: F torusZero = torusStep s_opdM_e (projT q3).
        rw [show F.toFun (torusZero k 3) = torusZero k 3 from hF]
        -- Goal: torusZero = torusStep s_opdM_e (projT q3).
        -- projT q3 = signedAxisPoint (dM e).
        have hq3_proj : projT (q3 : X k 3) = signedAxisPoint (dM e) := by
          show projT (sd' * se' * invX k 3 sd' : X k 3) = signedAxisPoint (dM e)
          have h_eq : (invX k 3 sd' : X k 3) = evalStep s_opdM_d := hopdM_d_X.symm
          rw [h_eq]
          rw [projT_mul_evalStep]
          rw [show projT (sd' * se' : X k 3) = torusDiagonal (dM d) (dM e) from by
                show projT (sd' * evalStep s_dM_e : X k 3) = torusDiagonal (dM d) (dM e)
                rw [projT_mul_evalStep]
                rw [show projT (sd' : X k 3) = signedAxisPoint (dM d) from
                      projT_evalStep_signedAxis (dM d)]
                rfl]
          exact torusStep_opposite_torusDiagonal (dM d) (dM e)
        rw [hq3_proj]
        -- Goal: torusZero = torusStep s_opdM_e (signedAxisPoint (dM e)).
        exact (torusStep_opposite_signedAxisPoint_self (dM e)).symm
      -- Edge 4: φ p4 = φ p3 * evalStep s_opdM_e = q3 * invX se' = q4.
      have hφ4 : φ.toFun p4 = q4 := by
        have := black_neighbor_eq_of_proj_n3 s_opdM_e hadjQ4 hproj4
        rw [this, hφ3, hopdM_e_X]

      -- Conclude: rewrite evalWord (commWord d e) to p4 and evalWord (commWord (dM d) (dM e)) to q4.
      have hLHS_eq : evalWord k 3 (commWord d e) = p4 := by
        show evalWord k 3
              [s_d, s_e, s_opd, s_ope]
            = sd * se * invX k 3 sd * invX k 3 se
        rw [evalWord_cons, evalWord_cons, evalWord_cons, evalWord_cons, evalWord_nil]
        rw [mul_one_X]
        rw [hopd_X, hope_X]
        -- Goal: sd * (se * (invX sd * invX se)) = sd * se * invX sd * invX se.
        rw [← mul_assoc_X k 3 sd se (invX k 3 sd * invX k 3 se)]
        rw [← mul_assoc_X k 3 (sd * se) (invX k 3 sd) (invX k 3 se)]
      have hRHS_eq : evalWord k 3 (commWord (dM d) (dM e)) = q4 := by
        show evalWord k 3
              [s_dM_d, s_dM_e, s_opdM_d, s_opdM_e]
            = sd' * se' * invX k 3 sd' * invX k 3 se'
        rw [evalWord_cons, evalWord_cons, evalWord_cons, evalWord_cons, evalWord_nil]
        rw [mul_one_X]
        rw [hopdM_d_X, hopdM_e_X]
        rw [← mul_assoc_X k 3 sd' se' (invX k 3 sd' * invX k 3 se')]
        rw [← mul_assoc_X k 3 (sd' * se') (invX k 3 sd') (invX k 3 se')]
      rw [hLHS_eq, hRHS_eq]
      exact hφ4

/-! ### T4 — ε-holonomy preservation at `n = 3` -/

/-- **T4: `epsilonHolonomy_preserved_n3`.**  Under a rooted `BlackAut k 3`,
`φ (zEpsPow (ε d e))` equals `zEpsPow (ε (rootDirMap_n3 ... d)
(rootDirMap_n3 ... e))`.

Cert-free mirror of `epsilonHolonomy_preserved`.  Rewrite both sides via
`evalWord_commWord` and apply `maps_commWord_by_rootDirMap_n3`. -/
theorem epsilonHolonomy_preserved_n3
    {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (hroot : IsRooted φ) (d e : SignedAxis k) :
    φ.toFun (zEpsPow k 3 (epsilon d e)) =
      zEpsPow k 3
        (epsilon (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
          (BlackAut.toTorusAut_rooted_n3 hroot) d)
          (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
            (BlackAut.toTorusAut_rooted_n3 hroot) e)) := by
  -- Rewrite both `zEpsPow` factors as `evalWord (commWord _ _)` via T2.
  rw [← evalWord_commWord d e]
  rw [← evalWord_commWord]
  -- Apply T3.
  exact maps_commWord_by_rootDirMap_n3 φ hroot d e

/-! ### `Z ≠ 1` / `invX Z ≠ 1` (private `_n3` mirrors of the `5 ≤ n` privates) -/

/-- `Z k 3 ≠ (1 : X k 3)`.  The `.z` coordinates are `1 % 3 = 1` and `0`
respectively.  `_n3` mirror of the `private` `Z_ne_one` (specialized to `n = 3`,
`2 ≤ 3`). -/
private theorem Z_ne_one_n3 {k : Nat} [NeZero k] :
    Z k 3 ≠ (1 : X k 3) := by
  intro h
  -- `.z` values must agree.
  have hz : ((Z k 3).z).val = ((1 : X k 3).z).val := by rw [h]
  -- LHS = 1 % 3; RHS = 0.
  have hLHS : ((Z k 3).z).val = 1 % 3 := rfl
  have hRHS : ((1 : X k 3).z).val = 0 := rfl
  rw [hLHS, hRHS] at hz
  have h1mod : (1 : Nat) % 3 = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hz
  exact absurd hz (by decide)

/-- `invX k 3 (Z k 3) ≠ (1 : X k 3)`.  If `invX Z = 1`, then `invX Z * Z = Z`
but also `= 1` by `invX_mul`, giving `Z = 1`, contradicting `Z_ne_one_n3`.
`_n3` mirror of the `private` `invX_Z_ne_one`. -/
private theorem invX_Z_ne_one_n3 {k : Nat} [NeZero k] :
    invX k 3 (Z k 3) ≠ (1 : X k 3) := by
  intro h
  have hLHS : invX k 3 (Z k 3) * Z k 3 = (1 : X k 3) := invX_mul k 3 (Z k 3)
  rw [h, one_mul_X] at hLHS
  -- hLHS : Z k 3 = 1.
  exact Z_ne_one_n3 hLHS

/-! ### T5 — `epsilon_preservation_cases_n3` -/

/-- **T5: `epsilon_preservation_cases_n3`.**  Under a rooted `BlackAut k 3`,
either:
  * `φ Z = Z` and `epsilon (dM d) (dM e) = epsilon d e` for every `d, e`; or
  * `φ Z = invX Z` and `epsilon (dM d) (dM e) = -epsilon d e` for every `d, e`,
where `dM = rootDirMap_n3 (toTorusAut_n3 φ) ...`.

Cert-free mirror of `epsilon_preservation_cases`.  Split on
`rooted_maps_Z_cases_n3` (φ Z ∈ {Z, invX Z}); in each branch apply
`epsilonHolonomy_preserved_n3`, then case-split on the source and target
`ε ∈ {-1, 0, 1}` via `epsilon_eq_neg_one_or_zero_or_one`, ruling out the bad
combinations with `Z_ne_invX_Z` / `Z_ne_one_n3` / `invX_Z_ne_one_n3`. -/
theorem epsilon_preservation_cases_n3
    {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (hroot : IsRooted φ) :
    (φ.toFun (Z k 3) = Z k 3 ∧
      ∀ d e,
        epsilon (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
          (BlackAut.toTorusAut_rooted_n3 hroot) d)
        (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
          (BlackAut.toTorusAut_rooted_n3 hroot) e)
        = epsilon d e) ∨
    (φ.toFun (Z k 3) = invX k 3 (Z k 3) ∧
      ∀ d e,
        epsilon (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
          (BlackAut.toTorusAut_rooted_n3 hroot) d)
        (rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
          (BlackAut.toTorusAut_rooted_n3 hroot) e)
        = - epsilon d e) := by
  -- Abbreviate dM.
  let dM : SignedAxis k → SignedAxis k :=
    fun d => rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
      (BlackAut.toTorusAut_rooted_n3 hroot) d
  -- The base identity from epsilonHolonomy_preserved_n3.
  have hEH : ∀ d e : SignedAxis k,
      φ.toFun (zEpsPow k 3 (epsilon d e)) = zEpsPow k 3 (epsilon (dM d) (dM e)) :=
    fun d e => epsilonHolonomy_preserved_n3 φ hroot d e
  -- Case-split on φ Z.
  rcases rooted_maps_Z_cases_n3 hroot with hZcase | hZcase
  · -- φ Z = Z.  Also have φ (invX Z) = invX Z.
    have hZinv : φ.toFun (invX k 3 (Z k 3)) = invX k 3 (Z k 3) :=
      rooted_maps_invX_Z_of_Z_n3 hroot hZcase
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
      -- hφde : invX Z = zEpsPow k 3 (ε (dM d) (dM e)).
      -- Case on target ε.
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · rw [htgt, hsrc]
      · -- target ε = 0: zEpsPow 0 = 1, contradicts invX Z = 1.
        exfalso
        rw [htgt, zEpsPow_zero] at hφde
        exact invX_Z_ne_one_n3 hφde
      · -- target ε = 1: zEpsPow 1 = Z, contradicts invX Z = Z.
        exfalso
        rw [htgt, zEpsPow_one] at hφde
        exact (Z_ne_invX_Z (by omega : 3 ≤ 3)) hφde.symm
    · -- ε d e = 0.
      rw [hsrc] at hφde
      -- LHS = φ 1 = 1 (by hroot).
      rw [zEpsPow_zero] at hφde
      rw [hroot] at hφde
      -- hφde : 1 = zEpsPow k 3 (ε (dM d) (dM e)).
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · -- target ε = -1: zEpsPow (-1) = invX Z, contradicts 1 = invX Z.
        exfalso
        rw [htgt, zEpsPow_neg_one] at hφde
        exact invX_Z_ne_one_n3 hφde.symm
      · rw [htgt, hsrc]
      · -- target ε = 1: zEpsPow 1 = Z, contradicts 1 = Z.
        exfalso
        rw [htgt, zEpsPow_one] at hφde
        exact Z_ne_one_n3 hφde.symm
    · -- ε d e = 1.
      rw [hsrc] at hφde
      -- LHS = φ Z = Z.
      rw [zEpsPow_one] at hφde
      rw [hZcase] at hφde
      -- hφde : Z = zEpsPow k 3 (ε (dM d) (dM e)).
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · -- target ε = -1: zEpsPow (-1) = invX Z, contradicts Z = invX Z.
        exfalso
        rw [htgt, zEpsPow_neg_one] at hφde
        exact (Z_ne_invX_Z (by omega : 3 ≤ 3)) hφde
      · -- target ε = 0: zEpsPow 0 = 1, contradicts Z = 1.
        exfalso
        rw [htgt, zEpsPow_zero] at hφde
        exact Z_ne_one_n3 hφde
      · rw [htgt, hsrc]
  · -- φ Z = invX Z.  Also have φ (invX Z) = Z.
    have hZinv : φ.toFun (invX k 3 (Z k 3)) = Z k 3 :=
      rooted_maps_invX_Z_of_invX_Z_n3 hroot hZcase
    refine Or.inr ⟨hZcase, ?_⟩
    intro d e
    have hφde := hEH d e
    rcases epsilon_eq_neg_one_or_zero_or_one d e with hsrc | hsrc | hsrc
    · -- ε d e = -1.
      rw [hsrc] at hφde
      -- LHS = φ (invX Z) = Z.
      rw [zEpsPow_neg_one] at hφde
      rw [hZinv] at hφde
      -- hφde : Z = zEpsPow k 3 (ε (dM d) (dM e)).
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · -- target ε = -1: zEpsPow (-1) = invX Z, contradicts Z = invX Z.
        exfalso
        rw [htgt, zEpsPow_neg_one] at hφde
        exact (Z_ne_invX_Z (by omega : 3 ≤ 3)) hφde
      · -- target ε = 0: contradicts Z = 1.
        exfalso
        rw [htgt, zEpsPow_zero] at hφde
        exact Z_ne_one_n3 hφde
      · -- target ε = 1: matches.  -ε d e = -(-1) = 1.
        rw [htgt, hsrc]; decide
    · -- ε d e = 0.
      rw [hsrc] at hφde
      rw [zEpsPow_zero] at hφde
      rw [hroot] at hφde
      -- hφde : 1 = zEpsPow k 3 (ε (dM d) (dM e)).
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · exfalso
        rw [htgt, zEpsPow_neg_one] at hφde
        exact invX_Z_ne_one_n3 hφde.symm
      · rw [htgt, hsrc]; decide
      · exfalso
        rw [htgt, zEpsPow_one] at hφde
        exact Z_ne_one_n3 hφde.symm
    · -- ε d e = 1.
      rw [hsrc] at hφde
      -- LHS = φ Z = invX Z.
      rw [zEpsPow_one] at hφde
      rw [hZcase] at hφde
      -- hφde : invX Z = zEpsPow k 3 (ε (dM d) (dM e)).
      rcases epsilon_eq_neg_one_or_zero_or_one (dM d) (dM e) with htgt | htgt | htgt
      · -- target ε = -1: matches.  -ε d e = -1.
        rw [htgt, hsrc]
      · exfalso
        rw [htgt, zEpsPow_zero] at hφde
        exact invX_Z_ne_one_n3 hφde
      · -- target ε = 1: zEpsPow 1 = Z, contradicts invX Z = Z.
        exfalso
        rw [htgt, zEpsPow_one] at hφde
        exact (Z_ne_invX_Z (by omega : 3 ≤ 3)) hφde.symm

end Extraspecial
