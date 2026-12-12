/-
# Extraspecial.N3AxisCycle — n = 3 axis-cycle preservation (packet N3-5c)

Self-contained.  No Mathlib (core Lean 4 only).  No `native_decide`, no
`maxHeartbeats` override.  The only nonconstructive ingredient is the
`Classical.choice` already entering through `rootDirMap_n3` (from `N3RootDir`);
everything here stays cert-free.

This packet ports the `n ≥ 5` axis-cycle-preservation cluster of `TorusRigidity`
(`oppositeAt_torusStep_iff` :2138, `axis_iter_preservation` :2404,
`axis_cycle_preservation` :2526) down to `n = 3`, *cert-free*: there is no
`5 ≤ n` hypothesis.  The whole `n ≥ 5` argument is an `n`-general translation /
`oppositeAt`-transport machinery applied to two `hn`-gated geometry inputs; the
mirror swaps exactly those:

  * `oppositeAtOrigin_iff hn`        →  `oppositeAtOrigin_iff_n3`  (`N3Opposite`);
  * `rootDirMap … hn`               →  `rootDirMap_n3`            (`N3RootDir`);
  * `rootDirMap_spec … hn`          →  `rootDirMap_n3_spec`       (`N3RootDir`);
  * `oppositeAt_torusStep_iff hn`   →  `oppositeAt_torusStep_iff_n3` (this file).

Everything else — `torusTranslate`/`torusUntranslate` and their algebra,
`oppositeAt`, `oppositeAt_origin_iff_oppositeAtOrigin`, `TorusAut.map_oppositeAt`,
`torusStepIter`, `torusStep_opposite_torusStepIter_succ`,
`torusAdj_iff_exists_signedAxis`, `opposite_opposite` — is `n`-general and is
reused verbatim.

The `n ≥ 5` originals are untouched; this file only adds the `_n3` variants.
-/

import Extraspecial.N3RootDir

namespace Extraspecial

/-! ### Local opposite predicate around any base point (`n = 3`) -/

/-- **`n = 3` mirror of `oppositeAt_torusStep_iff` (:2138).**  Around any base
point `x`, the two single steps `torusStep (signedAxisStep d) x` and
`torusStep (signedAxisStep e) x` are `oppositeAt x` iff `e = opposite d`.

The proof reuses the `n`-general `torusTranslate`/`oppositeAt` machinery
verbatim; the only swap vs the `n ≥ 5` template is the final
`oppositeAtOrigin_iff hn` → `oppositeAtOrigin_iff_n3`. -/
theorem oppositeAt_torusStep_iff_n3 {k : Nat} [NeZero k]
    (x : Torus k 3) (d e : SignedAxis k) :
    oppositeAt x (torusStep (signedAxisStep d) x) (torusStep (signedAxisStep e) x)
      ↔ e = opposite d := by
  -- First, express `torusStep s x` as `torusTranslate x (signedAxisPoint s)`.
  have hd : torusStep (signedAxisStep d) x = torusTranslate x (signedAxisPoint d) := by
    show torusStep (signedAxisStep d) x = torusTranslate x (torusStep (signedAxisStep d) (torusZero k 3))
    rw [← torusStep_torusTranslate, torusTranslate_zero]
  have he : torusStep (signedAxisStep e) x = torusTranslate x (signedAxisPoint e) := by
    show torusStep (signedAxisStep e) x = torusTranslate x (torusStep (signedAxisStep e) (torusZero k 3))
    rw [← torusStep_torusTranslate, torusTranslate_zero]
  -- Rewrite the goal in translated form.
  rw [hd, he]
  -- The translated predicate is equivalent to the origin predicate.
  have hbridge :
      oppositeAt x (torusTranslate x (signedAxisPoint d))
                   (torusTranslate x (signedAxisPoint e))
        ↔ oppositeAt (torusZero k 3) (signedAxisPoint d) (signedAxisPoint e) := by
    constructor
    · intro h
      have hxx : torusTranslate x (torusZero k 3) = x := torusTranslate_zero x
      have h' : oppositeAt (torusTranslate x (torusZero k 3))
                  (torusTranslate x (signedAxisPoint d))
                  (torusTranslate x (signedAxisPoint e)) := by rw [hxx]; exact h
      exact oppositeAt_torusUntranslate h'
    · intro h
      have h' := oppositeAt_torusTranslate (x := x) h
      rw [torusTranslate_zero] at h'
      exact h'
  rw [hbridge]
  -- Bridge to `oppositeAtOrigin`, then apply the cert-free `n = 3` classifier.
  rw [oppositeAt_origin_iff_oppositeAtOrigin]
  exact oppositeAtOrigin_iff_n3 d e

/-! ### Axis-iterate preservation (`n = 3`) -/

/-- **`n = 3` mirror of `axis_iter_preservation` (:2404).**  A rooted
`TorusAut F` carries the `r`th iterate of the `d`-axis orbit (from `torusZero`)
to the `r`th iterate of the `rootDirMap_n3 d`-axis orbit.

Same two-step induction as the template; the swaps are
`rootDirMap … hn` → `rootDirMap_n3`, `rootDirMap_spec … hn` → `rootDirMap_n3_spec`,
and `oppositeAt_torusStep_iff hn` → `oppositeAt_torusStep_iff_n3`.  The
`TorusAut.map_oppositeAt` and `torusStepIter` facts are reused. -/
theorem axis_iter_preservation_n3 {k : Nat} [NeZero k]
    (F : TorusAut k 3) (hF : F.Rooted)
    (d : SignedAxis k) (r : Nat) :
    F.toFun (torusStepIter (signedAxisStep d) r (torusZero k 3))
      = torusStepIter (signedAxisStep (rootDirMap_n3 F hF d)) r (torusZero k 3) := by
  -- Abbreviate the image direction.
  let d' : SignedAxis k := rootDirMap_n3 F hF d
  -- Define the per-step proposition.
  let P : Nat → Prop := fun r =>
    F.toFun (torusStepIter (signedAxisStep d) r (torusZero k 3))
      = torusStepIter (signedAxisStep d') r (torusZero k 3)
  -- Base: `P 0`.
  have base0 : P 0 := by
    show F.toFun (torusZero k 3) = torusZero k 3
    exact hF
  -- Base: `P 1`.
  have base1 : P 1 := by
    show F.toFun (torusStep (signedAxisStep d) (torusStepIter (signedAxisStep d) 0 (torusZero k 3)))
      = torusStep (signedAxisStep d') (torusStepIter (signedAxisStep d') 0 (torusZero k 3))
    show F.toFun (torusStep (signedAxisStep d) (torusZero k 3))
      = torusStep (signedAxisStep d') (torusZero k 3)
    have hpd : (signedAxisPoint d : Torus k 3) = torusStep (signedAxisStep d) (torusZero k 3) := rfl
    have hpd' : (signedAxisPoint d' : Torus k 3) = torusStep (signedAxisStep d') (torusZero k 3) := rfl
    rw [← hpd, ← hpd']
    -- Apply rootDirMap_n3_spec.
    exact rootDirMap_n3_spec F hF d
  -- Step: from `P r` and `P (r+1)`, derive `P (r+2)`.
  have step : ∀ r, P r → P (r+1) → P (r+2) := by
    intro r ihPrev ihCurr
    have hxCur :
        torusStepIter (signedAxisStep d) (r+1) (torusZero k 3)
          = torusStep (signedAxisStep d) (torusStepIter (signedAxisStep d) r (torusZero k 3)) := rfl
    have hxCur' :
        torusStepIter (signedAxisStep d') (r+1) (torusZero k 3)
          = torusStep (signedAxisStep d') (torusStepIter (signedAxisStep d') r (torusZero k 3)) := rfl
    have ihC : F.toFun (torusStepIter (signedAxisStep d) (r+1) (torusZero k 3))
              = torusStepIter (signedAxisStep d') (r+1) (torusZero k 3) := ihCurr
    have ihP : F.toFun (torusStepIter (signedAxisStep d) r (torusZero k 3))
              = torusStepIter (signedAxisStep d') r (torusZero k 3) := ihPrev
    have hprev_eq :
        torusStepIter (signedAxisStep d) r (torusZero k 3)
          = torusStep (signedAxisStep (opposite d))
              (torusStepIter (signedAxisStep d) (r+1) (torusZero k 3)) :=
      (torusStep_opposite_torusStepIter_succ d r).symm
    have hprev'_eq :
        torusStepIter (signedAxisStep d') r (torusZero k 3)
          = torusStep (signedAxisStep (opposite d'))
              (torusStepIter (signedAxisStep d') (r+1) (torusZero k 3)) :=
      (torusStep_opposite_torusStepIter_succ d' r).symm
    have hnxt_eq :
        torusStepIter (signedAxisStep d) (r+2) (torusZero k 3)
          = torusStep (signedAxisStep d)
              (torusStepIter (signedAxisStep d) (r+1) (torusZero k 3)) := rfl
    have hnxt'_eq :
        torusStepIter (signedAxisStep d') (r+2) (torusZero k 3)
          = torusStep (signedAxisStep d')
              (torusStepIter (signedAxisStep d') (r+1) (torusZero k 3)) := rfl
    -- Local opposite predicate at xCur (= torusStepIter d (r+1) torusZero).
    have hopp_x :
        oppositeAt (torusStepIter (signedAxisStep d) (r+1) (torusZero k 3))
            (torusStep (signedAxisStep (opposite d))
              (torusStepIter (signedAxisStep d) (r+1) (torusZero k 3)))
            (torusStep (signedAxisStep d)
              (torusStepIter (signedAxisStep d) (r+1) (torusZero k 3))) := by
      rw [oppositeAt_torusStep_iff_n3
            (torusStepIter (signedAxisStep d) (r+1) (torusZero k 3)) (opposite d) d]
      rw [opposite_opposite]
    -- Translate `hopp_x` into `oppositeAt xCur prev nxt`.
    have hopp :
        oppositeAt (torusStepIter (signedAxisStep d) (r+1) (torusZero k 3))
            (torusStepIter (signedAxisStep d) r (torusZero k 3))
            (torusStepIter (signedAxisStep d) (r+2) (torusZero k 3)) := by
      rw [hprev_eq, hnxt_eq]; exact hopp_x
    -- Push along F.
    have hFopp :
        oppositeAt
          (F.toFun (torusStepIter (signedAxisStep d) (r+1) (torusZero k 3)))
          (F.toFun (torusStepIter (signedAxisStep d) r (torusZero k 3)))
          (F.toFun (torusStepIter (signedAxisStep d) (r+2) (torusZero k 3))) :=
      F.map_oppositeAt hopp
    rw [ihC, ihP] at hFopp
    -- Adjacency to F nxt — extract a signed axis e.
    have hadj : torusAdj (torusStepIter (signedAxisStep d') (r+1) (torusZero k 3))
                 (F.toFun (torusStepIter (signedAxisStep d) (r+2) (torusZero k 3))) := hFopp.2.1
    rcases (torusAdj_iff_exists_signedAxis
              (torusStepIter (signedAxisStep d') (r+1) (torusZero k 3))
              (F.toFun (torusStepIter (signedAxisStep d) (r+2) (torusZero k 3)))).mp hadj
      with ⟨e, heq⟩
    -- Rewrite `F nxt = torusStep e xCur'` in hFopp; substitute `prev' = step (opp d') xCur'`.
    rw [heq, hprev'_eq] at hFopp
    -- Apply oppositeAt_torusStep_iff_n3 at xCur' to extract e = opposite (opposite d') = d'.
    have he_eq : e = opposite (opposite d') :=
      (oppositeAt_torusStep_iff_n3
        (torusStepIter (signedAxisStep d') (r+1) (torusZero k 3))
        (opposite d') e).mp hFopp
    rw [opposite_opposite] at he_eq
    show F.toFun (torusStepIter (signedAxisStep d) (r+2) (torusZero k 3))
      = torusStepIter (signedAxisStep d') (r+2) (torusZero k 3)
    rw [heq, he_eq, hnxt'_eq]
  -- Bundle: prove `∀ r, P r ∧ P (r+1)` by single-step induction on `r`.
  suffices h : ∀ r, P r ∧ P (r+1) from (h r).1
  intro r
  induction r with
  | zero => exact ⟨base0, base1⟩
  | succ r ih => exact ⟨ih.2, step r ih.1 ih.2⟩

/-- **`n = 3` mirror of `axis_cycle_preservation` (:2526).**  Specialisation of
`axis_iter_preservation_n3` to indices `m : Fin 3`. -/
theorem axis_cycle_preservation_n3 {k : Nat} [NeZero k]
    (F : TorusAut k 3) (hF : F.Rooted)
    (d : SignedAxis k) (m : Fin 3) :
    F.toFun (torusStepIter (signedAxisStep d) m.val (torusZero k 3))
      = torusStepIter (signedAxisStep (rootDirMap_n3 F hF d)) m.val (torusZero k 3) :=
  axis_iter_preservation_n3 F hF d m.val

end Extraspecial
