import Extraspecial.TorusRigidity

/-!
# Extraspecial.TorusStepLaw — the arbitrary-base torus step law (P3 foundation)

The rooted torus rigidity in `TorusRigidity` lives at the origin
(`axis_iter_preservation`, `torusMap_diagonal` start from `torusZero`). The box
step law for `subholoBlack_of_box_step` needs `torusMap φ` to intertwine
`torusStep` at an *arbitrary* base point. This file ports the axis-ray rigidity
off the origin; the local step (`TorusAut.map_oppositeAt`,
`oppositeAt_torusStep_iff`) is already base-agnostic, so the only origin-specific
ingredient — the predecessor helper — is replaced by its arbitrary-base analog.
-/

namespace Extraspecial

/-- Arbitrary-base predecessor: one step back along `opposite d` from the
`(r+1)`-th `d`-iterate is the `r`-th `d`-iterate. (Base-`x` analog of
`torusStep_opposite_torusStepIter_succ`, via the cancellation
`torusStep_opposite_cancel`.) -/
theorem torusStep_opp_iter_succ_base {k n : Nat} [NeZero n]
    (d : SignedAxis k) (r : Nat) (x : Torus k n) :
    torusStep (signedAxisStep (opposite d)) (torusStepIter (signedAxisStep d) (r + 1) x)
      = torusStepIter (signedAxisStep d) r x :=
  torusStep_opposite_cancel d (torusStepIter (signedAxisStep d) r x)

/-- **Arbitrary-base axis-line preservation.** If `F` sends `x ↦ y` and the
first `d`-step at `x` to the first `d'`-step at `y`, then it sends the whole
`d`-ray from `x` to the `d'`-ray from `y`. Port of `axis_iter_preservation`
(:2404) with the base data supplied (`h0`, `h1`); needs no `Rooted`. -/
theorem axis_iter_preservation_base {k n : Nat} [NeZero k] [NeZero n]
    (F : TorusAut k n) (hn : 5 ≤ n) (d d' : SignedAxis k) (x y : Torus k n)
    (h0 : F.toFun x = y)
    (h1 : F.toFun (torusStep (signedAxisStep d) x) = torusStep (signedAxisStep d') y)
    (r : Nat) :
    F.toFun (torusStepIter (signedAxisStep d) r x)
      = torusStepIter (signedAxisStep d') r y := by
  let P : Nat → Prop := fun r =>
    F.toFun (torusStepIter (signedAxisStep d) r x)
      = torusStepIter (signedAxisStep d') r y
  have base0 : P 0 := h0
  have base1 : P 1 := by
    show F.toFun (torusStep (signedAxisStep d) (torusStepIter (signedAxisStep d) 0 x))
      = torusStep (signedAxisStep d') (torusStepIter (signedAxisStep d') 0 y)
    exact h1
  have step : ∀ r, P r → P (r + 1) → P (r + 2) := by
    intro r ihPrev ihCurr
    have ihC : F.toFun (torusStepIter (signedAxisStep d) (r + 1) x)
              = torusStepIter (signedAxisStep d') (r + 1) y := ihCurr
    have ihP : F.toFun (torusStepIter (signedAxisStep d) r x)
              = torusStepIter (signedAxisStep d') r y := ihPrev
    have hprev_eq :
        torusStepIter (signedAxisStep d) r x
          = torusStep (signedAxisStep (opposite d))
              (torusStepIter (signedAxisStep d) (r + 1) x) :=
      (torusStep_opp_iter_succ_base d r x).symm
    have hprev'_eq :
        torusStepIter (signedAxisStep d') r y
          = torusStep (signedAxisStep (opposite d'))
              (torusStepIter (signedAxisStep d') (r + 1) y) :=
      (torusStep_opp_iter_succ_base d' r y).symm
    have hnxt_eq :
        torusStepIter (signedAxisStep d) (r + 2) x
          = torusStep (signedAxisStep d) (torusStepIter (signedAxisStep d) (r + 1) x) := rfl
    have hnxt'_eq :
        torusStepIter (signedAxisStep d') (r + 2) y
          = torusStep (signedAxisStep d') (torusStepIter (signedAxisStep d') (r + 1) y) := rfl
    have hopp_x :
        oppositeAt (torusStepIter (signedAxisStep d) (r + 1) x)
            (torusStep (signedAxisStep (opposite d))
              (torusStepIter (signedAxisStep d) (r + 1) x))
            (torusStep (signedAxisStep d)
              (torusStepIter (signedAxisStep d) (r + 1) x)) := by
      rw [oppositeAt_torusStep_iff hn
            (torusStepIter (signedAxisStep d) (r + 1) x) (opposite d) d, opposite_opposite]
    have hopp :
        oppositeAt (torusStepIter (signedAxisStep d) (r + 1) x)
            (torusStepIter (signedAxisStep d) r x)
            (torusStepIter (signedAxisStep d) (r + 2) x) := by
      rw [hprev_eq, hnxt_eq]; exact hopp_x
    have hFopp :
        oppositeAt
          (F.toFun (torusStepIter (signedAxisStep d) (r + 1) x))
          (F.toFun (torusStepIter (signedAxisStep d) r x))
          (F.toFun (torusStepIter (signedAxisStep d) (r + 2) x)) :=
      F.map_oppositeAt hopp
    rw [ihC, ihP] at hFopp
    have hadj : torusAdj (torusStepIter (signedAxisStep d') (r + 1) y)
                 (F.toFun (torusStepIter (signedAxisStep d) (r + 2) x)) := hFopp.2.1
    rcases (torusAdj_iff_exists_signedAxis
              (torusStepIter (signedAxisStep d') (r + 1) y)
              (F.toFun (torusStepIter (signedAxisStep d) (r + 2) x))).mp hadj
      with ⟨e, heq⟩
    rw [heq, hprev'_eq] at hFopp
    have he_eq : e = opposite (opposite d') :=
      (oppositeAt_torusStep_iff hn
        (torusStepIter (signedAxisStep d') (r + 1) y) (opposite d') e).mp hFopp
    rw [opposite_opposite] at he_eq
    show F.toFun (torusStepIter (signedAxisStep d) (r + 2) x)
      = torusStepIter (signedAxisStep d') (r + 2) y
    rw [heq, he_eq, hnxt'_eq]
  suffices h : ∀ r, P r ∧ P (r + 1) from (h r).1
  intro r
  induction r with
  | zero => exact ⟨base0, base1⟩
  | succ r ih => exact ⟨ih.2, step r ih.1 ih.2⟩

end Extraspecial
