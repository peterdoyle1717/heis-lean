/-
# Extraspecial.N3Diagonal — n = 3 diagonal-uniqueness torus geometry (packet N3-5d-0)

Self-contained.  No Mathlib (core Lean 4 only).  No `native_decide`.  Kernel
`decide` on `Fin 3` is used only via the already-imported `N3Red` lemmas (and a
handful of inline concrete `Fin 3` (in)equalities).

This packet establishes the **`n = 3` diagonal-uniqueness geometry**: for two
*distinct, non-opposite* signed axes `d`, `e`, the *unique* non-origin common
torus-neighbour of `signedAxisPoint d` and `signedAxisPoint e` is the diagonal
`torusDiagonal d e`.  This is the `n = 3` analogue of
`TorusRigidity.common_neighbour_unique_of_not_opposite` (the `n ≥ 5` `Target 2`),
but it is **bespoke to `n = 3`**: the `n ≥ 5` proof excludes spurious common
neighbours via "a doubled signed coordinate cannot be a signed coordinate"
facts (`signVal_ne_add`, `signVal_self_add_ne_signVal`, …) that are FALSE at
`n = 3`, where `1 + 1 = negFin 3` is itself a nonzero signed value.

The tractability — and the reason uniqueness still holds at `n = 3` — comes from
the hypotheses `hde : d ≠ e` and `hne : e ≠ opposite d`.  Together they force `d`
and `e` to live on **different coordinates** (different axis-kind OR different
block): if they shared axis-kind AND block, they would differ only in sign, so
`e = opposite d` (excluded by `hne`) or `d = e` (excluded by `hde`).  Hence
`signedAxisPoint d` and `signedAxisPoint e` have *disjoint support*, which bounds
the step classifier to exactly the two architect outcomes and kills the
same-coordinate sub-cases regardless of the `1 + 1 = negFin 3` collision.

  * `common_step_force_n3` — private step classifier: if a step `f` from
    `signedAxisPoint d` and a step `g` from `signedAxisPoint e` land on the same
    torus point, then either both steps point back to the origin
    (`f = signedAxisStep (opposite d)`, `g = signedAxisStep (opposite e)`) or
    they cross to the diagonal (`f = signedAxisStep e`, `g = signedAxisStep d`).
    Finite `4 × 4 × 4 × 4` case split (signed-axis kinds × `Step` kinds), mirroring
    `N3Opposite.step_force_n3`'s discharge style.

  * `common_neighbour_unique_of_not_opposite_n3` — the headline assembly: unpack
    the two adjacencies, feed the merged equation to `common_step_force_n3`, and
    finish each branch (the origin branch contradicts `hw0`; the diagonal branch
    is the definition of `torusDiagonal`).

The `n ≥ 5` originals are untouched; this file only adds the `_n3` variant.
-/

import Extraspecial.N3RootDir

namespace Extraspecial

/-! ### A few `Fin 3` sign-sum facts (proved inline by `decide`)

These mirror the like-named *private* facts of `N3Opposite`; reproduced here
since `private` does not export across files. -/

/-- In `Fin 3`: `1 + negFin 3 = 0`. -/
private theorem one_add_negFin_3' : (1 : Fin 3) + negFin 3 = (0 : Fin 3) := by
  rw [negFin_3_eq_two]; decide

/-- In `Fin 3`: `negFin 3 + 1 = 0`. -/
private theorem negFin_add_one_3' : negFin 3 + (1 : Fin 3) = (0 : Fin 3) := by
  rw [negFin_3_eq_two]; decide

/-! ### Back-cancellation to the origin (`n = 3`)

`N3Opposite.signedAxisPoint_oppStep_eq_origin` is *private*, so the origin branch
of the assembly cannot call it directly.  We re-derive the identity here using
the *public* `torusDiagonal_coord` (the diagonal point is the componentwise sum
of the two signed-axis points) and the two cancelling `Fin 3` facts above. -/

/-- **Opposite signed-axis points cancel (`n = 3`).**  Componentwise,
`signedAxisPoint d + signedAxisPoint (opposite d) = 0`.  Local re-derivation of
`N3Opposite.signedAxisPoint_add_opposite_n3` (which is private). -/
private theorem signedAxisPoint_add_opposite_n3' {k : Nat} [NeZero k]
    (d : SignedAxis k) (j : Fin k) :
    (signedAxisPoint d : Torus k 3).1 j + (signedAxisPoint (opposite d) : Torus k 3).1 j
        = (0 : Fin 3)
      ∧ (signedAxisPoint d : Torus k 3).2 j
          + (signedAxisPoint (opposite d) : Torus k 3).2 j = (0 : Fin 3) := by
  have cancel : ∀ (i : Fin k) (a b : Fin 3), a + b = 0 →
      single (n := 3) i a j + single (n := 3) i b j = (0 : Fin 3) := by
    intro i a b hab
    by_cases hj : j = i
    · rw [hj, single_at_self_n3, single_at_self_n3]; exact hab
    · rw [single_eq_ite, single_eq_ite, if_neg hj, if_neg hj]; rfl
  rcases d with ⟨sd, axd⟩
  cases sd <;> cases axd <;> rename_i i
  · refine ⟨?_, ?_⟩
    · rw [signedAxisPoint_AAxis_pos, show opposite ((Sign.pos, Axis.AAxis i) : SignedAxis k)
            = (Sign.neg, Axis.AAxis i) from rfl, signedAxisPoint_AAxis_neg]
      exact cancel i 1 (negFin 3) one_add_negFin_3'
    · rfl
  · refine ⟨?_, ?_⟩
    · rfl
    · rw [signedAxisPoint_CAxis_pos, show opposite ((Sign.pos, Axis.CAxis i) : SignedAxis k)
            = (Sign.neg, Axis.CAxis i) from rfl, signedAxisPoint_CAxis_neg]
      exact cancel i 1 (negFin 3) one_add_negFin_3'
  · refine ⟨?_, ?_⟩
    · rw [signedAxisPoint_AAxis_neg, show opposite ((Sign.neg, Axis.AAxis i) : SignedAxis k)
            = (Sign.pos, Axis.AAxis i) from rfl, signedAxisPoint_AAxis_pos]
      exact cancel i (negFin 3) 1 negFin_add_one_3'
    · rfl
  · refine ⟨?_, ?_⟩
    · rfl
    · rw [signedAxisPoint_CAxis_neg, show opposite ((Sign.neg, Axis.CAxis i) : SignedAxis k)
            = (Sign.pos, Axis.CAxis i) from rfl, signedAxisPoint_CAxis_pos]
      exact cancel i (negFin 3) 1 negFin_add_one_3'

/-- **Back-cancellation (`n = 3`).**  Stepping from `signedAxisPoint d` along the
*opposite* signed axis returns to the origin.  Local re-derivation of
`N3Opposite.signedAxisPoint_oppStep_eq_origin` (which is private):
`torusStep (signedAxisStep (opposite d)) (signedAxisPoint d) = torusDiagonal d
(opposite d)` by `rfl`, whose coordinates are the componentwise sums handled by
`signedAxisPoint_add_opposite_n3'`. -/
private theorem signedAxisPoint_oppStep_eq_origin' {k : Nat} [NeZero k] (d : SignedAxis k) :
    torusStep (signedAxisStep (opposite d)) (signedAxisPoint d : Torus k 3) = torusZero k 3 := by
  have hdiag : torusStep (signedAxisStep (opposite d)) (signedAxisPoint d : Torus k 3)
             = torusDiagonal d (opposite d) := rfl
  rw [hdiag]
  apply Prod.ext
  · funext j
    rw [(torusDiagonal_coord (n := 3) d (opposite d) j).1]
    exact (signedAxisPoint_add_opposite_n3' d j).1
  · funext j
    rw [(torusDiagonal_coord (n := 3) d (opposite d) j).2]
    exact (signedAxisPoint_add_opposite_n3' d j).2

/-! ### TARGET A — the private common-step classifier (`n = 3`) -/

-- The classifier is the `4 × 4 × 4 × 4` case split on `(d, e, f, g)` (signed-axis
-- kinds × `Step` kinds).  Two cost issues had to be tamed (each verified against
-- the build):
--   (1) The single `256`-leaf blast is intractable: it timed out at `whnf` with
--       `maxHeartbeats 4000000` and ran > 20 min under `maxHeartbeats 0`.  So we
--       split along the `(axd, axe)` axis-kind pair into four fixed-kind sub-lemmas,
--       each a `4 × 4 × 4` (`64`-leaf) blast, and dispatch.
--   (2) Splitting all eight per-coordinate equations (four free block indices →
--       `2^6` `if`-conditions) is *still* intractable per sub-lemma (did not finish
--       within `maxHeartbeats 30000000`).  So each sub-blast uses a two-pass
--       discharge: pass 1 splits only the four f/g-block equations (the `jf`/`jg`
--       indices) and closes the leaves that resolves; the few survivors then also
--       get the d/e-block equations split.  This keeps the live `if`-condition count
--       near `step_force_n3`'s.
-- With the two-pass discharge each sub-lemma elaborates well inside the FLAGGED
-- `maxHeartbeats 8000000` local budget.

set_option maxHeartbeats 8000000 in
/-- AA-kind common-step classifier (`d`, `e` both `AAxis`).  64-leaf blast. -/
private theorem common_step_force_AA {k : Nat} [NeZero k] (sd se : Sign) (id ie : Fin k)
    (f g : Step k)
    (hde : ((sd, Axis.AAxis id) : SignedAxis k) ≠ (se, Axis.AAxis ie))
    (hne : ((se, Axis.AAxis ie) : SignedAxis k) ≠ opposite (sd, Axis.AAxis id))
    (h : torusStep f (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k 3)
       = torusStep g (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k 3)) :
    (f = signedAxisStep (opposite ((sd, Axis.AAxis id) : SignedAxis k))
        ∧ g = signedAxisStep (opposite ((se, Axis.AAxis ie) : SignedAxis k))) ∨
    (f = signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)
        ∧ g = signedAxisStep ((sd, Axis.AAxis id) : SignedAxis k)) := by
  have ha_full : ∀ j,
      (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k 3).1 j
          + (evalStep f : X k 3).a j
        = (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k 3).1 j
          + (evalStep g : X k 3).a j :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hc_full : ∀ j,
      (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k 3).2 j
          + (evalStep f : X k 3).c j
        = (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k 3).2 j
          + (evalStep g : X k 3).c j :=
    fun j => congrFun (congrArg Prod.snd h) j
  cases sd <;> cases se <;> cases f <;> cases g <;>
    (rename_i jf jg
     have Ed := ha_full id; have Ee := ha_full ie
     have Ef := ha_full jf; have Eg := ha_full jg
     have Fd := hc_full id; have Fe := hc_full ie
     have Ff := hc_full jf; have Fg := hc_full jg
     clear ha_full hc_full h
     simp only [signedAxisPoint_AAxis_pos, signedAxisPoint_AAxis_neg,
       signedAxisPoint_CAxis_pos, signedAxisPoint_CAxis_neg,
       evalStep_Ap_a, evalStep_Am_a, evalStep_Cp_a, evalStep_Cm_a,
       evalStep_Ap_c, evalStep_Am_c, evalStep_Cp_c, evalStep_Cm_c,
       single_at_self_n3, single_eq_ite, negFin_3_eq_two] at Ed Ee Ef Eg Fd Fe Ff Fg
     -- Two-pass discharge.  Pass 1 splits only the four f/g-block equations
     -- (`jf`/`jg` indices) — few `if`-conditions, so the tree stays small (the
     -- full eight-equation split is exponential at four free block indices and
     -- does not terminate within any sane budget).  Most leaves close immediately
     -- from the disjuncts / `Fin 3` `decide` refutations / `hde`/`hne`.  The few
     -- survivors (needing `d`/`e`'s block constraint) then get the d/e-block
     -- equations split too, and the same discharge re-run.
     -- Pass 1: split only the four f/g-block equations.
     repeat' first
       | split at Ef | split at Eg | split at Ff | split at Fg
     -- Close the leaves resolved by the f/g-block split (`try`: survivors remain).
     all_goals (try (subst_vars <;>
       first
       | exact Or.inl ⟨rfl, rfl⟩
       | exact Or.inr ⟨rfl, rfl⟩
       | exact absurd rfl hde
       | exact absurd rfl hne
       | contradiction
       | exact absurd Ed (by decide) | exact absurd Ee (by decide)
       | exact absurd Ef (by decide) | exact absurd Eg (by decide)
       | exact absurd Fd (by decide) | exact absurd Fe (by decide)
       | exact absurd Ff (by decide) | exact absurd Fg (by decide)
       | exact absurd Ed.symm (by decide) | exact absurd Ee.symm (by decide)
       | exact absurd Ef.symm (by decide) | exact absurd Eg.symm (by decide)
       | exact absurd Fd.symm (by decide) | exact absurd Fe.symm (by decide)
       | exact absurd Ff.symm (by decide) | exact absurd Fg.symm (by decide)))
     -- Pass 2: survivors need `d`/`e`'s block constraint — split those too, discharge.
     all_goals (repeat' first
       | split at Ed | split at Ee | split at Fd | split at Fe)
     all_goals (subst_vars <;>
       first
       | exact Or.inl ⟨rfl, rfl⟩
       | exact Or.inr ⟨rfl, rfl⟩
       | exact absurd rfl hde
       | exact absurd rfl hne
       | contradiction
       | exact absurd Ed (by decide) | exact absurd Ee (by decide)
       | exact absurd Ef (by decide) | exact absurd Eg (by decide)
       | exact absurd Fd (by decide) | exact absurd Fe (by decide)
       | exact absurd Ff (by decide) | exact absurd Fg (by decide)
       | exact absurd Ed.symm (by decide) | exact absurd Ee.symm (by decide)
       | exact absurd Ef.symm (by decide) | exact absurd Eg.symm (by decide)
       | exact absurd Fd.symm (by decide) | exact absurd Fe.symm (by decide)
       | exact absurd Ff.symm (by decide) | exact absurd Fg.symm (by decide)))

set_option maxHeartbeats 8000000 in
/-- AC-kind common-step classifier (`d` `AAxis`, `e` `CAxis`).  64-leaf blast. -/
private theorem common_step_force_AC {k : Nat} [NeZero k] (sd se : Sign) (id ie : Fin k)
    (f g : Step k)
    (hde : ((sd, Axis.AAxis id) : SignedAxis k) ≠ (se, Axis.CAxis ie))
    (hne : ((se, Axis.CAxis ie) : SignedAxis k) ≠ opposite (sd, Axis.AAxis id))
    (h : torusStep f (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k 3)
       = torusStep g (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k 3)) :
    (f = signedAxisStep (opposite ((sd, Axis.AAxis id) : SignedAxis k))
        ∧ g = signedAxisStep (opposite ((se, Axis.CAxis ie) : SignedAxis k))) ∨
    (f = signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)
        ∧ g = signedAxisStep ((sd, Axis.AAxis id) : SignedAxis k)) := by
  have ha_full : ∀ j,
      (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k 3).1 j
          + (evalStep f : X k 3).a j
        = (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k 3).1 j
          + (evalStep g : X k 3).a j :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hc_full : ∀ j,
      (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k 3).2 j
          + (evalStep f : X k 3).c j
        = (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k 3).2 j
          + (evalStep g : X k 3).c j :=
    fun j => congrFun (congrArg Prod.snd h) j
  cases sd <;> cases se <;> cases f <;> cases g <;>
    (rename_i jf jg
     have Ed := ha_full id; have Ee := ha_full ie
     have Ef := ha_full jf; have Eg := ha_full jg
     have Fd := hc_full id; have Fe := hc_full ie
     have Ff := hc_full jf; have Fg := hc_full jg
     clear ha_full hc_full h
     simp only [signedAxisPoint_AAxis_pos, signedAxisPoint_AAxis_neg,
       signedAxisPoint_CAxis_pos, signedAxisPoint_CAxis_neg,
       evalStep_Ap_a, evalStep_Am_a, evalStep_Cp_a, evalStep_Cm_a,
       evalStep_Ap_c, evalStep_Am_c, evalStep_Cp_c, evalStep_Cm_c,
       single_at_self_n3, single_eq_ite, negFin_3_eq_two] at Ed Ee Ef Eg Fd Fe Ff Fg
     -- Two-pass discharge.  Pass 1 splits only the four f/g-block equations
     -- (`jf`/`jg` indices) — few `if`-conditions, so the tree stays small (the
     -- full eight-equation split is exponential at four free block indices and
     -- does not terminate within any sane budget).  Most leaves close immediately
     -- from the disjuncts / `Fin 3` `decide` refutations / `hde`/`hne`.  The few
     -- survivors (needing `d`/`e`'s block constraint) then get the d/e-block
     -- equations split too, and the same discharge re-run.
     -- Pass 1: split only the four f/g-block equations.
     repeat' first
       | split at Ef | split at Eg | split at Ff | split at Fg
     -- Close the leaves resolved by the f/g-block split (`try`: survivors remain).
     all_goals (try (subst_vars <;>
       first
       | exact Or.inl ⟨rfl, rfl⟩
       | exact Or.inr ⟨rfl, rfl⟩
       | exact absurd rfl hde
       | exact absurd rfl hne
       | contradiction
       | exact absurd Ed (by decide) | exact absurd Ee (by decide)
       | exact absurd Ef (by decide) | exact absurd Eg (by decide)
       | exact absurd Fd (by decide) | exact absurd Fe (by decide)
       | exact absurd Ff (by decide) | exact absurd Fg (by decide)
       | exact absurd Ed.symm (by decide) | exact absurd Ee.symm (by decide)
       | exact absurd Ef.symm (by decide) | exact absurd Eg.symm (by decide)
       | exact absurd Fd.symm (by decide) | exact absurd Fe.symm (by decide)
       | exact absurd Ff.symm (by decide) | exact absurd Fg.symm (by decide)))
     -- Pass 2: survivors need `d`/`e`'s block constraint — split those too, discharge.
     all_goals (repeat' first
       | split at Ed | split at Ee | split at Fd | split at Fe)
     all_goals (subst_vars <;>
       first
       | exact Or.inl ⟨rfl, rfl⟩
       | exact Or.inr ⟨rfl, rfl⟩
       | exact absurd rfl hde
       | exact absurd rfl hne
       | contradiction
       | exact absurd Ed (by decide) | exact absurd Ee (by decide)
       | exact absurd Ef (by decide) | exact absurd Eg (by decide)
       | exact absurd Fd (by decide) | exact absurd Fe (by decide)
       | exact absurd Ff (by decide) | exact absurd Fg (by decide)
       | exact absurd Ed.symm (by decide) | exact absurd Ee.symm (by decide)
       | exact absurd Ef.symm (by decide) | exact absurd Eg.symm (by decide)
       | exact absurd Fd.symm (by decide) | exact absurd Fe.symm (by decide)
       | exact absurd Ff.symm (by decide) | exact absurd Fg.symm (by decide)))

set_option maxHeartbeats 8000000 in
/-- CA-kind common-step classifier (`d` `CAxis`, `e` `AAxis`).  64-leaf blast. -/
private theorem common_step_force_CA {k : Nat} [NeZero k] (sd se : Sign) (id ie : Fin k)
    (f g : Step k)
    (hde : ((sd, Axis.CAxis id) : SignedAxis k) ≠ (se, Axis.AAxis ie))
    (hne : ((se, Axis.AAxis ie) : SignedAxis k) ≠ opposite (sd, Axis.CAxis id))
    (h : torusStep f (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k 3)
       = torusStep g (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k 3)) :
    (f = signedAxisStep (opposite ((sd, Axis.CAxis id) : SignedAxis k))
        ∧ g = signedAxisStep (opposite ((se, Axis.AAxis ie) : SignedAxis k))) ∨
    (f = signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)
        ∧ g = signedAxisStep ((sd, Axis.CAxis id) : SignedAxis k)) := by
  have ha_full : ∀ j,
      (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k 3).1 j
          + (evalStep f : X k 3).a j
        = (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k 3).1 j
          + (evalStep g : X k 3).a j :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hc_full : ∀ j,
      (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k 3).2 j
          + (evalStep f : X k 3).c j
        = (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k 3).2 j
          + (evalStep g : X k 3).c j :=
    fun j => congrFun (congrArg Prod.snd h) j
  cases sd <;> cases se <;> cases f <;> cases g <;>
    (rename_i jf jg
     have Ed := ha_full id; have Ee := ha_full ie
     have Ef := ha_full jf; have Eg := ha_full jg
     have Fd := hc_full id; have Fe := hc_full ie
     have Ff := hc_full jf; have Fg := hc_full jg
     clear ha_full hc_full h
     simp only [signedAxisPoint_AAxis_pos, signedAxisPoint_AAxis_neg,
       signedAxisPoint_CAxis_pos, signedAxisPoint_CAxis_neg,
       evalStep_Ap_a, evalStep_Am_a, evalStep_Cp_a, evalStep_Cm_a,
       evalStep_Ap_c, evalStep_Am_c, evalStep_Cp_c, evalStep_Cm_c,
       single_at_self_n3, single_eq_ite, negFin_3_eq_two] at Ed Ee Ef Eg Fd Fe Ff Fg
     -- Two-pass discharge.  Pass 1 splits only the four f/g-block equations
     -- (`jf`/`jg` indices) — few `if`-conditions, so the tree stays small (the
     -- full eight-equation split is exponential at four free block indices and
     -- does not terminate within any sane budget).  Most leaves close immediately
     -- from the disjuncts / `Fin 3` `decide` refutations / `hde`/`hne`.  The few
     -- survivors (needing `d`/`e`'s block constraint) then get the d/e-block
     -- equations split too, and the same discharge re-run.
     -- Pass 1: split only the four f/g-block equations.
     repeat' first
       | split at Ef | split at Eg | split at Ff | split at Fg
     -- Close the leaves resolved by the f/g-block split (`try`: survivors remain).
     all_goals (try (subst_vars <;>
       first
       | exact Or.inl ⟨rfl, rfl⟩
       | exact Or.inr ⟨rfl, rfl⟩
       | exact absurd rfl hde
       | exact absurd rfl hne
       | contradiction
       | exact absurd Ed (by decide) | exact absurd Ee (by decide)
       | exact absurd Ef (by decide) | exact absurd Eg (by decide)
       | exact absurd Fd (by decide) | exact absurd Fe (by decide)
       | exact absurd Ff (by decide) | exact absurd Fg (by decide)
       | exact absurd Ed.symm (by decide) | exact absurd Ee.symm (by decide)
       | exact absurd Ef.symm (by decide) | exact absurd Eg.symm (by decide)
       | exact absurd Fd.symm (by decide) | exact absurd Fe.symm (by decide)
       | exact absurd Ff.symm (by decide) | exact absurd Fg.symm (by decide)))
     -- Pass 2: survivors need `d`/`e`'s block constraint — split those too, discharge.
     all_goals (repeat' first
       | split at Ed | split at Ee | split at Fd | split at Fe)
     all_goals (subst_vars <;>
       first
       | exact Or.inl ⟨rfl, rfl⟩
       | exact Or.inr ⟨rfl, rfl⟩
       | exact absurd rfl hde
       | exact absurd rfl hne
       | contradiction
       | exact absurd Ed (by decide) | exact absurd Ee (by decide)
       | exact absurd Ef (by decide) | exact absurd Eg (by decide)
       | exact absurd Fd (by decide) | exact absurd Fe (by decide)
       | exact absurd Ff (by decide) | exact absurd Fg (by decide)
       | exact absurd Ed.symm (by decide) | exact absurd Ee.symm (by decide)
       | exact absurd Ef.symm (by decide) | exact absurd Eg.symm (by decide)
       | exact absurd Fd.symm (by decide) | exact absurd Fe.symm (by decide)
       | exact absurd Ff.symm (by decide) | exact absurd Fg.symm (by decide)))

set_option maxHeartbeats 8000000 in
/-- CC-kind common-step classifier (`d`, `e` both `CAxis`).  64-leaf blast. -/
private theorem common_step_force_CC {k : Nat} [NeZero k] (sd se : Sign) (id ie : Fin k)
    (f g : Step k)
    (hde : ((sd, Axis.CAxis id) : SignedAxis k) ≠ (se, Axis.CAxis ie))
    (hne : ((se, Axis.CAxis ie) : SignedAxis k) ≠ opposite (sd, Axis.CAxis id))
    (h : torusStep f (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k 3)
       = torusStep g (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k 3)) :
    (f = signedAxisStep (opposite ((sd, Axis.CAxis id) : SignedAxis k))
        ∧ g = signedAxisStep (opposite ((se, Axis.CAxis ie) : SignedAxis k))) ∨
    (f = signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)
        ∧ g = signedAxisStep ((sd, Axis.CAxis id) : SignedAxis k)) := by
  have ha_full : ∀ j,
      (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k 3).1 j
          + (evalStep f : X k 3).a j
        = (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k 3).1 j
          + (evalStep g : X k 3).a j :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hc_full : ∀ j,
      (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k 3).2 j
          + (evalStep f : X k 3).c j
        = (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k 3).2 j
          + (evalStep g : X k 3).c j :=
    fun j => congrFun (congrArg Prod.snd h) j
  cases sd <;> cases se <;> cases f <;> cases g <;>
    (rename_i jf jg
     have Ed := ha_full id; have Ee := ha_full ie
     have Ef := ha_full jf; have Eg := ha_full jg
     have Fd := hc_full id; have Fe := hc_full ie
     have Ff := hc_full jf; have Fg := hc_full jg
     clear ha_full hc_full h
     simp only [signedAxisPoint_AAxis_pos, signedAxisPoint_AAxis_neg,
       signedAxisPoint_CAxis_pos, signedAxisPoint_CAxis_neg,
       evalStep_Ap_a, evalStep_Am_a, evalStep_Cp_a, evalStep_Cm_a,
       evalStep_Ap_c, evalStep_Am_c, evalStep_Cp_c, evalStep_Cm_c,
       single_at_self_n3, single_eq_ite, negFin_3_eq_two] at Ed Ee Ef Eg Fd Fe Ff Fg
     -- Two-pass discharge.  Pass 1 splits only the four f/g-block equations
     -- (`jf`/`jg` indices) — few `if`-conditions, so the tree stays small (the
     -- full eight-equation split is exponential at four free block indices and
     -- does not terminate within any sane budget).  Most leaves close immediately
     -- from the disjuncts / `Fin 3` `decide` refutations / `hde`/`hne`.  The few
     -- survivors (needing `d`/`e`'s block constraint) then get the d/e-block
     -- equations split too, and the same discharge re-run.
     -- Pass 1: split only the four f/g-block equations.
     repeat' first
       | split at Ef | split at Eg | split at Ff | split at Fg
     -- Close the leaves resolved by the f/g-block split (`try`: survivors remain).
     all_goals (try (subst_vars <;>
       first
       | exact Or.inl ⟨rfl, rfl⟩
       | exact Or.inr ⟨rfl, rfl⟩
       | exact absurd rfl hde
       | exact absurd rfl hne
       | contradiction
       | exact absurd Ed (by decide) | exact absurd Ee (by decide)
       | exact absurd Ef (by decide) | exact absurd Eg (by decide)
       | exact absurd Fd (by decide) | exact absurd Fe (by decide)
       | exact absurd Ff (by decide) | exact absurd Fg (by decide)
       | exact absurd Ed.symm (by decide) | exact absurd Ee.symm (by decide)
       | exact absurd Ef.symm (by decide) | exact absurd Eg.symm (by decide)
       | exact absurd Fd.symm (by decide) | exact absurd Fe.symm (by decide)
       | exact absurd Ff.symm (by decide) | exact absurd Fg.symm (by decide)))
     -- Pass 2: survivors need `d`/`e`'s block constraint — split those too, discharge.
     all_goals (repeat' first
       | split at Ed | split at Ee | split at Fd | split at Fe)
     all_goals (subst_vars <;>
       first
       | exact Or.inl ⟨rfl, rfl⟩
       | exact Or.inr ⟨rfl, rfl⟩
       | exact absurd rfl hde
       | exact absurd rfl hne
       | contradiction
       | exact absurd Ed (by decide) | exact absurd Ee (by decide)
       | exact absurd Ef (by decide) | exact absurd Eg (by decide)
       | exact absurd Fd (by decide) | exact absurd Fe (by decide)
       | exact absurd Ff (by decide) | exact absurd Fg (by decide)
       | exact absurd Ed.symm (by decide) | exact absurd Ee.symm (by decide)
       | exact absurd Ef.symm (by decide) | exact absurd Eg.symm (by decide)
       | exact absurd Fd.symm (by decide) | exact absurd Fe.symm (by decide)
       | exact absurd Ff.symm (by decide) | exact absurd Fg.symm (by decide)))

/-- **Private common-step classifier (`n = 3`).**  For distinct non-opposite
signed axes `d`, `e`, if a single step `f` from `signedAxisPoint d` and a single
step `g` from `signedAxisPoint e` land on the *same* torus point, then either
both steps point back to the origin, or they cross to the diagonal.

`hde`/`hne` force `d`, `e` onto different coordinates (different axis-kind or
different block), so `signedAxisPoint d`, `signedAxisPoint e` have disjoint
support; the merged per-coordinate equation then pins `{f, g}` into exactly the
two stated pairings.  Dispatches on the `(d, e)` axis-kind pair to the four
fixed-kind `64`-leaf sub-blasts above. -/
private theorem common_step_force_n3 {k : Nat} [NeZero k] (d e : SignedAxis k) (f g : Step k)
    (hde : d ≠ e) (hne : e ≠ opposite d)
    (h : torusStep f (signedAxisPoint d : Torus k 3) = torusStep g (signedAxisPoint e : Torus k 3)) :
    (f = signedAxisStep (opposite d) ∧ g = signedAxisStep (opposite e)) ∨
    (f = signedAxisStep e ∧ g = signedAxisStep d) := by
  rcases d with ⟨sd, axd⟩
  rcases e with ⟨se, axe⟩
  cases axd with
  | AAxis id =>
    cases axe with
    | AAxis ie => exact common_step_force_AA sd se id ie f g hde hne h
    | CAxis ie => exact common_step_force_AC sd se id ie f g hde hne h
  | CAxis id =>
    cases axe with
    | AAxis ie => exact common_step_force_CA sd se id ie f g hde hne h
    | CAxis ie => exact common_step_force_CC sd se id ie f g hde hne h

/-! ### TARGET B — diagonal-uniqueness assembly (`n = 3`) -/

/-- **`common_neighbour_unique_of_not_opposite` at `n = 3`** (cert-free).  For
distinct non-opposite signed axes `d`, `e`, the unique non-origin common
torus-adjacency neighbour of `signedAxisPoint d` and `signedAxisPoint e` is the
diagonal `torusDiagonal d e`.

Assembly: unpack `hwd = ⟨f, hf⟩` and `hwe = ⟨g, hg⟩`, merge to
`torusStep f (signedAxisPoint d) = torusStep g (signedAxisPoint e)`, and apply
`common_step_force_n3`.  In the origin branch `f = signedAxisStep (opposite d)`,
back-cancellation lands `w` on the origin, contradicting `hw0`.  In the diagonal
branch `f = signedAxisStep e`, `w = torusStep (signedAxisStep e) (signedAxisPoint
d) = torusDiagonal d e` by the definition of `torusDiagonal`. -/
theorem common_neighbour_unique_of_not_opposite_n3 {k : Nat} [NeZero k]
    {d e : SignedAxis k} (hde : d ≠ e) (hne : e ≠ opposite d) {w : Torus k 3}
    (hw0 : w ≠ torusZero k 3)
    (hwd : torusAdj (signedAxisPoint d) w) (hwe : torusAdj (signedAxisPoint e) w) :
    w = torusDiagonal d e := by
  obtain ⟨f, hf⟩ := hwd
  obtain ⟨g, hg⟩ := hwe
  -- `hf : w = torusStep f (signedAxisPoint d)`, `hg : w = torusStep g (signedAxisPoint e)`.
  have h : torusStep f (signedAxisPoint d : Torus k 3)
         = torusStep g (signedAxisPoint e : Torus k 3) := by
    rw [← hf, ← hg]
  rcases common_step_force_n3 d e f g hde hne h with ⟨hf_eq, _⟩ | ⟨hf_eq, _⟩
  · -- Origin branch: `f = signedAxisStep (opposite d)` ⟹ `w = torusZero`, contradicting `hw0`.
    exfalso
    apply hw0
    rw [hf, hf_eq]
    exact signedAxisPoint_oppStep_eq_origin' d
  · -- Diagonal branch: `f = signedAxisStep e` ⟹ `w = torusDiagonal d e` by def.
    rw [hf, hf_eq]
    rfl

/-! ### TARGET C — diagonal-equivariance of a rooted automorphism (`n = 3`) -/

/-- **`torusMap_diagonal` at `n = 3`** (cert-free).  A rooted torus automorphism
`F` sends the diagonal `torusDiagonal d e` of distinct non-opposite signed axes
to the diagonal of their `rootDirMap_n3`-images:
`F (torusDiagonal d e) = torusDiagonal (rootDirMap_n3 F hF d) (rootDirMap_n3 F hF e)`.

This mirrors the `n ≥ 5` template `torusMap_diagonal` (TorusRigidity, Target C)
with the `_n3` substitutions; the `5 ≤ n` hypothesis is dropped.  `F` maps
`signedAxisPoint d → signedAxisPoint (rootDirMap_n3 d)` (`rootDirMap_n3_spec`)
and preserves adjacency (`F.map_adj`), so `F (torusDiagonal d e)` is a non-origin
common torus-adjacency neighbour of `signedAxisPoint (rootDirMap_n3 d)` and
`signedAxisPoint (rootDirMap_n3 e)`; injectivity of `rootDirMap_n3` and its
commutation with `opposite` give the distinct/non-opposite hypotheses, and
`common_neighbour_unique_of_not_opposite_n3` identifies the neighbour with the
diagonal of the images. -/
theorem torusMap_diagonal_n3 {k : Nat} [NeZero k]
    (F : TorusAut k 3) (hF : F.Rooted)
    {d e : SignedAxis k} (hde : d ≠ e) (hne : e ≠ opposite d) :
    F.toFun (torusDiagonal d e) =
      torusDiagonal (rootDirMap_n3 F hF d) (rootDirMap_n3 F hF e) := by
  -- rootDirMap_n3 d ≠ rootDirMap_n3 e.
  have hde' : rootDirMap_n3 F hF d ≠ rootDirMap_n3 F hF e := fun h =>
    hde (rootDirMap_n3_injective F hF h)
  -- rootDirMap_n3 e ≠ opposite (rootDirMap_n3 d).
  have hne' : rootDirMap_n3 F hF e ≠ opposite (rootDirMap_n3 F hF d) := by
    intro h
    have hopp_comm : opposite (rootDirMap_n3 F hF d) = rootDirMap_n3 F hF (opposite d) :=
      (rootDirMap_n3_preserves_opposite F hF d).symm
    rw [hopp_comm] at h
    exact hne (rootDirMap_n3_injective F hF h)
  -- F (torusDiagonal d e) is adjacent to signedAxisPoint (rootDirMap_n3 d) and (rootDirMap_n3 e).
  have hadj1 :
      torusAdj (signedAxisPoint (rootDirMap_n3 F hF d)) (F.toFun (torusDiagonal d e)) := by
    have := F.map_adj.mp (torusAdj_signedAxisPoint_torusDiagonal d e)
    rwa [rootDirMap_n3_spec F hF d] at this
  have hadj2 :
      torusAdj (signedAxisPoint (rootDirMap_n3 F hF e)) (F.toFun (torusDiagonal d e)) := by
    have := F.map_adj.mp (torusAdj_signedAxisPoint_torusDiagonal' d e)
    rwa [rootDirMap_n3_spec F hF e] at this
  -- F (torusDiagonal d e) ≠ torusZero.
  have hne_zero : F.toFun (torusDiagonal d e) ≠ torusZero k 3 := by
    intro hFdiag
    have hzero : torusDiagonal d e = torusZero k 3 := by
      have hFeq : F.toFun (torusDiagonal d e) = F.toFun (torusZero k 3) := by
        rw [hFdiag, hF]
      exact F.injective hFeq
    exact (torusDiagonal_ne_torusZero_n3 hne) hzero
  -- Identify the common neighbour with the diagonal of the images.
  exact common_neighbour_unique_of_not_opposite_n3 hde' hne' hne_zero hadj1 hadj2

end Extraspecial
