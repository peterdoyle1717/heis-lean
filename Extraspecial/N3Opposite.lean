/-
# Extraspecial.N3Opposite — n = 3 opposite-origin torus geometry (packet N3-5b)

Self-contained.  No Mathlib (core Lean 4 only).  No `native_decide`.  Kernel
`decide` on `Fin 3` is used only via the already-imported `N3Red` lemmas (and a
handful of inline concrete `Fin 3` (in)equalities).

This packet ports the two `n ≥ 5` opposite-origin torus-geometry lemmas of
`TorusRigidity` down to `n = 3`, *cert-free*: there is no `5 ≤ n` hypothesis.
The `n ≥ 5` originals rely on `signVal_ne_zero`, `one_ne_negFin_of_nge5`, and the
sign-sum analysis, all of which are FALSE at `n = 3` (where `1 + 1 = negFin 3`
and `2·(±1)` is itself a nonzero `±1`).  We re-derive the `n = 3` facts from the
explicit per-block displacement values via `Fin 3` arithmetic.

The crux is the structural helper `torusDiagonal_coord`, which identifies the
diagonal point's coordinates with the *componentwise sum* of the two signed-axis
points:

  `(torusDiagonal d e).1 j = (signedAxisPoint d).1 j + (signedAxisPoint e).1 j`
  `(torusDiagonal d e).2 j = (signedAxisPoint d).2 j + (signedAxisPoint e).2 j`

This reduces "`torusDiagonal d e = torusZero` iff `e = opposite d`" to a
per-coordinate `Fin 3` statement.

  * `torusDiagonal_ne_torusZero_n3` — for `e ≠ opposite d` the diagonal is
    nonzero (the `n = 3` analogue of `torusDiagonal_ne_torusZero`).

  * `common_neighbour_of_not_opposite_n3` — trivial assembly: the diagonal is a
    nonzero common neighbour of `signedAxisPoint d` and `signedAxisPoint e`.

  * `opposite_common_neighbour_is_origin_n3` — an opposite pair has only the
    origin as a common neighbour (the `n = 3` analogue of
    `opposite_common_neighbour_is_origin`), via the private step classifier
    `step_force_n3` and the back-cancellation `signedAxisPoint_oppStep_eq_origin`.

The `n ≥ 5` originals are untouched; this file only adds the `_n3` variants.
-/

import Extraspecial.N3Rigidity

namespace Extraspecial

/-! ### Structural helper — the diagonal is the componentwise sum -/

/-- **The diagonal point is the componentwise sum of the two signed-axis points
(`n = 3`).**  Since `torusDiagonal d e = torusStep (signedAxisStep e)
(signedAxisPoint d)`, its `.a` (`.1`) coordinate at block `j` is
`(signedAxisPoint d).1 j + (evalStep (signedAxisStep e)).a j`; and
`(evalStep (signedAxisStep e)).a j = (projT (evalStep (signedAxisStep e))).1 j =
(signedAxisPoint e).1 j` by `projT_evalStep_signedAxis`.  Likewise for `.c`
(`.2`).  This is `n`-general, but we only need it at `n = 3`. -/
theorem torusDiagonal_coord {k n : Nat} [NeZero n] (d e : SignedAxis k) (j : Fin k) :
    (torusDiagonal d e : Torus k n).1 j
        = (signedAxisPoint d : Torus k n).1 j + (signedAxisPoint e : Torus k n).1 j
      ∧ (torusDiagonal d e : Torus k n).2 j
        = (signedAxisPoint d : Torus k n).2 j + (signedAxisPoint e : Torus k n).2 j := by
  have hproj : projT (evalStep (signedAxisStep e) : X k n) = signedAxisPoint e :=
    projT_evalStep_signedAxis e
  -- `(evalStep (signedAxisStep e)).a j = (signedAxisPoint e).1 j`.
  have ha : (evalStep (signedAxisStep e) : X k n).a j = (signedAxisPoint e : Torus k n).1 j :=
    congrFun (congrArg Prod.fst hproj) j
  have hc : (evalStep (signedAxisStep e) : X k n).c j = (signedAxisPoint e : Torus k n).2 j :=
    congrFun (congrArg Prod.snd hproj) j
  refine ⟨?_, ?_⟩
  · show (signedAxisPoint d : Torus k n).1 j + (evalStep (signedAxisStep e) : X k n).a j
        = (signedAxisPoint d : Torus k n).1 j + (signedAxisPoint e : Torus k n).1 j
    rw [ha]
  · show (signedAxisPoint d : Torus k n).2 j + (evalStep (signedAxisStep e) : X k n).c j
        = (signedAxisPoint d : Torus k n).2 j + (signedAxisPoint e : Torus k n).2 j
    rw [hc]

/-! ### A few `Fin 3` sign-sum facts (proved inline by `decide`) -/

/-- In `Fin 3`: `1 + negFin 3 = 0`. -/
private theorem one_add_negFin_3 : (1 : Fin 3) + negFin 3 = (0 : Fin 3) := by
  rw [negFin_3_eq_two]; decide

/-- In `Fin 3`: `negFin 3 + 1 = 0`. -/
private theorem negFin_add_one_3 : negFin 3 + (1 : Fin 3) = (0 : Fin 3) := by
  rw [negFin_3_eq_two]; decide

/-- In `Fin 3`: `1 + 1 = negFin 3` (≠ 0). -/
private theorem one_add_one_3 : (1 : Fin 3) + (1 : Fin 3) = negFin 3 := by
  rw [negFin_3_eq_two]; decide

/-- In `Fin 3`: `negFin 3 + negFin 3 = 1` (≠ 0). -/
private theorem negFin_add_negFin_3 : negFin 3 + negFin 3 = (1 : Fin 3) := by
  rw [negFin_3_eq_two]; decide

/-! ### TARGET 1 — the diagonal is nonzero off the opposite pair (`n = 3`) -/

/-- **`torusDiagonal_ne_torusZero` at `n = 3`** (cert-free).  For `e ≠ opposite d`
the diagonal point is not the origin.

Contrapositive: if `torusDiagonal d e = torusZero` then, via `torusDiagonal_coord`,
`signedAxisPoint d + signedAxisPoint e = 0` componentwise.  Case-split on `d`,
`e` (sign × axis-kind × block).  Each `signedAxisPoint` is supported on a single
`±1` cell; the sum vanishes everywhere only when `d`, `e` share axis + block with
opposite signs (using `1 + negFin 3 = 0`, etc.), i.e. `e = opposite d`,
contradicting `hne`.  The `hde : d ≠ e` hypothesis is not needed. -/
theorem torusDiagonal_ne_torusZero_n3 {k : Nat} [NeZero k] {d e : SignedAxis k}
    (hne : e ≠ opposite d) :
    (torusDiagonal d e : Torus k 3) ≠ torusZero k 3 := by
  intro hwz
  apply hne
  -- Extract the per-coordinate vanishing of the componentwise sum.
  have hsum1 : ∀ j, (signedAxisPoint d : Torus k 3).1 j + (signedAxisPoint e : Torus k 3).1 j
                  = (0 : Fin 3) := by
    intro j
    have hco := (torusDiagonal_coord (n := 3) d e j).1
    have hz : (torusDiagonal d e : Torus k 3).1 j = (0 : Fin 3) := by
      rw [hwz]; rfl
    rw [hco] at hz; exact hz
  have hsum2 : ∀ j, (signedAxisPoint d : Torus k 3).2 j + (signedAxisPoint e : Torus k 3).2 j
                  = (0 : Fin 3) := by
    intro j
    have hco := (torusDiagonal_coord (n := 3) d e j).2
    have hz : (torusDiagonal d e : Torus k 3).2 j = (0 : Fin 3) := by
      rw [hwz]; rfl
    rw [hco] at hz; exact hz
  -- Now case-split on `d`, `e` and read the explicit single-cell values.
  rcases d with ⟨sd, axd⟩
  rcases e with ⟨se, axe⟩
  cases axd with
  | AAxis id =>
    cases axe with
    | AAxis ie =>
      -- Both A-axis.  `.1` sum = `single id (signVal sd) + single ie (signVal se)`.
      -- Block agreement first: test at `id` and `ie`.
      have hid : id = ie := by
        by_cases hii : id = ie
        · exact hii
        · exfalso
          -- At block `id`: d contributes its sign, e contributes 0 (ie ≠ id).
          have h1 := hsum1 id
          cases sd <;> cases se <;>
            first
            | (simp only [signedAxisPoint_AAxis_pos, single_eq_ite, if_neg hii,
                 if_pos (rfl : id = id), Fin.add_zero] at h1
               exact one_ne_zero_fin3 h1)
            | (simp only [signedAxisPoint_AAxis_pos, signedAxisPoint_AAxis_neg, single_eq_ite,
                 if_neg hii, if_pos (rfl : id = id), Fin.add_zero] at h1
               exact one_ne_zero_fin3 h1)
            | (simp only [signedAxisPoint_AAxis_neg, signedAxisPoint_AAxis_pos, single_eq_ite,
                 if_neg hii, if_pos (rfl : id = id), Fin.add_zero] at h1
               exact negFin_3_ne_zero h1)
            | (simp only [signedAxisPoint_AAxis_neg, single_eq_ite, if_neg hii,
                 if_pos (rfl : id = id), Fin.add_zero] at h1
               exact negFin_3_ne_zero h1)
      -- Same block.  Now signs must be opposite.
      subst hid
      have h1 := hsum1 id
      have hsign : se = (opposite ((sd, Axis.AAxis id) : SignedAxis k)).1 := by
        cases sd <;> cases se
        · -- pos, pos: 1 + 1 = negFin 3 ≠ 0.
          exfalso
          simp only [signedAxisPoint_AAxis_pos, single_at_self_n3, one_add_one_3] at h1
          exact negFin_3_ne_zero h1
        · -- pos, neg: opposite of (pos, ·) is (neg, ·); se = neg ✓.
          rfl
        · -- neg, pos: opposite of (neg, ·) is (pos, ·); se = pos ✓.
          rfl
        · -- neg, neg: negFin 3 + negFin 3 = 1 ≠ 0.
          exfalso
          simp only [signedAxisPoint_AAxis_neg, single_at_self_n3, negFin_add_negFin_3] at h1
          exact one_ne_zero_fin3 h1
      -- Conclude `(se, AAxis id) = opposite (sd, AAxis id)`.
      show ((se, Axis.AAxis id) : SignedAxis k) = opposite ((sd, Axis.AAxis id) : SignedAxis k)
      cases sd <;> (rw [hsign]; rfl)
    | CAxis ie =>
      -- d is A-axis, e is C-axis: `.1` at `id` forces `signVal sd = 0`, impossible.
      exfalso
      have h1 := hsum1 id
      cases sd <;> cases se <;>
        first
        | (simp only [signedAxisPoint_AAxis_pos, signedAxisPoint_CAxis_pos,
             single_at_self_n3, Fin.add_zero] at h1
           exact one_ne_zero_fin3 h1)
        | (simp only [signedAxisPoint_AAxis_pos, signedAxisPoint_CAxis_neg,
             single_at_self_n3, Fin.add_zero] at h1
           exact one_ne_zero_fin3 h1)
        | (simp only [signedAxisPoint_AAxis_neg, signedAxisPoint_CAxis_pos,
             single_at_self_n3, Fin.add_zero] at h1
           exact negFin_3_ne_zero h1)
        | (simp only [signedAxisPoint_AAxis_neg, signedAxisPoint_CAxis_neg,
             single_at_self_n3, Fin.add_zero] at h1
           exact negFin_3_ne_zero h1)
  | CAxis id =>
    cases axe with
    | AAxis ie =>
      -- d is C-axis, e is A-axis: `.2` at `id` forces `signVal sd = 0`, impossible.
      exfalso
      have h2 := hsum2 id
      cases sd <;> cases se <;>
        first
        | (simp only [signedAxisPoint_CAxis_pos, signedAxisPoint_AAxis_pos,
             single_at_self_n3, Fin.add_zero] at h2
           exact one_ne_zero_fin3 h2)
        | (simp only [signedAxisPoint_CAxis_pos, signedAxisPoint_AAxis_neg,
             single_at_self_n3, Fin.add_zero] at h2
           exact one_ne_zero_fin3 h2)
        | (simp only [signedAxisPoint_CAxis_neg, signedAxisPoint_AAxis_pos,
             single_at_self_n3, Fin.add_zero] at h2
           exact negFin_3_ne_zero h2)
        | (simp only [signedAxisPoint_CAxis_neg, signedAxisPoint_AAxis_neg,
             single_at_self_n3, Fin.add_zero] at h2
           exact negFin_3_ne_zero h2)
    | CAxis ie =>
      -- Both C-axis.  `.2` sum.  Block agreement, then opposite signs.
      have hid : id = ie := by
        by_cases hii : id = ie
        · exact hii
        · exfalso
          have h2 := hsum2 id
          cases sd <;> cases se <;>
            first
            | (simp only [signedAxisPoint_CAxis_pos, single_eq_ite, if_neg hii,
                 if_pos (rfl : id = id), Fin.add_zero] at h2
               exact one_ne_zero_fin3 h2)
            | (simp only [signedAxisPoint_CAxis_pos, signedAxisPoint_CAxis_neg, single_eq_ite,
                 if_neg hii, if_pos (rfl : id = id), Fin.add_zero] at h2
               exact one_ne_zero_fin3 h2)
            | (simp only [signedAxisPoint_CAxis_neg, signedAxisPoint_CAxis_pos, single_eq_ite,
                 if_neg hii, if_pos (rfl : id = id), Fin.add_zero] at h2
               exact negFin_3_ne_zero h2)
            | (simp only [signedAxisPoint_CAxis_neg, single_eq_ite, if_neg hii,
                 if_pos (rfl : id = id), Fin.add_zero] at h2
               exact negFin_3_ne_zero h2)
      subst hid
      have h2 := hsum2 id
      have hsign : se = (opposite ((sd, Axis.CAxis id) : SignedAxis k)).1 := by
        cases sd <;> cases se
        · exfalso
          simp only [signedAxisPoint_CAxis_pos, single_at_self_n3, one_add_one_3] at h2
          exact negFin_3_ne_zero h2
        · rfl
        · rfl
        · exfalso
          simp only [signedAxisPoint_CAxis_neg, single_at_self_n3, negFin_add_negFin_3] at h2
          exact one_ne_zero_fin3 h2
      show ((se, Axis.CAxis id) : SignedAxis k) = opposite ((sd, Axis.CAxis id) : SignedAxis k)
      cases sd <;> (rw [hsign]; rfl)

/-! ### TARGET 2 — common neighbour off the opposite pair (`n = 3`) -/

/-- **`common_neighbour_of_not_opposite` at `n = 3`** (cert-free).  For `d ≠ e`
and `e ≠ opposite d`, the diagonal point is a nonzero common torus neighbour of
`signedAxisPoint d` and `signedAxisPoint e`.  Trivial assembly from
`torusDiagonal_ne_torusZero_n3` and the two public diagonal-adjacency lemmas.
The `hde : d ≠ e` hypothesis is kept in the signature (architect spec) but
unused. -/
theorem common_neighbour_of_not_opposite_n3 {k : Nat} [NeZero k] {d e : SignedAxis k}
    (hde : d ≠ e) (hne : e ≠ opposite d) :
    ∃ w : Torus k 3, w ≠ torusZero k 3 ∧
      torusAdj (signedAxisPoint d) w ∧ torusAdj (signedAxisPoint e) w :=
  ⟨torusDiagonal d e, torusDiagonal_ne_torusZero_n3 hne,
    torusAdj_signedAxisPoint_torusDiagonal d e, torusAdj_signedAxisPoint_torusDiagonal' d e⟩

/-! ### TARGET 3 — opposite pair has only the origin as common neighbour (`n = 3`)

The route avoids any coordinate-splitting of the *conclusion*: a cheap step
classifier `step_force_n3` (whose conclusion is a pair of `Step` equalities, so
the goal carries no `if`s) pins `s` and `t`, after which the back-cancellation
fact `signedAxisPoint_oppStep_eq_origin` finishes.  This mirrors `N3Red`'s
`torus_two_step_eq_double` discharge style. -/

/-- **Opposite signed-axis points cancel (`n = 3`).**  Componentwise,
`signedAxisPoint d + signedAxisPoint (opposite d) = 0`: along the shared cell the
two `±1` displacements are negatives (`1 + negFin 3 = 0`), and every other cell is
`0 + 0`.  Four cases on `d`, each coordinate read off the explicit single-cell
`signedAxisPoint` values with a `j = i` split. -/
private theorem signedAxisPoint_add_opposite_n3 {k : Nat} [NeZero k] (d : SignedAxis k) (j : Fin k) :
    (signedAxisPoint d : Torus k 3).1 j + (signedAxisPoint (opposite d) : Torus k 3).1 j = (0 : Fin 3)
      ∧ (signedAxisPoint d : Torus k 3).2 j
          + (signedAxisPoint (opposite d) : Torus k 3).2 j = (0 : Fin 3) := by
  -- The cancelling cell sum `single i σ j + single i (-σ) j` is `σ + (-σ) = 0` at
  -- `j = i` and `0 + 0` off it; the other coordinate is identically `0 + 0`.
  have cancel : ∀ (i : Fin k) (a b : Fin 3), a + b = 0 →
      single (n := 3) i a j + single (n := 3) i b j = (0 : Fin 3) := by
    intro i a b hab
    by_cases hj : j = i
    · rw [hj, single_at_self_n3, single_at_self_n3]; exact hab
    · rw [single_eq_ite, single_eq_ite, if_neg hj, if_neg hj]; rfl
  rcases d with ⟨sd, axd⟩
  cases sd <;> cases axd <;> rename_i i
  · -- (pos, AAxis i): `.1` is the cancelling pair; `.2` is `0 + 0`.
    refine ⟨?_, ?_⟩
    · rw [signedAxisPoint_AAxis_pos, show opposite ((Sign.pos, Axis.AAxis i) : SignedAxis k)
            = (Sign.neg, Axis.AAxis i) from rfl, signedAxisPoint_AAxis_neg]
      exact cancel i 1 (negFin 3) one_add_negFin_3
    · rfl
  · -- (pos, CAxis i): `.1` is `0 + 0`; `.2` is the cancelling pair.
    refine ⟨?_, ?_⟩
    · rfl
    · rw [signedAxisPoint_CAxis_pos, show opposite ((Sign.pos, Axis.CAxis i) : SignedAxis k)
            = (Sign.neg, Axis.CAxis i) from rfl, signedAxisPoint_CAxis_neg]
      exact cancel i 1 (negFin 3) one_add_negFin_3
  · -- (neg, AAxis i): `.1` is the cancelling pair; `.2` is `0 + 0`.
    refine ⟨?_, ?_⟩
    · rw [signedAxisPoint_AAxis_neg, show opposite ((Sign.neg, Axis.AAxis i) : SignedAxis k)
            = (Sign.pos, Axis.AAxis i) from rfl, signedAxisPoint_AAxis_pos]
      exact cancel i (negFin 3) 1 negFin_add_one_3
    · rfl
  · -- (neg, CAxis i): `.1` is `0 + 0`; `.2` is the cancelling pair.
    refine ⟨?_, ?_⟩
    · rfl
    · rw [signedAxisPoint_CAxis_neg, show opposite ((Sign.neg, Axis.CAxis i) : SignedAxis k)
            = (Sign.pos, Axis.CAxis i) from rfl, signedAxisPoint_CAxis_pos]
      exact cancel i (negFin 3) 1 negFin_add_one_3

/-- **Back-cancellation (`n = 3`).**  Stepping from `signedAxisPoint d` along the
*opposite* signed axis returns to the origin.  This is `torusDiagonal d
(opposite d)` (by the definition of `torusDiagonal`), whose coordinates are the
componentwise sums handled by `signedAxisPoint_add_opposite_n3`. -/
private theorem signedAxisPoint_oppStep_eq_origin {k : Nat} [NeZero k] (d : SignedAxis k) :
    torusStep (signedAxisStep (opposite d)) (signedAxisPoint d : Torus k 3) = torusZero k 3 := by
  -- `torusStep (signedAxisStep (opposite d)) (signedAxisPoint d) = torusDiagonal d (opposite d)`.
  have hdiag : torusStep (signedAxisStep (opposite d)) (signedAxisPoint d : Torus k 3)
             = torusDiagonal d (opposite d) := rfl
  rw [hdiag]
  apply Prod.ext
  · funext j
    rw [(torusDiagonal_coord (n := 3) d (opposite d) j).1]
    exact (signedAxisPoint_add_opposite_n3 d j).1
  · funext j
    rw [(torusDiagonal_coord (n := 3) d (opposite d) j).2]
    exact (signedAxisPoint_add_opposite_n3 d j).2

-- The classifier below is a 64-leaf (4×4×4) case split; like `N3Red`'s analogous
-- `torus_two_step_eq_double` it runs past the default heartbeat budget.  The
-- `signedAxisPoint` / `signedAxisPoint (opposite ·)` rewrites make each leaf
-- heavier than the pure-`evalStep` `N3Red` core, so the local budget is larger.
set_option maxHeartbeats 2000000 in
/-- **Private step classifier (`n = 3`).**  If the single-steps `s` from
`signedAxisPoint d` and `t` from `signedAxisPoint (opposite d)` land on the same
torus point, then `s` is the opposite-axis step and `t` is the `d`-axis step.

Finite `4 × 4 × 4` case split on `d`, `s`, `t`.  Instantiating the per-coordinate
equations at the three block indices `i` (the `d`-block), `js`, `jt` and reducing
to single-cell `if` forms pins both steps; the *conclusion* is a pair of `Step`
equalities, so no goal-`if` splitting is needed (cf. `N3Red.torus_two_step_eq_double`). -/
private theorem step_force_n3 {k : Nat} [NeZero k] (d : SignedAxis k) (s t : Step k)
    (h : torusStep s (signedAxisPoint d : Torus k 3)
       = torusStep t (signedAxisPoint (opposite d) : Torus k 3)) :
    s = signedAxisStep (opposite d) ∧ t = signedAxisStep d := by
  -- Per-coordinate `.a` / `.c` equations from `h`.
  have ha_full : ∀ j,
      (signedAxisPoint d : Torus k 3).1 j + (evalStep s : X k 3).a j
        = (signedAxisPoint (opposite d) : Torus k 3).1 j + (evalStep t : X k 3).a j :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hc_full : ∀ j,
      (signedAxisPoint d : Torus k 3).2 j + (evalStep s : X k 3).c j
        = (signedAxisPoint (opposite d) : Torus k 3).2 j + (evalStep t : X k 3).c j :=
    fun j => congrFun (congrArg Prod.snd h) j
  rcases d with ⟨sd, axd⟩
  cases sd <;> cases axd <;> cases s <;> cases t <;>
    (rename_i i js jt
     have Ei := ha_full i; have Es := ha_full js; have Et := ha_full jt
     have Fi := hc_full i; have Fs := hc_full js; have Ft := hc_full jt
     clear ha_full hc_full h
     simp only [opposite, signedAxisStep, signedAxisPoint_AAxis_pos, signedAxisPoint_AAxis_neg,
       signedAxisPoint_CAxis_pos, signedAxisPoint_CAxis_neg,
       signedAxisPoint_opposite_AAxis_pos, signedAxisPoint_opposite_AAxis_neg,
       signedAxisPoint_opposite_CAxis_pos, signedAxisPoint_opposite_CAxis_neg,
       evalStep_Ap_a, evalStep_Am_a, evalStep_Cp_a, evalStep_Cm_a,
       evalStep_Ap_c, evalStep_Am_c, evalStep_Cp_c, evalStep_Cm_c,
       single_eq_ite, negFin_3_eq_two] at Ei Es Et Fi Fs Ft
     repeat' first
       | split at Ei | split at Es | split at Et
       | split at Fi | split at Fs | split at Ft
     all_goals (subst_vars <;>
       first
       | exact ⟨rfl, rfl⟩
       | contradiction
       | exact absurd Ei (by decide) | exact absurd Es (by decide)
       | exact absurd Et (by decide)
       | exact absurd Fi (by decide) | exact absurd Fs (by decide)
       | exact absurd Ft (by decide)
       | exact absurd Ei.symm (by decide) | exact absurd Es.symm (by decide)
       | exact absurd Et.symm (by decide)
       | exact absurd Fi.symm (by decide) | exact absurd Fs.symm (by decide)
       | exact absurd Ft.symm (by decide)))

/-- **`opposite_common_neighbour_is_origin` at `n = 3`** (cert-free).  If `w` is a
common torus neighbour of `signedAxisPoint d` and `signedAxisPoint (opposite d)`,
then `w` is the origin.  The step classifier `step_force_n3` pins `s` to the
opposite-axis step, and `signedAxisPoint_oppStep_eq_origin` then lands `w` on the
origin. -/
theorem opposite_common_neighbour_is_origin_n3 {k : Nat} [NeZero k] (d : SignedAxis k)
    {w : Torus k 3}
    (hwd : torusAdj (signedAxisPoint d) w)
    (hwod : torusAdj (signedAxisPoint (opposite d)) w) :
    w = torusZero k 3 := by
  obtain ⟨s, hs⟩ := hwd
  obtain ⟨t, ht⟩ := hwod
  -- `hs : w = torusStep s (signedAxisPoint d)`, `ht : w = torusStep t (signedAxisPoint (opposite d))`.
  have hst : torusStep s (signedAxisPoint d : Torus k 3)
           = torusStep t (signedAxisPoint (opposite d) : Torus k 3) := by
    rw [← hs, ← ht]
  -- Pin `s` to the opposite-axis step, then back-cancel to the origin.
  have hs_eq : s = signedAxisStep (opposite d) := (step_force_n3 d s t hst).1
  rw [hs, hs_eq]
  exact signedAxisPoint_oppStep_eq_origin d

/-! ### TARGET 4 — the n = 3 opposite-pair characterization (packet N3-5b-1) -/

/-- **`oppositeAtOrigin_iff` at `n = 3`** (cert-free).  For two signed axes `d`
and `e`, the graph-local property `oppositeAtOrigin (signedAxisPoint d)
(signedAxisPoint e)` is equivalent to `e = opposite d`.  This is the `n = 3`
analogue of `TorusRigidity.oppositeAtOrigin_iff`; it carries no `5 ≤ n`
hypothesis, assembling the `_n3` geometry lemmas of this file together with
`signedAxisPoint_inj_n3`. -/
theorem oppositeAtOrigin_iff_n3 {k : Nat} [NeZero k] (d e : SignedAxis k) :
    oppositeAtOrigin (signedAxisPoint d : Torus k 3) (signedAxisPoint e) ↔ e = opposite d := by
  constructor
  · -- Forward: oppositeAtOrigin (signedAxisPoint d) (signedAxisPoint e) → e = opposite d.
    rintro ⟨hud, hvd, hne, hcomm⟩
    by_cases hde : d = e
    · -- d = e: signedAxisPoint d = signedAxisPoint e, contradicts hne.
      exfalso
      apply hne
      rw [hde]
    · -- d ≠ e.
      by_cases heop : e = opposite d
      · exact heop
      · -- d ≠ e ∧ e ≠ opposite d: use common_neighbour_of_not_opposite_n3.
        exfalso
        obtain ⟨w, hw_ne, hw_d, hw_e⟩ := common_neighbour_of_not_opposite_n3 hde heop
        exact hw_ne (hcomm w hw_d hw_e)
  · -- Reverse: e = opposite d → 4-conjunct.
    intro heop
    subst heop
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- torusAdj (torusZero k 3) (signedAxisPoint d): witness signedAxisStep d.
      exact ⟨signedAxisStep d, rfl⟩
    · -- torusAdj (torusZero k 3) (signedAxisPoint (opposite d)): witness signedAxisStep (opposite d).
      exact ⟨signedAxisStep (opposite d), rfl⟩
    · -- signedAxisPoint d ≠ signedAxisPoint (opposite d).
      intro h
      have hdo : d = opposite d := signedAxisPoint_inj_n3 h
      -- d = opposite d means d.1 = (opposite d).1, but (opposite d).1 = oppSign d.1, distinct.
      rcases d with ⟨sd, axd⟩
      cases sd with
      | pos =>
        have := congrArg Prod.fst hdo
        cases this
      | neg =>
        have := congrArg Prod.fst hdo
        cases this
    · -- ∀ w, torusAdj (signedAxisPoint d) w → torusAdj (signedAxisPoint (opposite d)) w → w = torusZero.
      intro w hwd hwod
      exact opposite_common_neighbour_is_origin_n3 d hwd hwod

end Extraspecial
