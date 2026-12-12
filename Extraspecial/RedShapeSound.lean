import Extraspecial.RedShapeCert
import Extraspecial.RedLargeTransfer

/-!
# Extraspecial.RedShapeSound — shape→actual interpretation infrastructure

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `k`, `m`
(no `native_decide`, no `sorry`/`admit`/`axiom`).

This packet supplies the *interpretation* infrastructure that bridges the
abstract `ShapeLabel := Fin 8` model (`Extraspecial/RedShapeCert.lean`) to the
actual rank-`k` integer cover `H k` / black-step language `Step k`:

* `activeRank k := min k 8`: the number of shape labels that map to real blocks;
* `ShapeStep.Active m s`, `ShapeWord.Active m w`: a step / word uses only the
  first `m` labels (active labels);
* `ShapeEnv k m`: an active-label-to-block injection `Fin m ↪ Fin k`
  (`toIndex` plus an `injective` field);
* `ShapeEnv.toIndex8`: extend `toIndex` to all of `Fin 8`, sending inactive
  labels to a default block (when `m = 0`, the default `⟨0, _⟩` via `NeZero k`);
* `ShapeEnv.interpStep`, `ShapeEnv.interpWord`: interpret a shape step / shape
  word as an `Option (Step k)` / `Option (Word k)` — `some _` on active inputs,
  `none` on inactive;
* `ShapeEnv.interpNF`: interpret a shape normal form `ShapeNF` as an `H k` via
  a coord-by-coord sum: the `a`-coord at `j : Fin k` is the sum over
  `i : Fin 8` of `x.a i` restricted to those `i` with `env.toIndex8 i = j`;
* `ShapeEnv.interpNF_shapeZ` / `ShapeEnv.interpNF_shapeZinv`: the central
  generators interpret to `H.Z k` / `H.inv (H.Z k)`;
* `ShapeEnv.interpStep_correspondence`: step-level interpretation matches
  `H.evalStep` on the active branch;
* `ShapeEnv.interpWord_evalCorrespondence`: word-level interpretation matches
  `H.evalWord` on active words, by induction (no general `interpNF_mul`
  required — the value-extraction lemma `interpNF_active_value` lets the
  inductive step proceed without a separate multiplicativity lemma).

The interpretation map is not multiplicative on arbitrary shape NFs (two
distinct inactive labels collapse onto the same default block, mixing
supports), but on *active-supported* shape NFs the value-extraction lemma
`interpNF_active_value` (`interpNF env x .a (env.toIndex ⟨i.val, h⟩) = x.a i`,
analogously for `c`) gives a clean correspondence for the inductive step.
-/

namespace Extraspecial

/-! ## Part A — active rank and active-step / active-word predicates -/

/-- Number of shape labels that map to real `Fin k` blocks under any
`ShapeEnv k m`; intended `m = activeRank k`. -/
def activeRank (k : Nat) : Nat := Nat.min k 8

/-- A shape step uses an *active* shape label (one of the first `m` labels). -/
def ShapeStep.Active (m : Nat) (s : ShapeStep) : Prop :=
  match s with
  | .Ap i | .Am i | .Cp i | .Cm i => i.val < m

/-- All steps in a shape word are active. -/
def ShapeWord.Active (m : Nat) (w : ShapeWord) : Prop :=
  ∀ s ∈ w, ShapeStep.Active m s

/-! ## Part B — `ShapeEnv`: an active-label-to-block injection -/

/-- An *active-label environment* for active-count `m` into block count `k`:
an injection `Fin m ↪ Fin k` from active shape labels to real `Fin k` blocks. -/
structure ShapeEnv (k m : Nat) [NeZero k] where
  toIndex : Fin m → Fin k
  injective : ∀ i j, toIndex i = toIndex j → i = j

/-- Extend `toIndex` to all of `Fin 8`: an active label `i` (with `i.val < m`)
maps to `env.toIndex ⟨i.val, h⟩`; an inactive label maps to a default block.
When `m ≥ 1` the default is `env.toIndex ⟨0, _⟩`; when `m = 0` it is
`⟨0, NeZero.pos⟩` via the `NeZero k` instance. -/
def ShapeEnv.toIndex8 {k m : Nat} [NeZero k] (env : ShapeEnv k m)
    (i : ShapeLabel) : Fin k :=
  if h : i.val < m then env.toIndex ⟨i.val, h⟩ else
    if hm : 0 < m then env.toIndex ⟨0, hm⟩ else
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩

/-- For an active label `i.val < m`, `toIndex8` reduces to `env.toIndex`. -/
theorem ShapeEnv.toIndex8_active {k m : Nat} [NeZero k] (env : ShapeEnv k m)
    {i : ShapeLabel} (h : i.val < m) :
    env.toIndex8 i = env.toIndex ⟨i.val, h⟩ := by
  show (if hh : i.val < m then env.toIndex ⟨i.val, hh⟩ else _)
      = env.toIndex ⟨i.val, h⟩
  rw [dif_pos h]

/-! ## Part C — step / word interpretation (`Option`-valued) -/

/-- Interpret a shape step under `env`: returns `some t` for active steps,
`none` for inactive (out-of-range) steps. -/
def ShapeEnv.interpStep {k m : Nat} [NeZero k] (env : ShapeEnv k m)
    (s : ShapeStep) : Option (Step k) :=
  match s with
  | .Ap i => if h : i.val < m then some (.Ap (env.toIndex ⟨i.val, h⟩)) else none
  | .Am i => if h : i.val < m then some (.Am (env.toIndex ⟨i.val, h⟩)) else none
  | .Cp i => if h : i.val < m then some (.Cp (env.toIndex ⟨i.val, h⟩)) else none
  | .Cm i => if h : i.val < m then some (.Cm (env.toIndex ⟨i.val, h⟩)) else none

/-- An active step interprets to `some _`. -/
theorem ShapeEnv.interpStep_some_of_active {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {s : ShapeStep} (h : ShapeStep.Active m s) :
    ∃ t : Step k, env.interpStep s = some t := by
  cases s with
  | Ap i =>
    have hh : i.val < m := h
    refine ⟨Step.Ap (env.toIndex ⟨i.val, hh⟩), ?_⟩
    show (if hi : i.val < m then some (Step.Ap (env.toIndex ⟨i.val, hi⟩)) else none)
        = some (Step.Ap (env.toIndex ⟨i.val, hh⟩))
    rw [dif_pos hh]
  | Am i =>
    have hh : i.val < m := h
    refine ⟨Step.Am (env.toIndex ⟨i.val, hh⟩), ?_⟩
    show (if hi : i.val < m then some (Step.Am (env.toIndex ⟨i.val, hi⟩)) else none)
        = some (Step.Am (env.toIndex ⟨i.val, hh⟩))
    rw [dif_pos hh]
  | Cp i =>
    have hh : i.val < m := h
    refine ⟨Step.Cp (env.toIndex ⟨i.val, hh⟩), ?_⟩
    show (if hi : i.val < m then some (Step.Cp (env.toIndex ⟨i.val, hi⟩)) else none)
        = some (Step.Cp (env.toIndex ⟨i.val, hh⟩))
    rw [dif_pos hh]
  | Cm i =>
    have hh : i.val < m := h
    refine ⟨Step.Cm (env.toIndex ⟨i.val, hh⟩), ?_⟩
    show (if hi : i.val < m then some (Step.Cm (env.toIndex ⟨i.val, hi⟩)) else none)
        = some (Step.Cm (env.toIndex ⟨i.val, hh⟩))
    rw [dif_pos hh]

/-- Interpret a shape word under `env`: each step interprets; `none` propagates. -/
def ShapeEnv.interpWord {k m : Nat} [NeZero k] (env : ShapeEnv k m) :
    ShapeWord → Option (Word k)
  | [] => some []
  | s :: ss =>
    match env.interpStep s with
    | none => none
    | some t => (env.interpWord ss).map (fun rest => t :: rest)

/-- An active word interprets to `some _` with the same length. -/
theorem ShapeEnv.interpWord_some_of_active {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {w : ShapeWord} (h : ShapeWord.Active m w) :
    ∃ v : Word k, env.interpWord w = some v ∧ v.length = w.length := by
  induction w with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons s ss ih =>
    have hs : ShapeStep.Active m s := h s (List.mem_cons_self)
    have hss : ShapeWord.Active m ss := fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨t, ht⟩ := env.interpStep_some_of_active hs
    obtain ⟨v', hv', hlen'⟩ := ih hss
    refine ⟨t :: v', ?_, ?_⟩
    · show (match env.interpStep s with
              | none => none
              | some t' => (env.interpWord ss).map (fun rest => t' :: rest))
            = some (t :: v')
      rw [ht, hv']
      rfl
    · show (t :: v').length = (s :: ss).length
      simp [List.length_cons, hlen']

/-! ## Part D — interpretation of `ShapeNF` -/

/-- Interpret a shape normal form under `env` as an element of the cover `H k`:
the `a`/`c` coordinates push through `env.toIndex8` (each `j : Fin k` collects
the sum of `x.a` / `x.c` over the labels `i : Fin 8` with `env.toIndex8 i = j`);
the central coordinate `z` passes through. -/
def ShapeEnv.interpNF {k m : Nat} [NeZero k] (env : ShapeEnv k m)
    (x : ShapeNF) : H k :=
  ⟨fun j => sumFinInt 8 (fun i => if env.toIndex8 i = j then x.a i else 0),
   fun j => sumFinInt 8 (fun i => if env.toIndex8 i = j then x.c i else 0),
   x.z⟩

/-- The (always-zero) `a`/`c`-coord sum is zero. -/
private theorem interpNF_zero_sum {k m : Nat} [NeZero k] (env : ShapeEnv k m)
    (j : Fin k) :
    sumFinInt 8 (fun i => if env.toIndex8 i = j then (0 : Int) else 0) = 0 := by
  apply sumFinInt_eq_zero
  intro i
  by_cases h : env.toIndex8 i = j
  · rw [if_pos h]
  · rw [if_neg h]

/-- `interpNF` sends the identity shape NF to `(1 : H k)`. -/
theorem ShapeEnv.interpNF_one {k m : Nat} [NeZero k] (env : ShapeEnv k m) :
    env.interpNF ShapeNF.one = (1 : H k) := by
  show env.interpNF ShapeNF.one = H.one k
  apply H.ext
  · funext j; exact interpNF_zero_sum env j
  · funext j; exact interpNF_zero_sum env j
  · rfl

/-- `interpNF` sends `shapeZ` (the central generator) to `H.Z k`. -/
theorem ShapeEnv.interpNF_shapeZ {k m : Nat} [NeZero k] (env : ShapeEnv k m) :
    env.interpNF shapeZ = H.Z k := by
  apply H.ext
  · funext j; exact interpNF_zero_sum env j
  · funext j; exact interpNF_zero_sum env j
  · rfl

/-- `interpNF` sends `shapeZinv` to the cover inverse `H.inv (H.Z k)`. -/
theorem ShapeEnv.interpNF_shapeZinv {k m : Nat} [NeZero k] (env : ShapeEnv k m) :
    env.interpNF shapeZinv = H.inv (H.Z k) := by
  rw [H.inv_Z]
  apply H.ext
  · funext j; exact interpNF_zero_sum env j
  · funext j; exact interpNF_zero_sum env j
  · rfl

/-! ## Part E — `shapeSingle` sum, step-level correspondence -/

/-- A sum over Fin 8 of `1{P ℓ} * shapeSingle i v ℓ` collapses to `1{P i} * v`. -/
theorem sumFinInt_shapeSingle_if {i : ShapeLabel} (v : Int)
    (P : ShapeLabel → Prop) [DecidablePred P] :
    sumFinInt 8 (fun ℓ => if P ℓ then shapeSingle i v ℓ else 0)
      = if P i then v else 0 := by
  have h : (fun ℓ => if P ℓ then shapeSingle i v ℓ else 0)
      = singleI i (if P i then v else 0) := by
    funext ℓ
    show (if P ℓ then (if ℓ = i then v else 0) else (0 : Int))
        = (if ℓ = i then (if P i then v else 0) else 0)
    by_cases hℓ : ℓ = i
    · -- ℓ = i: by_cases on P i (and P ℓ via hℓ).
      subst hℓ
      -- After subst: i is replaced with ℓ everywhere.  Goal becomes
      -- (if P ℓ then (if ℓ = ℓ then v else 0) else 0) = (if ℓ = ℓ then (if P ℓ then v else 0) else 0)
      rw [if_pos (rfl : ℓ = ℓ), if_pos (rfl : ℓ = ℓ)]
    · -- ℓ ≠ i: shapeSingle i v ℓ = 0 (inner if = false).
      rw [if_neg hℓ, if_neg hℓ]
      by_cases hP : P ℓ
      · rw [if_pos hP]
      · rw [if_neg hP]
  rw [h, sumFinInt_singleI]

/-- Step-level correspondence: `env.interpStep s = some t →
env.interpNF (ShapeStep.eval s) = H.evalStep t`. -/
theorem ShapeEnv.interpStep_correspondence {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {s : ShapeStep} {t : Step k}
    (h : env.interpStep s = some t) :
    env.interpNF (ShapeStep.eval s) = H.evalStep t := by
  cases s with
  | Ap i =>
    -- Case-split on `i.val < m`; the inactive branch makes `interpStep` `none`,
    -- contradicting `some t`.
    rcases Nat.lt_or_ge i.val m with hpos | hneg
    · -- Active case: extract t = Step.Ap (env.toIndex ⟨i.val, hpos⟩).
      have hsome : env.interpStep (ShapeStep.Ap i)
          = some (Step.Ap (env.toIndex ⟨i.val, hpos⟩)) := by
        show (if h : i.val < m then some (Step.Ap (env.toIndex ⟨i.val, h⟩)) else none)
            = some (Step.Ap (env.toIndex ⟨i.val, hpos⟩))
        rw [dif_pos hpos]
      have ht : t = Step.Ap (env.toIndex ⟨i.val, hpos⟩) := by
        rw [hsome] at h
        exact (Option.some.inj h).symm
      subst ht
      show env.interpNF (ShapeStep.eval (ShapeStep.Ap i)) = H.A (env.toIndex ⟨i.val, hpos⟩)
      apply H.ext
      · funext j
        show sumFinInt 8 (fun ℓ => if env.toIndex8 ℓ = j then shapeSingle i 1 ℓ else 0)
            = singleI (env.toIndex ⟨i.val, hpos⟩) 1 j
        rw [sumFinInt_shapeSingle_if (i := i) (v := 1) (P := fun ℓ => env.toIndex8 ℓ = j)]
        show (if env.toIndex8 i = j then (1 : Int) else 0)
            = (if j = env.toIndex ⟨i.val, hpos⟩ then 1 else 0)
        rw [env.toIndex8_active hpos]
        by_cases hj : env.toIndex ⟨i.val, hpos⟩ = j
        · rw [if_pos hj, if_pos hj.symm]
        · rw [if_neg hj, if_neg (fun heq => hj heq.symm)]
      · funext j
        show sumFinInt 8 (fun ℓ => if env.toIndex8 ℓ = j then (0 : Int) else 0) = 0
        exact interpNF_zero_sum env j
      · rfl
    · -- Inactive case: interpStep is none, contradicting some.
      exfalso
      have habs : ¬ i.val < m := Nat.not_lt_of_ge hneg
      have hnone : env.interpStep (ShapeStep.Ap i) = none := by
        show (if h : i.val < m then some (Step.Ap (env.toIndex ⟨i.val, h⟩)) else none)
            = none
        rw [dif_neg habs]
      rw [hnone] at h
      exact (nomatch h)
  | Am i =>
    rcases Nat.lt_or_ge i.val m with hpos | hneg
    · have hsome : env.interpStep (ShapeStep.Am i)
          = some (Step.Am (env.toIndex ⟨i.val, hpos⟩)) := by
        show (if h : i.val < m then some (Step.Am (env.toIndex ⟨i.val, h⟩)) else none)
            = some (Step.Am (env.toIndex ⟨i.val, hpos⟩))
        rw [dif_pos hpos]
      have ht : t = Step.Am (env.toIndex ⟨i.val, hpos⟩) := by
        rw [hsome] at h
        exact (Option.some.inj h).symm
      subst ht
      show env.interpNF (ShapeStep.eval (ShapeStep.Am i)) = H.inv (H.A (env.toIndex ⟨i.val, hpos⟩))
      rw [H.inv_A]
      apply H.ext
      · funext j
        show sumFinInt 8 (fun ℓ => if env.toIndex8 ℓ = j then shapeSingle i (-1) ℓ else 0)
            = - singleI (env.toIndex ⟨i.val, hpos⟩) 1 j
        rw [sumFinInt_shapeSingle_if (i := i) (v := -1) (P := fun ℓ => env.toIndex8 ℓ = j)]
        show (if env.toIndex8 i = j then (-1 : Int) else 0)
            = - (if j = env.toIndex ⟨i.val, hpos⟩ then (1 : Int) else 0)
        rw [env.toIndex8_active hpos]
        by_cases hj : env.toIndex ⟨i.val, hpos⟩ = j
        · rw [if_pos hj, if_pos hj.symm]
        · rw [if_neg hj, if_neg (fun heq => hj heq.symm)]
          omega
      · funext j
        show sumFinInt 8 (fun ℓ => if env.toIndex8 ℓ = j then (0 : Int) else 0) = 0
        exact interpNF_zero_sum env j
      · rfl
    · exfalso
      have habs : ¬ i.val < m := Nat.not_lt_of_ge hneg
      have hnone : env.interpStep (ShapeStep.Am i) = none := by
        show (if h : i.val < m then some (Step.Am (env.toIndex ⟨i.val, h⟩)) else none)
            = none
        rw [dif_neg habs]
      rw [hnone] at h
      exact (nomatch h)
  | Cp i =>
    rcases Nat.lt_or_ge i.val m with hpos | hneg
    · have hsome : env.interpStep (ShapeStep.Cp i)
          = some (Step.Cp (env.toIndex ⟨i.val, hpos⟩)) := by
        show (if h : i.val < m then some (Step.Cp (env.toIndex ⟨i.val, h⟩)) else none)
            = some (Step.Cp (env.toIndex ⟨i.val, hpos⟩))
        rw [dif_pos hpos]
      have ht : t = Step.Cp (env.toIndex ⟨i.val, hpos⟩) := by
        rw [hsome] at h
        exact (Option.some.inj h).symm
      subst ht
      show env.interpNF (ShapeStep.eval (ShapeStep.Cp i)) = H.C (env.toIndex ⟨i.val, hpos⟩)
      apply H.ext
      · funext j
        show sumFinInt 8 (fun ℓ => if env.toIndex8 ℓ = j then (0 : Int) else 0) = 0
        exact interpNF_zero_sum env j
      · funext j
        show sumFinInt 8 (fun ℓ => if env.toIndex8 ℓ = j then shapeSingle i 1 ℓ else 0)
            = singleI (env.toIndex ⟨i.val, hpos⟩) 1 j
        rw [sumFinInt_shapeSingle_if (i := i) (v := 1) (P := fun ℓ => env.toIndex8 ℓ = j)]
        show (if env.toIndex8 i = j then (1 : Int) else 0)
            = (if j = env.toIndex ⟨i.val, hpos⟩ then 1 else 0)
        rw [env.toIndex8_active hpos]
        by_cases hj : env.toIndex ⟨i.val, hpos⟩ = j
        · rw [if_pos hj, if_pos hj.symm]
        · rw [if_neg hj, if_neg (fun heq => hj heq.symm)]
      · rfl
    · exfalso
      have habs : ¬ i.val < m := Nat.not_lt_of_ge hneg
      have hnone : env.interpStep (ShapeStep.Cp i) = none := by
        show (if h : i.val < m then some (Step.Cp (env.toIndex ⟨i.val, h⟩)) else none)
            = none
        rw [dif_neg habs]
      rw [hnone] at h
      exact (nomatch h)
  | Cm i =>
    rcases Nat.lt_or_ge i.val m with hpos | hneg
    · have hsome : env.interpStep (ShapeStep.Cm i)
          = some (Step.Cm (env.toIndex ⟨i.val, hpos⟩)) := by
        show (if h : i.val < m then some (Step.Cm (env.toIndex ⟨i.val, h⟩)) else none)
            = some (Step.Cm (env.toIndex ⟨i.val, hpos⟩))
        rw [dif_pos hpos]
      have ht : t = Step.Cm (env.toIndex ⟨i.val, hpos⟩) := by
        rw [hsome] at h
        exact (Option.some.inj h).symm
      subst ht
      show env.interpNF (ShapeStep.eval (ShapeStep.Cm i)) = H.inv (H.C (env.toIndex ⟨i.val, hpos⟩))
      rw [H.inv_C]
      apply H.ext
      · funext j
        show sumFinInt 8 (fun ℓ => if env.toIndex8 ℓ = j then (0 : Int) else 0) = 0
        exact interpNF_zero_sum env j
      · funext j
        show sumFinInt 8 (fun ℓ => if env.toIndex8 ℓ = j then shapeSingle i (-1) ℓ else 0)
            = - singleI (env.toIndex ⟨i.val, hpos⟩) 1 j
        rw [sumFinInt_shapeSingle_if (i := i) (v := -1) (P := fun ℓ => env.toIndex8 ℓ = j)]
        show (if env.toIndex8 i = j then (-1 : Int) else 0)
            = - (if j = env.toIndex ⟨i.val, hpos⟩ then (1 : Int) else 0)
        rw [env.toIndex8_active hpos]
        by_cases hj : env.toIndex ⟨i.val, hpos⟩ = j
        · rw [if_pos hj, if_pos hj.symm]
        · rw [if_neg hj, if_neg (fun heq => hj heq.symm)]
          omega
      · rfl
    · exfalso
      have habs : ¬ i.val < m := Nat.not_lt_of_ge hneg
      have hnone : env.interpStep (ShapeStep.Cm i) = none := by
        show (if h : i.val < m then some (Step.Cm (env.toIndex ⟨i.val, h⟩)) else none)
            = none
        rw [dif_neg habs]
      rw [hnone] at h
      exact (nomatch h)

/-! ## Part F — active support + value extraction -/

/-- `x` is *active-supported* iff `a`/`c` coords vanish on every inactive label. -/
def ShapeNF.activeSupport (m : Nat) (x : ShapeNF) : Prop :=
  ∀ i : ShapeLabel, m ≤ i.val → x.a i = 0 ∧ x.c i = 0

/-- `ShapeNF.one` is active-supported. -/
theorem ShapeNF.activeSupport_one (m : Nat) :
    ShapeNF.activeSupport m ShapeNF.one := by
  intro i _; exact ⟨rfl, rfl⟩

/-- The eval of an active shape step is active-supported. -/
theorem ShapeStep.eval_activeSupport {m : Nat} {s : ShapeStep}
    (h : ShapeStep.Active m s) : (ShapeStep.eval s).activeSupport m := by
  intro j hj
  cases s with
  | Ap i =>
    refine ⟨?_, rfl⟩
    show shapeSingle i 1 j = 0
    have hne : j ≠ i := by
      intro heq; subst heq
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hj)
    show (if j = i then (1 : Int) else 0) = 0
    rw [if_neg hne]
  | Am i =>
    refine ⟨?_, rfl⟩
    show shapeSingle i (-1) j = 0
    have hne : j ≠ i := by
      intro heq; subst heq
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hj)
    show (if j = i then (-1 : Int) else 0) = 0
    rw [if_neg hne]
  | Cp i =>
    refine ⟨rfl, ?_⟩
    show shapeSingle i 1 j = 0
    have hne : j ≠ i := by
      intro heq; subst heq
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hj)
    show (if j = i then (1 : Int) else 0) = 0
    rw [if_neg hne]
  | Cm i =>
    refine ⟨rfl, ?_⟩
    show shapeSingle i (-1) j = 0
    have hne : j ≠ i := by
      intro heq; subst heq
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hj)
    show (if j = i then (-1 : Int) else 0) = 0
    rw [if_neg hne]

/-- `ShapeNF.mul` preserves active support. -/
theorem ShapeNF.activeSupport_mul {m : Nat} {x y : ShapeNF}
    (hx : x.activeSupport m) (hy : y.activeSupport m) :
    (ShapeNF.mul x y).activeSupport m := by
  intro i hi
  obtain ⟨hxa, hxc⟩ := hx i hi
  obtain ⟨hya, hyc⟩ := hy i hi
  refine ⟨?_, ?_⟩
  · show x.a i + y.a i = 0; rw [hxa, hya]; rfl
  · show x.c i + y.c i = 0; rw [hxc, hyc]; rfl

/-- The eval of an active shape word is active-supported. -/
theorem ShapeWord.eval_activeSupport {m : Nat} {w : ShapeWord}
    (h : ShapeWord.Active m w) : (ShapeWord.eval w).activeSupport m := by
  induction w with
  | nil =>
    show (ShapeWord.eval ([] : ShapeWord)).activeSupport m
    exact ShapeNF.activeSupport_one m
  | cons s ss ih =>
    have hs : ShapeStep.Active m s := h s (List.mem_cons_self)
    have hss : ShapeWord.Active m ss := fun t ht => h t (List.mem_cons_of_mem _ ht)
    show (ShapeNF.mul (ShapeStep.eval s) (ShapeWord.eval ss)).activeSupport m
    exact ShapeNF.activeSupport_mul (ShapeStep.eval_activeSupport hs) (ih hss)

/-- **Value extraction.**  For an active-supported `x` and an active label
`i₀ : Fin 8` (with `i₀.val < m`), the `a`-coord of `interpNF env x` at
`env.toIndex ⟨i₀.val, h⟩` is exactly `x.a i₀`.

The proof: each summand `if env.toIndex8 i = j₀ then x.a i else 0` is nonzero
only when (a) `i.val < m` (active — otherwise `x.a i = 0` by active support)
AND (b) `env.toIndex ⟨i.val, _⟩ = env.toIndex ⟨i₀.val, _⟩` (otherwise the
indicator is false), which by `env.injective` forces `i = i₀`. -/
theorem ShapeEnv.interpNF_active_value_a {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {x : ShapeNF} (hx : x.activeSupport m)
    {i₀ : ShapeLabel} (h₀ : i₀.val < m) :
    (env.interpNF x).a (env.toIndex ⟨i₀.val, h₀⟩) = x.a i₀ := by
  -- Rewrite the summand: for active i, indicator becomes
  -- `[env.toIndex ⟨i.val, hi⟩ = env.toIndex ⟨i₀.val, h₀⟩]`.
  -- By injectivity that's `[⟨i.val, hi⟩ = ⟨i₀.val, h₀⟩]` = `[i.val = i₀.val]`
  -- = `[i = i₀]` (since equality of Fin 8 is by .val).
  -- For inactive i, x.a i = 0 by active support.
  show sumFinInt 8
        (fun i => if env.toIndex8 i = env.toIndex ⟨i₀.val, h₀⟩ then x.a i else 0)
      = x.a i₀
  -- Rewrite into singleI form.
  have hrw : (fun i : ShapeLabel =>
                if env.toIndex8 i = env.toIndex ⟨i₀.val, h₀⟩ then x.a i else 0)
      = singleI i₀ (x.a i₀) := by
    funext i
    show (if env.toIndex8 i = env.toIndex ⟨i₀.val, h₀⟩ then x.a i else 0)
        = (if i = i₀ then x.a i₀ else 0)
    by_cases hi : i.val < m
    · -- Active i: collapse indicator via injectivity.
      rw [env.toIndex8_active hi]
      by_cases heq : i = i₀
      · -- i = i₀: both branches true, value x.a i₀.
        subst heq
        rw [if_pos rfl, if_pos rfl]
      · -- i ≠ i₀: both branches false.
        have hne : env.toIndex ⟨i.val, hi⟩ ≠ env.toIndex ⟨i₀.val, h₀⟩ := by
          intro habs
          have : (⟨i.val, hi⟩ : Fin m) = ⟨i₀.val, h₀⟩ := env.injective _ _ habs
          have hval : i.val = i₀.val := by
            have := congrArg Fin.val this; exact this
          exact heq (Fin.ext hval)
        rw [if_neg hne, if_neg heq]
    · -- Inactive i: x.a i = 0 by active support, and i ≠ i₀ (since i₀ active).
      have hxa : x.a i = 0 := (hx i (Nat.le_of_not_lt hi)).1
      have hne : i ≠ i₀ := by
        intro heq; subst heq; exact hi h₀
      rw [if_neg hne]
      by_cases hp : env.toIndex8 i = env.toIndex ⟨i₀.val, h₀⟩
      · rw [if_pos hp, hxa]
      · rw [if_neg hp]
  rw [hrw, sumFinInt_singleI]

/-- Value extraction for the `c`-coord. -/
theorem ShapeEnv.interpNF_active_value_c {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {x : ShapeNF} (hx : x.activeSupport m)
    {i₀ : ShapeLabel} (h₀ : i₀.val < m) :
    (env.interpNF x).c (env.toIndex ⟨i₀.val, h₀⟩) = x.c i₀ := by
  show sumFinInt 8
        (fun i => if env.toIndex8 i = env.toIndex ⟨i₀.val, h₀⟩ then x.c i else 0)
      = x.c i₀
  have hrw : (fun i : ShapeLabel =>
                if env.toIndex8 i = env.toIndex ⟨i₀.val, h₀⟩ then x.c i else 0)
      = singleI i₀ (x.c i₀) := by
    funext i
    show (if env.toIndex8 i = env.toIndex ⟨i₀.val, h₀⟩ then x.c i else 0)
        = (if i = i₀ then x.c i₀ else 0)
    by_cases hi : i.val < m
    · rw [env.toIndex8_active hi]
      by_cases heq : i = i₀
      · subst heq
        rw [if_pos rfl, if_pos rfl]
      · have hne : env.toIndex ⟨i.val, hi⟩ ≠ env.toIndex ⟨i₀.val, h₀⟩ := by
          intro habs
          have : (⟨i.val, hi⟩ : Fin m) = ⟨i₀.val, h₀⟩ := env.injective _ _ habs
          have hval : i.val = i₀.val := by
            have := congrArg Fin.val this; exact this
          exact heq (Fin.ext hval)
        rw [if_neg hne, if_neg heq]
    · have hxc : x.c i = 0 := (hx i (Nat.le_of_not_lt hi)).2
      have hne : i ≠ i₀ := by
        intro heq; subst heq; exact hi h₀
      rw [if_neg hne]
      by_cases hp : env.toIndex8 i = env.toIndex ⟨i₀.val, h₀⟩
      · rw [if_pos hp, hxc]
      · rw [if_neg hp]
  rw [hrw, sumFinInt_singleI]

/-! ## Part G — multiplicativity of `interpNF` on active-supported NFs

The `a` and `c`-coords are multiplicative unconditionally (linearity of the
if-indicator sum).  The `z`-coord matches when one factor has a *single-active*
`a`-coord (the eval of an `Ap`/`Am` step) or single-active `c`-coord (`Cp`/`Cm`),
since the symplectic cross-term collapses to a single value-extraction.
-/

/-- `interpNF (mul x y)`'s `a`-coord is the sum of `interpNF x`'s and
`interpNF y`'s `a`-coords.  Unconditional. -/
theorem ShapeEnv.interpNF_mul_a {k m : Nat} [NeZero k] (env : ShapeEnv k m)
    (x y : ShapeNF) (j : Fin k) :
    (env.interpNF (ShapeNF.mul x y)).a j
      = (env.interpNF x).a j + (env.interpNF y).a j := by
  show sumFinInt 8 (fun i => if env.toIndex8 i = j then (x.a i + y.a i) else 0)
      = sumFinInt 8 (fun i => if env.toIndex8 i = j then x.a i else 0)
        + sumFinInt 8 (fun i => if env.toIndex8 i = j then y.a i else 0)
  rw [← sumFinInt_add 8 (fun i => if env.toIndex8 i = j then x.a i else 0)
        (fun i => if env.toIndex8 i = j then y.a i else 0)]
  apply sumFinInt_congr
  intro i
  by_cases h : env.toIndex8 i = j
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]; rfl

/-- `interpNF (mul x y)`'s `c`-coord. -/
theorem ShapeEnv.interpNF_mul_c {k m : Nat} [NeZero k] (env : ShapeEnv k m)
    (x y : ShapeNF) (j : Fin k) :
    (env.interpNF (ShapeNF.mul x y)).c j
      = (env.interpNF x).c j + (env.interpNF y).c j := by
  show sumFinInt 8 (fun i => if env.toIndex8 i = j then (x.c i + y.c i) else 0)
      = sumFinInt 8 (fun i => if env.toIndex8 i = j then x.c i else 0)
        + sumFinInt 8 (fun i => if env.toIndex8 i = j then y.c i else 0)
  rw [← sumFinInt_add 8 (fun i => if env.toIndex8 i = j then x.c i else 0)
        (fun i => if env.toIndex8 i = j then y.c i else 0)]
  apply sumFinInt_congr
  intro i
  by_cases h : env.toIndex8 i = j
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]; rfl

/-- The shape `z`-foldr equals `sumFinInt 8` (fold-map fusion). -/
theorem shapeFoldr_eq_sumFinInt (f : ShapeLabel → Int) :
    (List.finRange 8).foldr (fun i acc => f i + acc) 0
      = sumFinInt 8 f := by
  unfold sumFinInt
  induction (List.finRange 8) with
  | nil => rfl
  | cons x xs ih =>
    show f x + (xs.foldr (fun i acc => f i + acc) 0)
        = f x + ((xs.map f).foldr (· + ·) 0)
    rw [ih]

/-- The cross-term sum for `(eval (Ap i₀)).a · y.c` collapses (only `i = i₀`
contributes).  Used in the z-coord matching for the `Ap`-step inductive case. -/
private theorem cross_Ap_collapse {i₀ : ShapeLabel} (y : ShapeNF) :
    sumFinInt 8 (fun i => shapeSingle i₀ 1 i * y.c i) = y.c i₀ := by
  have h : (fun i : ShapeLabel => shapeSingle i₀ 1 i * y.c i)
      = singleI i₀ (1 * y.c i₀) := by
    funext i
    show (if i = i₀ then (1 : Int) else 0) * y.c i = if i = i₀ then 1 * y.c i₀ else 0
    by_cases hi : i = i₀
    · subst hi; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hi, if_neg hi]; exact Int.zero_mul _
  rw [h, sumFinInt_singleI]
  exact Int.one_mul _

/-- The cross-term sum for `(eval (Am i₀)).a · y.c` collapses to `-y.c i₀`. -/
private theorem cross_Am_collapse {i₀ : ShapeLabel} (y : ShapeNF) :
    sumFinInt 8 (fun i => shapeSingle i₀ (-1) i * y.c i) = - y.c i₀ := by
  have h : (fun i : ShapeLabel => shapeSingle i₀ (-1) i * y.c i)
      = singleI i₀ ((-1) * y.c i₀) := by
    funext i
    show (if i = i₀ then (-1 : Int) else 0) * y.c i = if i = i₀ then -1 * y.c i₀ else 0
    by_cases hi : i = i₀
    · subst hi; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hi, if_neg hi]; exact Int.zero_mul _
  rw [h, sumFinInt_singleI]
  omega

/-- The cross-term sum for `0 · y.c` is zero (used for `Cp`/`Cm` steps where
`(s.eval).a = 0`). -/
private theorem cross_zero_collapse (y : ShapeNF) :
    sumFinInt 8 (fun i : ShapeLabel => (0 : Int) * y.c i) = 0 := by
  apply sumFinInt_eq_zero
  intro i; exact Int.zero_mul _

/-- The H-side cross sum `Σ_j (H.A j₀).a j * x.c j` collapses to `x.c j₀`. -/
private theorem H_cross_A {k : Nat} (j₀ : Fin k) (x : H k) :
    sumFinInt k (fun j => (H.A j₀).a j * x.c j) = x.c j₀ := by
  have h : (fun j : Fin k => (H.A j₀).a j * x.c j) = singleI j₀ (1 * x.c j₀) := by
    funext j
    show (if j = j₀ then (1 : Int) else 0) * x.c j = if j = j₀ then 1 * x.c j₀ else 0
    by_cases hj : j = j₀
    · subst hj; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hj, if_neg hj]; exact Int.zero_mul _
  rw [h, sumFinInt_singleI]; exact Int.one_mul _

/-- The H-side cross sum `Σ_j (H.inv (H.A j₀)).a j * x.c j` collapses to `-x.c j₀`. -/
private theorem H_cross_Am {k : Nat} (j₀ : Fin k) (x : H k) :
    sumFinInt k (fun j => (H.inv (H.A j₀)).a j * x.c j) = - x.c j₀ := by
  have h : (fun j : Fin k => (H.inv (H.A j₀)).a j * x.c j)
      = singleI j₀ ((-1) * x.c j₀) := by
    funext j
    show (-(if j = j₀ then (1 : Int) else 0)) * x.c j
        = if j = j₀ then -1 * x.c j₀ else 0
    by_cases hj : j = j₀
    · subst hj; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hj, if_neg hj]; show -(0 : Int) * x.c j = 0; omega
  rw [h, sumFinInt_singleI]; omega

/-- The H-side cross sum `Σ_j (H.C j₀).a j * x.c j` is zero (H.C j₀ has zero a). -/
private theorem H_cross_C {k : Nat} (j₀ : Fin k) (x : H k) :
    sumFinInt k (fun j => (H.C j₀).a j * x.c j) = 0 := by
  apply sumFinInt_eq_zero
  intro j
  show (0 : Int) * x.c j = 0
  exact Int.zero_mul _

/-- The H-side cross sum `Σ_j (H.inv (H.C j₀)).a j * x.c j` is zero. -/
private theorem H_cross_Cm {k : Nat} (j₀ : Fin k) (x : H k) :
    sumFinInt k (fun j => (H.inv (H.C j₀)).a j * x.c j) = 0 := by
  apply sumFinInt_eq_zero
  intro j
  show (-(0 : Int)) * x.c j = 0
  show ((-0 : Int)) * x.c j = 0
  omega

/-- **Step×active multiplicativity.**  When `s` is an active shape step and
`y` is an active-supported shape NF, `interpNF env (mul s.eval y)` equals the
H-product `interpNF env s.eval * interpNF env y`.

This is the inductive step's workhorse: the only non-trivial coordinate is `z`,
and on `z` both sides factor through a single value-extraction at the step's
active label `i₀`.  No general multiplicativity is needed. -/
theorem ShapeEnv.interpNF_mul_step_active {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {s : ShapeStep} (hs : ShapeStep.Active m s)
    {y : ShapeNF} (hy : y.activeSupport m) :
    env.interpNF (ShapeNF.mul (ShapeStep.eval s) y)
      = env.interpNF (ShapeStep.eval s) * env.interpNF y := by
  apply H.ext
  · -- a-coord: unconditional multiplicativity.
    funext j
    show (env.interpNF (ShapeNF.mul (ShapeStep.eval s) y)).a j
        = (env.interpNF (ShapeStep.eval s)).a j + (env.interpNF y).a j
    exact env.interpNF_mul_a _ _ j
  · -- c-coord: unconditional multiplicativity.
    funext j
    show (env.interpNF (ShapeNF.mul (ShapeStep.eval s) y)).c j
        = (env.interpNF (ShapeStep.eval s)).c j + (env.interpNF y).c j
    exact env.interpNF_mul_c _ _ j
  · -- z-coord: case on s.
    -- LHS z = (mul s.eval y).z = (s.eval).z + y.z + Σ_{i:Fin 8} (s.eval).a i * y.c i.
    --       = 0 + y.z + cross_term.
    -- RHS z = (interpNF s.eval).z + (interpNF y).z + Σ_{j:Fin k} (interpNF s.eval).a j * (interpNF y).c j.
    --       = 0 + y.z + H-cross-term.
    show (ShapeStep.eval s).z + y.z
          + (List.finRange 8).foldr (fun i acc => (ShapeStep.eval s).a i * y.c i + acc) 0
        = (env.interpNF (ShapeStep.eval s)).z + (env.interpNF y).z
          + sumFinInt k (fun j => (env.interpNF (ShapeStep.eval s)).a j * (env.interpNF y).c j)
    -- (env.interpNF y).z = y.z by definition.  (env.interpNF (eval s)).z = 0.
    have hsz : (env.interpNF (ShapeStep.eval s)).z = 0 := by
      cases s with
      | Ap _ => rfl
      | Am _ => rfl
      | Cp _ => rfl
      | Cm _ => rfl
    have hyz : (env.interpNF y).z = y.z := rfl
    rw [hyz, hsz, shapeFoldr_eq_sumFinInt]
    -- Now LHS = (eval s).z + y.z + sumFinInt 8 (eval s.a · y.c)
    --        = 0 + y.z + shape-cross
    -- RHS = 0 + y.z + H-cross
    -- It remains: shape-cross = H-cross.
    have hsevalz : (ShapeStep.eval s).z = 0 := by
      cases s with
      | Ap _ => rfl
      | Am _ => rfl
      | Cp _ => rfl
      | Cm _ => rfl
    rw [hsevalz]
    -- Reduce the goal to: shape-cross = H-cross.
    -- shape-cross = sumFinInt 8 (fun i => (eval s).a i * y.c i)
    -- H-cross    = sumFinInt k (fun j => (interpNF (eval s)).a j * (interpNF y).c j)
    -- We case on s to get the explicit (eval s).a, then collapse both sides.
    cases s with
    | Ap i₀ =>
      have h₀ : i₀.val < m := hs
      -- shape-cross = sumFinInt 8 (shapeSingle i₀ 1 * y.c) = y.c i₀.
      have h_lhs : sumFinInt 8 (fun i => (ShapeStep.eval (ShapeStep.Ap i₀)).a i * y.c i)
          = y.c i₀ := by
        show sumFinInt 8 (fun i => shapeSingle i₀ 1 i * y.c i) = y.c i₀
        exact cross_Ap_collapse y
      -- H-cross: interpNF (eval (Ap i₀)) = H.A (env.toIndex ⟨i₀.val, h₀⟩) at a-coord:
      -- (interpNF (eval (Ap i₀))).a j = singleI (env.toIndex ⟨i₀.val, h₀⟩) 1 j.
      -- Σ_j singleI j₀ 1 j * (interpNF y).c j = (interpNF y).c j₀.
      have h_rhs : sumFinInt k (fun j => (env.interpNF (ShapeStep.eval (ShapeStep.Ap i₀))).a j
                                          * (env.interpNF y).c j)
          = y.c i₀ := by
        -- Step 1: rewrite (interpNF (eval Ap i₀)).a j as singleI j₀ 1 j via interpStep_correspondence.
        have hstep : env.interpStep (ShapeStep.Ap i₀) = some (Step.Ap (env.toIndex ⟨i₀.val, h₀⟩)) := by
          show (if h : i₀.val < m then some (Step.Ap (env.toIndex ⟨i₀.val, h⟩)) else none)
              = some (Step.Ap (env.toIndex ⟨i₀.val, h₀⟩))
          rw [dif_pos h₀]
        have hcorr : env.interpNF (ShapeStep.eval (ShapeStep.Ap i₀))
            = H.A (env.toIndex ⟨i₀.val, h₀⟩) := by
          have := env.interpStep_correspondence hstep
          show env.interpNF (ShapeStep.eval (ShapeStep.Ap i₀))
              = H.A (env.toIndex ⟨i₀.val, h₀⟩)
          rw [this]; rfl
        rw [hcorr]
        rw [H_cross_A (env.toIndex ⟨i₀.val, h₀⟩) (env.interpNF y)]
        -- (interpNF y).c (env.toIndex ⟨i₀.val, h₀⟩) = y.c i₀ by value extraction.
        exact env.interpNF_active_value_c hy h₀
      rw [h_lhs, h_rhs]
    | Am i₀ =>
      have h₀ : i₀.val < m := hs
      have h_lhs : sumFinInt 8 (fun i => (ShapeStep.eval (ShapeStep.Am i₀)).a i * y.c i)
          = - y.c i₀ := by
        show sumFinInt 8 (fun i => shapeSingle i₀ (-1) i * y.c i) = - y.c i₀
        exact cross_Am_collapse y
      have h_rhs : sumFinInt k (fun j => (env.interpNF (ShapeStep.eval (ShapeStep.Am i₀))).a j
                                          * (env.interpNF y).c j)
          = - y.c i₀ := by
        have hstep : env.interpStep (ShapeStep.Am i₀) = some (Step.Am (env.toIndex ⟨i₀.val, h₀⟩)) := by
          show (if h : i₀.val < m then some (Step.Am (env.toIndex ⟨i₀.val, h⟩)) else none)
              = some (Step.Am (env.toIndex ⟨i₀.val, h₀⟩))
          rw [dif_pos h₀]
        have hcorr : env.interpNF (ShapeStep.eval (ShapeStep.Am i₀))
            = H.inv (H.A (env.toIndex ⟨i₀.val, h₀⟩)) := by
          have := env.interpStep_correspondence hstep
          show env.interpNF (ShapeStep.eval (ShapeStep.Am i₀))
              = H.inv (H.A (env.toIndex ⟨i₀.val, h₀⟩))
          rw [this]; rfl
        rw [hcorr]
        rw [H_cross_Am (env.toIndex ⟨i₀.val, h₀⟩) (env.interpNF y)]
        have := env.interpNF_active_value_c hy h₀
        rw [this]
      rw [h_lhs, h_rhs]
    | Cp i₀ =>
      -- (eval (Cp i₀)).a = 0, so both shape and H crosses vanish.
      have h_lhs : sumFinInt 8 (fun i => (ShapeStep.eval (ShapeStep.Cp i₀)).a i * y.c i) = 0 := by
        show sumFinInt 8 (fun i : ShapeLabel => (0 : Int) * y.c i) = 0
        exact cross_zero_collapse y
      have h_rhs : sumFinInt k (fun j => (env.interpNF (ShapeStep.eval (ShapeStep.Cp i₀))).a j
                                          * (env.interpNF y).c j) = 0 := by
        have h₀ : i₀.val < m := hs
        have hstep : env.interpStep (ShapeStep.Cp i₀) = some (Step.Cp (env.toIndex ⟨i₀.val, h₀⟩)) := by
          show (if h : i₀.val < m then some (Step.Cp (env.toIndex ⟨i₀.val, h⟩)) else none)
              = some (Step.Cp (env.toIndex ⟨i₀.val, h₀⟩))
          rw [dif_pos h₀]
        have hcorr : env.interpNF (ShapeStep.eval (ShapeStep.Cp i₀))
            = H.C (env.toIndex ⟨i₀.val, h₀⟩) := by
          have := env.interpStep_correspondence hstep
          show env.interpNF (ShapeStep.eval (ShapeStep.Cp i₀))
              = H.C (env.toIndex ⟨i₀.val, h₀⟩)
          rw [this]; rfl
        rw [hcorr]
        exact H_cross_C (env.toIndex ⟨i₀.val, h₀⟩) (env.interpNF y)
      rw [h_lhs, h_rhs]
    | Cm i₀ =>
      have h_lhs : sumFinInt 8 (fun i => (ShapeStep.eval (ShapeStep.Cm i₀)).a i * y.c i) = 0 := by
        show sumFinInt 8 (fun i : ShapeLabel => (0 : Int) * y.c i) = 0
        exact cross_zero_collapse y
      have h_rhs : sumFinInt k (fun j => (env.interpNF (ShapeStep.eval (ShapeStep.Cm i₀))).a j
                                          * (env.interpNF y).c j) = 0 := by
        have h₀ : i₀.val < m := hs
        have hstep : env.interpStep (ShapeStep.Cm i₀) = some (Step.Cm (env.toIndex ⟨i₀.val, h₀⟩)) := by
          show (if h : i₀.val < m then some (Step.Cm (env.toIndex ⟨i₀.val, h⟩)) else none)
              = some (Step.Cm (env.toIndex ⟨i₀.val, h₀⟩))
          rw [dif_pos h₀]
        have hcorr : env.interpNF (ShapeStep.eval (ShapeStep.Cm i₀))
            = H.inv (H.C (env.toIndex ⟨i₀.val, h₀⟩)) := by
          have := env.interpStep_correspondence hstep
          show env.interpNF (ShapeStep.eval (ShapeStep.Cm i₀))
              = H.inv (H.C (env.toIndex ⟨i₀.val, h₀⟩))
          rw [this]; rfl
        rw [hcorr]
        exact H_cross_Cm (env.toIndex ⟨i₀.val, h₀⟩) (env.interpNF y)
      rw [h_lhs, h_rhs]

/-! ## Part H — word-level correspondence -/

/-- **Word-level correspondence.**  For an active shape word `w`, the
interpretation of its shape eval agrees with the cover eval of its
interpretation: `env.interpNF (ShapeWord.eval w) = H.evalWord v` where
`env.interpWord w = some v`.  Proved by induction on `w`, using
`interpNF_mul_step_active` at the inductive step. -/
theorem ShapeEnv.interpWord_evalCorrespondence {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {w : ShapeWord} (h : ShapeWord.Active m w)
    {v : Word k} (hv : env.interpWord w = some v) :
    env.interpNF (ShapeWord.eval w) = H.evalWord v := by
  induction w generalizing v with
  | nil =>
    -- interpWord [] = some []; so v = [].
    have : v = [] := by
      have hi : env.interpWord ([] : ShapeWord) = some [] := rfl
      rw [hi] at hv
      exact (Option.some.inj hv).symm
    subst this
    show env.interpNF (ShapeWord.eval ([] : ShapeWord)) = H.evalWord ([] : Word k)
    rw [show H.evalWord ([] : Word k) = 1 from rfl]
    exact env.interpNF_one
  | cons s ss ih =>
    have hs : ShapeStep.Active m s := h s (List.mem_cons_self)
    have hss : ShapeWord.Active m ss := fun t ht => h t (List.mem_cons_of_mem _ ht)
    -- Extract: interpStep s = some t, interpWord ss = some v', v = t :: v'.
    obtain ⟨t, ht⟩ := env.interpStep_some_of_active hs
    obtain ⟨v', hv', _⟩ := env.interpWord_some_of_active hss
    have hvcons : v = t :: v' := by
      have : env.interpWord (s :: ss) = some (t :: v') := by
        show (match env.interpStep s with
                | none => none
                | some t' => (env.interpWord ss).map (fun rest => t' :: rest))
            = some (t :: v')
        rw [ht, hv']; rfl
      rw [this] at hv
      exact (Option.some.inj hv).symm
    subst hvcons
    -- Goal: interpNF (eval (s :: ss)) = H.evalWord (t :: v').
    -- LHS = interpNF (mul s.eval (eval ss)) by definition of ShapeWord.eval.
    -- RHS = H.evalStep t * H.evalWord v' by definition of H.evalWord.
    -- By interpNF_mul_step_active, LHS = interpNF s.eval * interpNF (eval ss).
    -- By interpStep_correspondence, interpNF s.eval = H.evalStep t.
    -- By induction hypothesis, interpNF (eval ss) = H.evalWord v'.
    show env.interpNF (ShapeNF.mul (ShapeStep.eval s) (ShapeWord.eval ss))
        = H.evalStep t * H.evalWord v'
    have hy : (ShapeWord.eval ss).activeSupport m :=
      ShapeWord.eval_activeSupport hss
    rw [env.interpNF_mul_step_active hs hy]
    rw [env.interpStep_correspondence ht]
    rw [ih hss hv']

/-! ## Part I — `EnvData`: canonicalization data structure

The data structure that records, while encoding a word into a shape word, which
shape labels (`Fin 8`) have been assigned to which actual blocks (`Fin k`).
First-occurrence labelling: each time we see a fresh block `i : Fin k`, we
allocate the next unused label `Fin 8`.
-/

/-- Canonicalization state: an assignment of shape labels (`Fin 8`) to actual
blocks (`Fin k`), tracking how many labels have been used so far. -/
structure EnvData (k : Nat) where
  /-- The block assigned to label `i`; `none` if label `i` not yet used. -/
  assign : Fin 8 → Option (Fin k)
  /-- Number of labels used so far (`0..8`). -/
  count : Nat
  /-- `count ≤ 8`. -/
  count_le : count ≤ 8
  /-- Labels `< count` have an assignment; labels `≥ count` are unused. -/
  assign_lt_count : ∀ i : Fin 8, i.val < count ↔ (assign i).isSome
  /-- The assignment is injective on used labels. -/
  injective : ∀ i j : Fin 8, ∀ b : Fin k, assign i = some b → assign j = some b → i = j

/-- Initial empty state: no labels assigned. -/
def EnvData.empty (k : Nat) : EnvData k where
  assign := fun _ => none
  count := 0
  count_le := Nat.zero_le _
  assign_lt_count := fun i => by
    constructor
    · intro h; exact absurd h (Nat.not_lt_zero _)
    · intro h; exact absurd h (by simp [Option.isSome])
  injective := fun _ _ _ h _ => by cases h

/-- Find the label of `b` in `data`, or `none` if not yet assigned.  Scans the
8 labels in order and returns the first matching label. -/
def EnvData.lookup {k : Nat} (data : EnvData k) (b : Fin k) : Option (Fin 8) :=
  ((List.finRange 8).filter (fun i => decide (data.assign i = some b))).head?

/-- If `data.lookup b = some i` then `data.assign i = some b`. -/
theorem EnvData.lookup_some_assign {k : Nat} (data : EnvData k) (b : Fin k)
    (i : Fin 8) (h : data.lookup b = some i) : data.assign i = some b := by
  -- The lookup result is the head of the filtered list; head? = some i means
  -- the filtered list starts with i, so i passes the filter.
  have h' : ((List.finRange 8).filter (fun j => decide (data.assign j = some b))).head?
      = some i := h
  -- head? = some i means the list is i :: tail for some tail.
  cases hLeq :
      (List.finRange 8).filter (fun j => decide (data.assign j = some b)) with
  | nil => rw [hLeq] at h'; cases h'
  | cons hd tl =>
    rw [hLeq] at h'
    have hhdi : hd = i := by
      have : some hd = some i := h'
      exact Option.some.inj this
    have hhd_mem : hd ∈ (List.finRange 8).filter (fun j => decide (data.assign j = some b)) := by
      rw [hLeq]; exact List.mem_cons_self
    have hhd_passes : decide (data.assign hd = some b) = true :=
      (List.mem_filter.mp hhd_mem).2
    have : data.assign hd = some b := of_decide_eq_true hhd_passes
    rw [← hhdi]; exact this

/-- If `data.lookup b = none` then no label has `b` as its assignment. -/
theorem EnvData.lookup_none_no_assign {k : Nat} (data : EnvData k) (b : Fin k)
    (h : data.lookup b = none) : ∀ i : Fin 8, data.assign i ≠ some b := by
  have h' : ((List.finRange 8).filter (fun j => decide (data.assign j = some b))).head?
      = none := h
  have hLnil :
      (List.finRange 8).filter (fun j => decide (data.assign j = some b)) = [] := by
    cases hLeq :
        (List.finRange 8).filter (fun j => decide (data.assign j = some b)) with
    | nil => rfl
    | cons hd tl => rw [hLeq] at h'; cases h'
  intro i hassign
  have hi_mem : i ∈ (List.finRange 8).filter (fun j => decide (data.assign j = some b)) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange i, ?_⟩
    exact decide_eq_true hassign
  rw [hLnil] at hi_mem
  exact absurd hi_mem (List.not_mem_nil)

/-- Build a fresh-label `EnvData` extension: assumes no label in `data` maps to
`b` and `data.count < 8`. -/
def EnvData.addFresh {k : Nat} (data : EnvData k) (b : Fin k)
    (hfresh : ∀ j : Fin 8, data.assign j ≠ some b)
    (hcount : data.count < 8) : EnvData k :=
  let new_label : Fin 8 := ⟨data.count, hcount⟩
  let new_assign : Fin 8 → Option (Fin k) :=
    fun i => if i = new_label then some b else data.assign i
  { assign := new_assign
    count := data.count + 1
    count_le := hcount
    assign_lt_count := by
      intro i
      show i.val < data.count + 1 ↔ (new_assign i).isSome
      by_cases hi : i = new_label
      · subst hi
        show new_label.val < data.count + 1 ↔ (new_assign new_label).isSome
        have h1 : new_label.val = data.count := rfl
        have h2 : new_assign new_label = some b := by
          show (if new_label = new_label then some b else data.assign new_label) = some b
          rw [if_pos rfl]
        rw [h2, h1]
        constructor
        · intro _; rfl
        · intro _; exact Nat.lt_succ_self _
      · have hni : new_assign i = data.assign i := by
          show (if i = new_label then some b else data.assign i) = data.assign i
          rw [if_neg hi]
        rw [hni]
        have hold := data.assign_lt_count i
        constructor
        · intro hlt
          have hne_val : i.val ≠ data.count := by
            intro heq
            apply hi
            apply Fin.ext
            exact heq
          have : i.val < data.count := by omega
          exact hold.mp this
        · intro hsome
          have := hold.mpr hsome
          omega
    injective := by
      intro i j b' hi hj
      show i = j
      by_cases hin : i = new_label
      · by_cases hjn : j = new_label
        · subst hin; subst hjn; rfl
        · exfalso
          have h_iassign : new_assign i = some b := by
            show (if i = new_label then some b else data.assign i) = some b
            rw [if_pos hin]
          rw [h_iassign] at hi
          have hbb : b' = b := Option.some.inj hi.symm
          have h_jassign : new_assign j = data.assign j := by
            show (if j = new_label then some b else data.assign j) = data.assign j
            rw [if_neg hjn]
          rw [h_jassign] at hj
          rw [hbb] at hj
          exact hfresh j hj
      · by_cases hjn : j = new_label
        · exfalso
          have h_jassign : new_assign j = some b := by
            show (if j = new_label then some b else data.assign j) = some b
            rw [if_pos hjn]
          rw [h_jassign] at hj
          have hbb : b' = b := Option.some.inj hj.symm
          have h_iassign : new_assign i = data.assign i := by
            show (if i = new_label then some b else data.assign i) = data.assign i
            rw [if_neg hin]
          rw [h_iassign] at hi
          rw [hbb] at hi
          exact hfresh i hi
        · have h_iassign : new_assign i = data.assign i := by
            show (if i = new_label then some b else data.assign i) = data.assign i
            rw [if_neg hin]
          have h_jassign : new_assign j = data.assign j := by
            show (if j = new_label then some b else data.assign j) = data.assign j
            rw [if_neg hjn]
          rw [h_iassign] at hi
          rw [h_jassign] at hj
          exact data.injective i j b' hi hj }

/-- Helper: lookup is some b's existing label if any, else None. -/
def EnvData.lookupBlock {k : Nat} (data : EnvData k) (b : Fin k) : Option (Fin 8) :=
  data.lookup b

/-- Add `b` as a new label if not already assigned; returns the (label,
new state).  Returns `none` if `count = 8` and `b` is fresh (no labels left). -/
def EnvData.touch {k : Nat} (data : EnvData k) (b : Fin k) :
    Option (Fin 8 × EnvData k) :=
  if h : (data.lookup b).isSome then
    some ((data.lookup b).get h, data)
  else if hcount : data.count < 8 then
    -- lookup b = none means no j has data.assign j = some b.
    have hnone : data.lookup b = none := Option.not_isSome_iff_eq_none.mp h
    have hfresh : ∀ j : Fin 8, data.assign j ≠ some b :=
      EnvData.lookup_none_no_assign data b hnone
    some (⟨data.count, hcount⟩, data.addFresh b hfresh hcount)
  else none

/-- Encode a single black step into a shape step + new EnvData. -/
def encodeStep {k : Nat} (data : EnvData k) (s : Step k) :
    Option (ShapeStep × EnvData k) :=
  match s with
  | .Ap i => (data.touch i).map (fun p => (ShapeStep.Ap p.1, p.2))
  | .Am i => (data.touch i).map (fun p => (ShapeStep.Am p.1, p.2))
  | .Cp i => (data.touch i).map (fun p => (ShapeStep.Cp p.1, p.2))
  | .Cm i => (data.touch i).map (fun p => (ShapeStep.Cm p.1, p.2))

/-- Encode a word starting from a given state. -/
def encodeWordAux {k : Nat} : Word k → EnvData k → Option (ShapeWord × EnvData k)
  | [], data => some ([], data)
  | s :: ss, data =>
    match encodeStep data s with
    | none => none
    | some (sw, d') =>
      match encodeWordAux ss d' with
      | none => none
      | some (rest, d'') => some (sw :: rest, d'')

/-- Encode a word starting from the empty state. -/
def encodeWord {k : Nat} (w : Word k) : Option (ShapeWord × EnvData k) :=
  encodeWordAux w (EnvData.empty k)

/-! ### `touch` success and invariants -/

/-- When `data.count < 8`, `EnvData.touch` always returns `some` and the new
state has `count ≤ data.count + 1`, the count is monotonic
(`data.count ≤ d'.count`), and the returned label is `< d'.count`. -/
theorem EnvData.touch_some {k : Nat} (data : EnvData k) (b : Fin k)
    (h : data.count < 8) :
    ∃ lbl d', data.touch b = some (lbl, d') ∧ data.count ≤ d'.count
      ∧ d'.count ≤ data.count + 1 ∧ lbl.val < d'.count := by
  by_cases hsome : (data.lookup b).isSome
  · -- Already assigned: returns (lookup, data).  d' = data so count is unchanged.
    refine ⟨(data.lookup b).get hsome, data, ?_, Nat.le_refl _, Nat.le_succ _, ?_⟩
    · show (if h : (data.lookup b).isSome then some ((data.lookup b).get h, data) else _)
          = some ((data.lookup b).get hsome, data)
      rw [dif_pos hsome]
    · have hassign : data.assign ((data.lookup b).get hsome) = some b := by
        have hlk : data.lookup b = some ((data.lookup b).get hsome) :=
          (Option.some_get hsome).symm
        exact data.lookup_some_assign b _ hlk
      have : (data.assign ((data.lookup b).get hsome)).isSome := by rw [hassign]; rfl
      exact (data.assign_lt_count _).mpr this
  · -- Fresh: returns (new_label, addFresh).  count grows by 1.
    have hnone : data.lookup b = none := Option.not_isSome_iff_eq_none.mp hsome
    have hfresh : ∀ j : Fin 8, data.assign j ≠ some b :=
      EnvData.lookup_none_no_assign data b hnone
    refine ⟨⟨data.count, h⟩, data.addFresh b hfresh h, ?_, ?_, ?_, ?_⟩
    · show (if hh : (data.lookup b).isSome then some ((data.lookup b).get hh, data)
            else if hcount : data.count < 8 then
              some (⟨data.count, hcount⟩, data.addFresh b
                (EnvData.lookup_none_no_assign data b
                  (Option.not_isSome_iff_eq_none.mp hh)) hcount)
            else none) = some (⟨data.count, h⟩, data.addFresh b hfresh h)
      rw [dif_neg hsome, dif_pos h]
    · show data.count ≤ (data.addFresh b hfresh h).count
      exact Nat.le_succ _
    · show (data.addFresh b hfresh h).count ≤ data.count + 1
      exact Nat.le_refl _
    · show data.count < (data.addFresh b hfresh h).count
      exact Nat.lt_succ_self _

/-- `encodeStep` produces `some` when `data.count < 8`, with the resulting
shape step active for the new count, the new count between `data.count` and
`data.count + 1` (i.e. the count is monotonic and grows by at most 1). -/
theorem encodeStep_some {k : Nat} (data : EnvData k) (s : Step k)
    (h : data.count < 8) :
    ∃ sw d', encodeStep data s = some (sw, d')
      ∧ data.count ≤ d'.count
      ∧ d'.count ≤ data.count + 1
      ∧ ShapeStep.Active d'.count sw := by
  cases s with
  | Ap i =>
    obtain ⟨lbl, d', heq, hmono, hcnt, hlbl⟩ := data.touch_some i h
    refine ⟨ShapeStep.Ap lbl, d', ?_, hmono, hcnt, ?_⟩
    · show ((data.touch i).map (fun p => (ShapeStep.Ap p.1, p.2))) = some (ShapeStep.Ap lbl, d')
      rw [heq]; rfl
    · show lbl.val < d'.count
      exact hlbl
  | Am i =>
    obtain ⟨lbl, d', heq, hmono, hcnt, hlbl⟩ := data.touch_some i h
    refine ⟨ShapeStep.Am lbl, d', ?_, hmono, hcnt, ?_⟩
    · show ((data.touch i).map (fun p => (ShapeStep.Am p.1, p.2))) = some (ShapeStep.Am lbl, d')
      rw [heq]; rfl
    · show lbl.val < d'.count
      exact hlbl
  | Cp i =>
    obtain ⟨lbl, d', heq, hmono, hcnt, hlbl⟩ := data.touch_some i h
    refine ⟨ShapeStep.Cp lbl, d', ?_, hmono, hcnt, ?_⟩
    · show ((data.touch i).map (fun p => (ShapeStep.Cp p.1, p.2))) = some (ShapeStep.Cp lbl, d')
      rw [heq]; rfl
    · show lbl.val < d'.count
      exact hlbl
  | Cm i =>
    obtain ⟨lbl, d', heq, hmono, hcnt, hlbl⟩ := data.touch_some i h
    refine ⟨ShapeStep.Cm lbl, d', ?_, hmono, hcnt, ?_⟩
    · show ((data.touch i).map (fun p => (ShapeStep.Cm p.1, p.2))) = some (ShapeStep.Cm lbl, d')
      rw [heq]; rfl
    · show lbl.val < d'.count
      exact hlbl

/-- Monotonicity helper: an active shape step for count `m` is also active for any `m' ≥ m`. -/
theorem ShapeStep.Active.mono {m m' : Nat} (h : m ≤ m') {s : ShapeStep}
    (hs : ShapeStep.Active m s) : ShapeStep.Active m' s := by
  cases s with
  | Ap j => show j.val < m'; exact Nat.lt_of_lt_of_le hs h
  | Am j => show j.val < m'; exact Nat.lt_of_lt_of_le hs h
  | Cp j => show j.val < m'; exact Nat.lt_of_lt_of_le hs h
  | Cm j => show j.val < m'; exact Nat.lt_of_lt_of_le hs h

/-- `encodeWordAux` succeeds when `data.count + w.length ≤ 8`.  In that case,
the resulting `d''.count` is in `[data.count, data.count + w.length]`,
and the resulting shape word is active for `d''.count`. -/
theorem encodeWordAux_some {k : Nat} (w : Word k) (data : EnvData k)
    (h : data.count + w.length ≤ 8) :
    ∃ sw d'', encodeWordAux w data = some (sw, d'')
      ∧ sw.length = w.length
      ∧ data.count ≤ d''.count
      ∧ d''.count ≤ data.count + w.length
      ∧ ShapeWord.Active d''.count sw := by
  induction w generalizing data with
  | nil =>
    refine ⟨[], data, ?_, rfl, Nat.le_refl _, ?_, ?_⟩
    · rfl
    · exact Nat.le_add_right _ _
    · intro s hs; exact absurd hs (List.not_mem_nil)
  | cons s ss ih =>
    have hcountlt : data.count < 8 := by
      have hlen : (s :: ss).length = ss.length + 1 := List.length_cons
      rw [hlen] at h
      omega
    obtain ⟨sw, d', hencstep, hmono', hcnt, hsw⟩ := encodeStep_some data s hcountlt
    have h' : d'.count + ss.length ≤ 8 := by
      have hlen : (s :: ss).length = ss.length + 1 := List.length_cons
      rw [hlen] at h
      omega
    obtain ⟨swrest, d'', henc'', hlen'', hmono'', hcnt'', hsw''⟩ := ih d' h'
    refine ⟨sw :: swrest, d'', ?_, ?_, ?_, ?_, ?_⟩
    · show (match encodeStep data s with
            | none => none
            | some (sw, d') =>
              match encodeWordAux ss d' with
              | none => none
              | some (rest, d'') => some (sw :: rest, d''))
          = some (sw :: swrest, d'')
      rw [hencstep]
      show (match encodeWordAux ss d' with
            | none => none
            | some (rest, d'') => some (sw :: rest, d''))
          = some (sw :: swrest, d'')
      rw [henc'']
    · show (sw :: swrest).length = (s :: ss).length
      simp [List.length_cons, hlen'']
    · exact Nat.le_trans hmono' hmono''
    · have hlen : (s :: ss).length = ss.length + 1 := List.length_cons
      rw [hlen]
      omega
    · intro t ht
      cases ht with
      | head =>
        exact ShapeStep.Active.mono hmono'' hsw
      | tail _ ht' =>
        exact hsw'' t ht'

/-- A word of length ≤ 8 always encodes successfully; the resulting shape word
matches in length, the data count is ≤ word length, and the shape word is
active for the resulting count. -/
theorem encodeWord_some_of_length_le_8 {k : Nat} (w : Word k) (h : w.length ≤ 8) :
    ∃ sw d, encodeWord w = some (sw, d)
      ∧ sw.length = w.length
      ∧ d.count ≤ w.length
      ∧ ShapeWord.Active d.count sw := by
  have hh : (EnvData.empty k).count + w.length ≤ 8 := by
    show 0 + w.length ≤ 8
    omega
  obtain ⟨sw, d, henc, hlen, _, hcnt, hactive⟩ := encodeWordAux_some w (EnvData.empty k) hh
  refine ⟨sw, d, henc, hlen, ?_, hactive⟩
  show d.count ≤ w.length
  have hempty : (EnvData.empty k).count = 0 := rfl
  rw [hempty] at hcnt
  omega

/-- `data.touch i = some (lbl, d_t) ⇒ lbl.val < d_t.count`. -/
theorem EnvData.touch_label_active {k : Nat} (data : EnvData k) (i : Fin k)
    {lbl : Fin 8} {d_t : EnvData k} (h : data.touch i = some (lbl, d_t)) :
    lbl.val < d_t.count := by
  have hbody : data.touch i =
      if hh : (data.lookup i).isSome then
        some ((data.lookup i).get hh, data)
      else if hcount : data.count < 8 then
        some (⟨data.count, hcount⟩, data.addFresh i
          (EnvData.lookup_none_no_assign data i
            (Option.not_isSome_iff_eq_none.mp hh)) hcount)
      else none := rfl
  rw [hbody] at h
  by_cases hs : (data.lookup i).isSome
  · rw [dif_pos hs] at h
    have hpair : ((data.lookup i).get hs, data) = (lbl, d_t) := Option.some.inj h
    have hlbl : lbl = (data.lookup i).get hs := (Prod.mk.inj hpair).1.symm
    have hd_eq : d_t = data := ((Prod.mk.inj hpair).2).symm
    -- Avoid `subst`: rewrite the goal manually.
    show lbl.val < d_t.count
    rw [hd_eq, hlbl]
    have hlk : data.lookup i = some ((data.lookup i).get hs) := (Option.some_get hs).symm
    have hassign : data.assign ((data.lookup i).get hs) = some i :=
      data.lookup_some_assign i _ hlk
    have : (data.assign ((data.lookup i).get hs)).isSome := by rw [hassign]; rfl
    exact (data.assign_lt_count _).mpr this
  · rw [dif_neg hs] at h
    by_cases hc : data.count < 8
    · rw [dif_pos hc] at h
      have hpair : ((⟨data.count, hc⟩ : Fin 8),
                     data.addFresh i (EnvData.lookup_none_no_assign data i
                       (Option.not_isSome_iff_eq_none.mp hs)) hc) = (lbl, d_t) :=
        Option.some.inj h
      have hlbl : lbl = ⟨data.count, hc⟩ := (Prod.mk.inj hpair).1.symm
      have hd_t : d_t = data.addFresh i _ hc := (Prod.mk.inj hpair).2.symm
      subst hlbl; subst hd_t
      show data.count < (data.addFresh i _ hc).count
      exact Nat.lt_succ_self _
    · rw [dif_neg hc] at h
      cases h

/-- `data.touch i = some (lbl, d_t) ⇒ data.count ≤ d_t.count`. -/
theorem EnvData.touch_mono {k : Nat} (data : EnvData k) (i : Fin k)
    {lbl : Fin 8} {d_t : EnvData k} (h : data.touch i = some (lbl, d_t)) :
    data.count ≤ d_t.count := by
  have hbody : data.touch i =
      if hh : (data.lookup i).isSome then
        some ((data.lookup i).get hh, data)
      else if hcount : data.count < 8 then
        some (⟨data.count, hcount⟩, data.addFresh i
          (EnvData.lookup_none_no_assign data i
            (Option.not_isSome_iff_eq_none.mp hh)) hcount)
      else none := rfl
  rw [hbody] at h
  by_cases hs : (data.lookup i).isSome
  · rw [dif_pos hs] at h
    have hpair : ((data.lookup i).get hs, data) = (lbl, d_t) := Option.some.inj h
    have hd_t : d_t = data := (Prod.mk.inj hpair).2.symm
    subst hd_t
    exact Nat.le_refl _
  · rw [dif_neg hs] at h
    by_cases hc : data.count < 8
    · rw [dif_pos hc] at h
      have hpair : ((⟨data.count, hc⟩ : Fin 8),
                     data.addFresh i (EnvData.lookup_none_no_assign data i
                       (Option.not_isSome_iff_eq_none.mp hs)) hc) = (lbl, d_t) :=
        Option.some.inj h
      have hd_t : d_t = data.addFresh i _ hc := (Prod.mk.inj hpair).2.symm
      subst hd_t
      show data.count ≤ (data.addFresh i _ hc).count
      exact Nat.le_succ _
    · rw [dif_neg hc] at h
      cases h

/-- `encodeStep data s = some (sw, d') ⇒ ShapeStep.Active d'.count sw`. -/
theorem encodeStep_active {k : Nat} (data : EnvData k) (s : Step k)
    {sw : ShapeStep} {d' : EnvData k}
    (h : encodeStep data s = some (sw, d')) : ShapeStep.Active d'.count sw := by
  cases s with
  | Ap i =>
    have hbody : encodeStep data (Step.Ap i) = (data.touch i).map (fun p => (ShapeStep.Ap p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Ap lbl, d_t) : ShapeStep × EnvData k) = (sw, d') := by
        have : some (ShapeStep.Ap lbl, d_t) = some (sw, d') := h
        exact Option.some.inj this
      have hsw : sw = ShapeStep.Ap lbl := (Prod.mk.inj hp).1.symm
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      subst hsw; subst hd'
      show lbl.val < d'.count
      exact EnvData.touch_label_active data i htouch
  | Am i =>
    have hbody : encodeStep data (Step.Am i) = (data.touch i).map (fun p => (ShapeStep.Am p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Am lbl, d_t) : ShapeStep × EnvData k) = (sw, d') := by
        have : some (ShapeStep.Am lbl, d_t) = some (sw, d') := h
        exact Option.some.inj this
      have hsw : sw = ShapeStep.Am lbl := (Prod.mk.inj hp).1.symm
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      subst hsw; subst hd'
      show lbl.val < d'.count
      exact EnvData.touch_label_active data i htouch
  | Cp i =>
    have hbody : encodeStep data (Step.Cp i) = (data.touch i).map (fun p => (ShapeStep.Cp p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Cp lbl, d_t) : ShapeStep × EnvData k) = (sw, d') := by
        have : some (ShapeStep.Cp lbl, d_t) = some (sw, d') := h
        exact Option.some.inj this
      have hsw : sw = ShapeStep.Cp lbl := (Prod.mk.inj hp).1.symm
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      subst hsw; subst hd'
      show lbl.val < d'.count
      exact EnvData.touch_label_active data i htouch
  | Cm i =>
    have hbody : encodeStep data (Step.Cm i) = (data.touch i).map (fun p => (ShapeStep.Cm p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Cm lbl, d_t) : ShapeStep × EnvData k) = (sw, d') := by
        have : some (ShapeStep.Cm lbl, d_t) = some (sw, d') := h
        exact Option.some.inj this
      have hsw : sw = ShapeStep.Cm lbl := (Prod.mk.inj hp).1.symm
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      subst hsw; subst hd'
      show lbl.val < d'.count
      exact EnvData.touch_label_active data i htouch

/-- `encodeStep data s = some (sw, d') ⇒ data.count ≤ d'.count`. -/
theorem encodeStep_mono {k : Nat} (data : EnvData k) (s : Step k)
    {sw : ShapeStep} {d' : EnvData k}
    (h : encodeStep data s = some (sw, d')) : data.count ≤ d'.count := by
  cases s with
  | Ap i =>
    have hbody : encodeStep data (Step.Ap i) = (data.touch i).map (fun p => (ShapeStep.Ap p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Ap lbl, d_t) : ShapeStep × EnvData k) = (sw, d') := by
        have : some (ShapeStep.Ap lbl, d_t) = some (sw, d') := h
        exact Option.some.inj this
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      subst hd'
      exact EnvData.touch_mono data i htouch
  | Am i =>
    have hbody : encodeStep data (Step.Am i) = (data.touch i).map (fun p => (ShapeStep.Am p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Am lbl, d_t) : ShapeStep × EnvData k) = (sw, d') := by
        have : some (ShapeStep.Am lbl, d_t) = some (sw, d') := h
        exact Option.some.inj this
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      subst hd'
      exact EnvData.touch_mono data i htouch
  | Cp i =>
    have hbody : encodeStep data (Step.Cp i) = (data.touch i).map (fun p => (ShapeStep.Cp p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Cp lbl, d_t) : ShapeStep × EnvData k) = (sw, d') := by
        have : some (ShapeStep.Cp lbl, d_t) = some (sw, d') := h
        exact Option.some.inj this
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      subst hd'
      exact EnvData.touch_mono data i htouch
  | Cm i =>
    have hbody : encodeStep data (Step.Cm i) = (data.touch i).map (fun p => (ShapeStep.Cm p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Cm lbl, d_t) : ShapeStep × EnvData k) = (sw, d') := by
        have : some (ShapeStep.Cm lbl, d_t) = some (sw, d') := h
        exact Option.some.inj this
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      subst hd'
      exact EnvData.touch_mono data i htouch

/-- `encodeWordAux w data = some (sw, d') ⇒ data.count ≤ d'.count`. -/
theorem encodeWordAux_mono {k : Nat} (w : Word k) (data : EnvData k)
    {sw : ShapeWord} {d' : EnvData k}
    (h : encodeWordAux w data = some (sw, d')) : data.count ≤ d'.count := by
  induction w generalizing data sw d' with
  | nil =>
    have hbody : encodeWordAux ([] : Word k) data = some ([], data) := rfl
    rw [hbody] at h
    have hp : ([], data) = (sw, d') := Option.some.inj h
    have hd' : d' = data := (Prod.mk.inj hp).2.symm
    subst hd'
    exact Nat.le_refl _
  | cons s ss ih =>
    have hbody : encodeWordAux (s :: ss) data
        = (match encodeStep data s with
            | none => none
            | some (sw_h, d_h) =>
              match encodeWordAux ss d_h with
              | none => none
              | some (rest, d_t) => some (sw_h :: rest, d_t)) := rfl
    rw [hbody] at h
    match hstep : encodeStep data s with
    | none => rw [hstep] at h; cases h
    | some (sw_h, d_h) =>
      rw [hstep] at h
      have hred : (match (some (sw_h, d_h) : Option (ShapeStep × EnvData k)) with
                    | none => none
                    | some (sw_h, d_h) =>
                      match encodeWordAux ss d_h with
                      | none => none
                      | some (rest, d_t) => some (sw_h :: rest, d_t))
                = (match encodeWordAux ss d_h with
                    | none => none
                    | some (rest, d_t) => some (sw_h :: rest, d_t)) := rfl
      rw [hred] at h
      match hauxtail : encodeWordAux ss d_h with
      | none => rw [hauxtail] at h; cases h
      | some (sw_t, d_t) =>
        rw [hauxtail] at h
        have hred2 : (match (some (sw_t, d_t) : Option (ShapeWord × EnvData k)) with
                      | none => none
                      | some (rest, d_t) => some (sw_h :: rest, d_t))
                  = some (sw_h :: sw_t, d_t) := rfl
        rw [hred2] at h
        have hp : (sw_h :: sw_t, d_t) = (sw, d') := Option.some.inj h
        have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
        subst hd'
        have h1 : data.count ≤ d_h.count := encodeStep_mono data s hstep
        have h2 : d_h.count ≤ d'.count := ih d_h hauxtail
        exact Nat.le_trans h1 h2

/-- `encodeWordAux w data = some (sw, d') ⇒ ShapeWord.Active d'.count sw`. -/
theorem encodeWordAux_active {k : Nat} (w : Word k) (data : EnvData k)
    {sw : ShapeWord} {d' : EnvData k}
    (h : encodeWordAux w data = some (sw, d')) : ShapeWord.Active d'.count sw := by
  induction w generalizing data sw d' with
  | nil =>
    have hbody : encodeWordAux ([] : Word k) data = some ([], data) := rfl
    rw [hbody] at h
    have hp : ([], data) = (sw, d') := Option.some.inj h
    have hsw : sw = [] := (Prod.mk.inj hp).1.symm
    subst hsw
    intro t ht; exact absurd ht (List.not_mem_nil)
  | cons s ss ih =>
    have hbody : encodeWordAux (s :: ss) data
        = (match encodeStep data s with
            | none => none
            | some (sw_h, d_h) =>
              match encodeWordAux ss d_h with
              | none => none
              | some (rest, d_t) => some (sw_h :: rest, d_t)) := rfl
    rw [hbody] at h
    match hstep : encodeStep data s with
    | none => rw [hstep] at h; cases h
    | some (sw_h, d_h) =>
      rw [hstep] at h
      -- Goal has `match some (sw_h, d_h) with | some (sw_h', d_h') => ...`.
      -- Reduce the outer match.
      have hred : (match (some (sw_h, d_h) : Option (ShapeStep × EnvData k)) with
                    | none => none
                    | some (sw_h, d_h) =>
                      match encodeWordAux ss d_h with
                      | none => none
                      | some (rest, d_t) => some (sw_h :: rest, d_t))
                = (match encodeWordAux ss d_h with
                    | none => none
                    | some (rest, d_t) => some (sw_h :: rest, d_t)) := rfl
      rw [hred] at h
      match hauxtail : encodeWordAux ss d_h with
      | none => rw [hauxtail] at h; cases h
      | some (sw_t, d_t) =>
        rw [hauxtail] at h
        have hred2 : (match (some (sw_t, d_t) : Option (ShapeWord × EnvData k)) with
                      | none => none
                      | some (rest, d_t) => some (sw_h :: rest, d_t))
                  = some (sw_h :: sw_t, d_t) := rfl
        rw [hred2] at h
        have hp : (sw_h :: sw_t, d_t) = (sw, d') := Option.some.inj h
        have hsw : sw = sw_h :: sw_t := (Prod.mk.inj hp).1.symm
        have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
        subst hsw; subst hd'
        have ih_tail : ShapeWord.Active d'.count sw_t := ih d_h hauxtail
        have hsw_h_active : ShapeStep.Active d_h.count sw_h := encodeStep_active data s hstep
        have hmono : d_h.count ≤ d'.count := encodeWordAux_mono ss d_h hauxtail
        intro t ht
        cases ht with
        | head => exact ShapeStep.Active.mono hmono hsw_h_active
        | tail _ ht' => exact ih_tail t ht'

/-- The encoded shape word's labels are `< d.count`. -/
theorem encodeWord_active {k : Nat} {w : Word k} {sw : ShapeWord} {d : EnvData k}
    (h : encodeWord w = some (sw, d)) : ShapeWord.Active d.count sw :=
  encodeWordAux_active w (EnvData.empty k) h

/-! ## Part J — `EnvData.toShapeEnv`: extend to a full `ShapeEnv k (activeRank k)`

We extend the partial assignment in `data` to a total injection
`Fin (activeRank k) → Fin k` by filling unused labels with distinct unused
actual blocks (Fin k values not in the image of `data.assign`).
-/

/-- The list of `Fin k` blocks actually used by `data.assign` (the image of the
active labels). -/
def EnvData.usedBlocks {k : Nat} (data : EnvData k) : List (Fin k) :=
  (List.finRange 8).filterMap data.assign

/-- The list of `Fin k` blocks NOT used by `data.assign`. -/
def EnvData.unusedBlocks {k : Nat} (data : EnvData k) : List (Fin k) :=
  (List.finRange k).filter (fun b => decide (b ∉ data.usedBlocks))

/-- A used block is in `usedBlocks data`. -/
theorem EnvData.mem_usedBlocks_of_assign {k : Nat} (data : EnvData k)
    {i : Fin 8} {b : Fin k} (h : data.assign i = some b) :
    b ∈ data.usedBlocks := by
  show b ∈ (List.finRange 8).filterMap data.assign
  rw [List.mem_filterMap]
  refine ⟨i, List.mem_finRange i, h⟩

/-- A block in `usedBlocks data` is the assignment of some label. -/
theorem EnvData.assign_of_mem_usedBlocks {k : Nat} (data : EnvData k)
    {b : Fin k} (h : b ∈ data.usedBlocks) :
    ∃ i : Fin 8, data.assign i = some b := by
  have h' : b ∈ (List.finRange 8).filterMap data.assign := h
  rw [List.mem_filterMap] at h'
  obtain ⟨i, _, hi⟩ := h'
  exact ⟨i, hi⟩

/-- An unused block is not the assignment of any label. -/
theorem EnvData.not_assign_of_mem_unusedBlocks {k : Nat} (data : EnvData k)
    {b : Fin k} (h : b ∈ data.unusedBlocks) :
    ∀ i : Fin 8, data.assign i ≠ some b := by
  have h' : b ∈ (List.finRange k).filter (fun b => decide (b ∉ data.usedBlocks)) := h
  rw [List.mem_filter] at h'
  obtain ⟨_, hnot⟩ := h'
  intro i hassign
  have hb_used : b ∈ data.usedBlocks := data.mem_usedBlocks_of_assign hassign
  exact absurd hb_used (of_decide_eq_true hnot)

/-! ### Length and existence lemmas for `usedBlocks` / `unusedBlocks` -/

/-- Auxiliary: `countP (fun i : Fin m => decide (i.val < c)) (finRange m) = min c m`. -/
theorem countP_finRange_lt (m c : Nat) :
    ((List.finRange m).countP (fun i : Fin m => decide (i.val < c))) = Nat.min c m := by
  -- Induction on m.  Base: m = 0, count = 0 = min c 0.
  -- Step: finRange (m+1) = (finRange m).map Fin.castSucc ++ [Fin.last m]; …
  -- This expansion-based proof is involved.  Instead, use a direct algebraic
  -- relationship.
  -- We prove: countP (fun i => i.val < c) (finRange m) = if c ≤ m then c else m.
  induction m with
  | zero =>
    show List.countP _ ([] : List (Fin 0)) = Nat.min c 0
    show 0 = Nat.min c 0
    have : Nat.min c 0 = 0 := by
      cases c with
      | zero => rfl
      | succ _ => rfl
    rw [this]
  | succ m ih =>
    have hfr : (List.finRange (m+1))
        = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := List.finRange_succ_last
    rw [hfr, List.countP_append, List.countP_singleton, List.countP_map]
    have hcomp2 : ((fun (i : Fin (m+1)) => decide (i.val < c)) ∘ Fin.castSucc)
        = (fun i : Fin m => decide (i.val < c)) := by
      funext i
      show decide ((Fin.castSucc i).val < c) = decide (i.val < c)
      have : (Fin.castSucc i).val = i.val := rfl
      rw [this]
    rw [hcomp2]
    rw [ih]
    have hlast : (Fin.last m).val = m := rfl
    rw [hlast]
    by_cases hmc : m < c
    · have hm1c : m + 1 ≤ c := hmc
      have h1 : Nat.min c m = m := Nat.min_eq_right (Nat.le_of_lt hmc)
      have h2 : Nat.min c (m+1) = m+1 := Nat.min_eq_right hm1c
      rw [h1, h2]
      show m + (if decide (m < c) = true then 1 else 0) = m + 1
      rw [decide_eq_true hmc, if_pos rfl]
    · have hmc' : c ≤ m := Nat.le_of_not_lt hmc
      have h1 : Nat.min c m = c := Nat.min_eq_left hmc'
      have h2 : Nat.min c (m+1) = c := Nat.min_eq_left (Nat.le_succ_of_le hmc')
      rw [h1, h2]
      show c + (if decide (m < c) = true then 1 else 0) = c
      rw [decide_eq_false (by simp [hmc])]
      show c + (if false = true then 1 else 0) = c
      rw [if_neg (by simp)]
      exact Nat.add_zero c

/-- The length of `usedBlocks data` is `data.count`. -/
theorem EnvData.length_usedBlocks {k : Nat} (data : EnvData k) :
    data.usedBlocks.length = data.count := by
  show ((List.finRange 8).filterMap data.assign).length = data.count
  rw [List.length_filterMap_eq_countP]
  -- countP (fun i => (data.assign i).isSome) (finRange 8) = data.count.
  -- Use assign_lt_count: (data.assign i).isSome ↔ i.val < data.count.
  have hcongr : (fun i : Fin 8 => (data.assign i).isSome)
      = (fun i : Fin 8 => decide (i.val < data.count)) := by
    funext i
    -- (data.assign i).isSome and decide (i.val < data.count) are both Bool;
    -- they agree by assign_lt_count.
    have hiff := data.assign_lt_count i
    by_cases h : i.val < data.count
    · rw [decide_eq_true h]
      exact (hiff.mp h)
    · rw [decide_eq_false h]
      -- (data.assign i).isSome must be false.
      have : ¬ (data.assign i).isSome := fun hs => h (hiff.mpr hs)
      cases hassign : data.assign i with
      | none => rfl
      | some b =>
        exfalso; apply this
        rw [hassign]; rfl
  rw [hcongr]
  rw [countP_finRange_lt 8 data.count]
  exact Nat.min_eq_left data.count_le

/-- Filter / filter-complement partition lemma on lists. -/
theorem List.length_filter_add_filter_neg {α : Type _} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp])]
      simp [List.length_cons]
      omega
    · have hpf : p x = false := by cases hpx : p x; rfl; exact absurd hpx hp
      rw [List.filter_cons_of_neg (by simp [hpf]),
          List.filter_cons_of_pos (by simp [hpf])]
      simp [List.length_cons]
      omega

/-! ### Project-local `List.Nodup` infrastructure for `finRange` -/

/-- `List.finRange n` has no duplicates. -/
theorem List.nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  show List.Pairwise (· ≠ ·) (List.finRange n)
  induction n with
  | zero =>
    show List.Pairwise (· ≠ ·) ([] : List (Fin 0))
    exact List.Pairwise.nil
  | succ n ih =>
    rw [List.finRange_succ_last]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact ih.map Fin.castSucc (fun a b hab => by
        intro hab_cast
        apply hab
        apply Fin.ext
        have : (Fin.castSucc a).val = (Fin.castSucc b).val := congrArg Fin.val hab_cast
        show a.val = b.val
        exact this)
    · exact List.pairwise_singleton _ _
    · intro a ha b hb
      have hbla : b = Fin.last n := by
        cases hb with
        | head => rfl
        | tail _ hbn => exact absurd hbn (List.not_mem_nil)
      subst hbla
      rw [List.mem_map] at ha
      obtain ⟨a', _, ha'⟩ := ha
      rw [← ha']
      intro hab
      have h1 : (Fin.castSucc a').val < n := a'.isLt
      have : (Fin.castSucc a').val = (Fin.last n).val := congrArg Fin.val hab
      have h2 : (Fin.last n).val = n := rfl
      omega

/-- Filter preserves Nodup. -/
theorem List.Nodup.filter' {α : Type _} (p : α → Bool) {l : List α}
    (h : l.Nodup) : (l.filter p).Nodup :=
  h.sublist List.filter_sublist

/-- FilterMap preserves Nodup when the function is injective on its some-domain. -/
theorem List.Nodup.filterMap_inj {α β : Type _} (f : α → Option β) {l : List α}
    (hinj : ∀ a a' : α, ∀ b : β, f a = some b → f a' = some b → a = a')
    (h : l.Nodup) : (l.filterMap f).Nodup := by
  induction l with
  | nil =>
    show ([] : List β).Nodup
    exact List.nodup_nil
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp h).1
    have hxs : xs.Nodup := (List.nodup_cons.mp h).2
    have ih' := ih hxs
    show ((x :: xs).filterMap f).Nodup
    rw [List.filterMap_cons]
    cases hfx : f x with
    | none =>
      show (xs.filterMap f).Nodup
      exact ih'
    | some b =>
      show (b :: xs.filterMap f).Nodup
      rw [List.nodup_cons]
      refine ⟨?_, ih'⟩
      -- b ∉ xs.filterMap f.  Suppose b ∈ xs.filterMap f; then ∃ x' ∈ xs, f x' = some b.
      -- By hinj, x = x'.  But x ∉ xs.  Contradiction.
      intro hb
      rw [List.mem_filterMap] at hb
      obtain ⟨x', hx'_mem, hx'eq⟩ := hb
      have : x = x' := hinj x x' b hfx hx'eq
      rw [this] at hx
      exact hx hx'_mem

/-- `usedBlocks data` has no duplicates. -/
theorem EnvData.nodup_usedBlocks {k : Nat} (data : EnvData k) :
    data.usedBlocks.Nodup := by
  show ((List.finRange 8).filterMap data.assign).Nodup
  apply List.Nodup.filterMap_inj
  · intro i j b hi hj
    exact data.injective i j b hi hj
  · exact List.nodup_finRange 8

/-- `unusedBlocks data` has no duplicates. -/
theorem EnvData.nodup_unusedBlocks {k : Nat} (data : EnvData k) :
    data.unusedBlocks.Nodup := by
  show ((List.finRange k).filter (fun b => decide (b ∉ data.usedBlocks))).Nodup
  exact List.Nodup.filter' (fun b => decide (b ∉ data.usedBlocks)) (List.nodup_finRange k)

/-- The filter `(finRange k).filter (· ∈ usedBlocks)` has the same length as
`usedBlocks` (both are Nodup; `usedBlocks ⊆ finRange k`; same members). -/
theorem EnvData.length_filter_finRange_mem_usedBlocks {k : Nat} (data : EnvData k) :
    ((List.finRange k).filter (fun b => decide (b ∈ data.usedBlocks))).length
      = data.usedBlocks.length := by
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro a
  have hfilter_nodup : ((List.finRange k).filter (fun b => decide (b ∈ data.usedBlocks))).Nodup :=
    List.Nodup.filter' _ (List.nodup_finRange k)
  have hused_nodup := data.nodup_usedBlocks
  rw [hfilter_nodup.count, hused_nodup.count]
  have hmem : (a ∈ (List.finRange k).filter (fun b => decide (b ∈ data.usedBlocks)))
      ↔ (a ∈ data.usedBlocks) := by
    rw [List.mem_filter]
    constructor
    · intro ⟨_, h⟩; exact of_decide_eq_true h
    · intro h; exact ⟨List.mem_finRange a, decide_eq_true h⟩
  by_cases h : a ∈ data.usedBlocks
  · rw [if_pos h, if_pos (hmem.mpr h)]
  · rw [if_neg h, if_neg (fun hh => h (hmem.mp hh))]

/-- The length of `unusedBlocks data` is `k - data.count`. -/
theorem EnvData.length_unusedBlocks {k : Nat} (data : EnvData k) :
    data.unusedBlocks.length = k - data.count := by
  have hpart := List.length_filter_add_filter_neg (List.finRange k)
                  (fun b => decide (b ∉ data.usedBlocks))
  rw [List.length_finRange] at hpart
  show ((List.finRange k).filter (fun b => decide (b ∉ data.usedBlocks))).length = k - data.count
  have hcomp : (fun b : Fin k => !decide (b ∉ data.usedBlocks))
      = (fun b : Fin k => decide (b ∈ data.usedBlocks)) := by
    funext b
    by_cases h : b ∈ data.usedBlocks
    · rw [decide_eq_true h]
      rw [decide_eq_false (fun hh => hh h)]
      rfl
    · rw [decide_eq_false h]
      rw [decide_eq_true h]
      rfl
  rw [hcomp] at hpart
  rw [data.length_filter_finRange_mem_usedBlocks, data.length_usedBlocks] at hpart
  omega

/-! ### `EnvData.toShapeEnv` -/

/-- The (used ++ unused) concatenation list, which has length exactly `k`. -/
def EnvData.allBlocks {k : Nat} (data : EnvData k) : List (Fin k) :=
  data.usedBlocks ++ data.unusedBlocks

/-- Length of `allBlocks` is exactly `k`. -/
theorem EnvData.length_allBlocks {k : Nat} (data : EnvData k) :
    data.allBlocks.length = k := by
  show (data.usedBlocks ++ data.unusedBlocks).length = k
  rw [List.length_append, data.length_usedBlocks, data.length_unusedBlocks]
  have hcount_le_k : data.count ≤ k := by
    rw [← data.length_usedBlocks]
    rw [← data.length_filter_finRange_mem_usedBlocks]
    have hsub : List.Sublist ((List.finRange k).filter (fun b => decide (b ∈ data.usedBlocks))) (List.finRange k) :=
      List.filter_sublist
    have hl : ((List.finRange k).filter (fun b => decide (b ∈ data.usedBlocks))).length
         ≤ (List.finRange k).length := hsub.length_le
    rw [List.length_finRange] at hl
    exact hl
  omega

/-- `allBlocks data` has no duplicates: `usedBlocks` and `unusedBlocks` are
each Nodup, and they're disjoint. -/
theorem EnvData.nodup_allBlocks {k : Nat} (data : EnvData k) :
    data.allBlocks.Nodup := by
  show (data.usedBlocks ++ data.unusedBlocks).Nodup
  rw [List.nodup_append]
  refine ⟨data.nodup_usedBlocks, data.nodup_unusedBlocks, ?_⟩
  intro a ha b hb heq
  -- a ∈ usedBlocks, b ∈ unusedBlocks, a = b ⇒ contradiction (b ∉ usedBlocks).
  subst heq
  have hb'' : a ∈ (List.finRange k).filter (fun b => decide (b ∉ data.usedBlocks)) := hb
  rw [List.mem_filter] at hb''
  obtain ⟨_, hnot⟩ := hb''
  exact absurd ha (of_decide_eq_true hnot)

/-- `Nodup` implies `get` is injective: if `l.get i = l.get j` then `i = j`. -/
theorem List.Nodup.get_inj {α : Type _} {l : List α} (h : l.Nodup)
    {i j : Fin l.length} (heq : l.get i = l.get j) : i = j := by
  -- Suppose i.val ≠ j.val.  Then l contains two indices with the same element,
  -- so countP (· = l.get i) l ≥ 2; but Nodup ⇒ ≤ 1.
  -- Direct induction on l.
  induction l with
  | nil =>
    exact absurd i.isLt (Nat.not_lt_zero i.val)
  | cons x xs ih =>
    -- Goal: i = j where l = x :: xs.
    -- Case on i, j (each is 0 or succ).
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨jv+1, hjlt⟩ =>
      -- l.get 0 = x; l.get (jv+1) = xs.get ⟨jv, _⟩.
      -- heq : x = xs.get ⟨jv, _⟩, but x ∉ xs (Nodup), contradiction.
      exfalso
      have hnotmem : x ∉ xs := (List.nodup_cons.mp h).1
      have hmem : xs.get ⟨jv, Nat.lt_of_succ_lt_succ hjlt⟩ ∈ xs := List.get_mem _ _
      have : x = xs.get ⟨jv, Nat.lt_of_succ_lt_succ hjlt⟩ := heq
      rw [this] at hnotmem
      exact hnotmem hmem
    | ⟨iv+1, hilt⟩, ⟨0, _⟩ =>
      exfalso
      have hnotmem : x ∉ xs := (List.nodup_cons.mp h).1
      have hmem : xs.get ⟨iv, Nat.lt_of_succ_lt_succ hilt⟩ ∈ xs := List.get_mem _ _
      have : xs.get ⟨iv, Nat.lt_of_succ_lt_succ hilt⟩ = x := heq
      rw [← this] at hnotmem
      exact hnotmem hmem
    | ⟨iv+1, hilt⟩, ⟨jv+1, hjlt⟩ =>
      have hxs : xs.Nodup := (List.nodup_cons.mp h).2
      have heq' : xs.get ⟨iv, Nat.lt_of_succ_lt_succ hilt⟩
              = xs.get ⟨jv, Nat.lt_of_succ_lt_succ hjlt⟩ := heq
      have := ih hxs heq'
      have hv : iv = jv := congrArg Fin.val this
      apply Fin.ext
      show iv + 1 = jv + 1
      rw [hv]

/-- The desired construction: extend `data` to a full active-rank environment. -/
def EnvData.toShapeEnv {k : Nat} [NeZero k] (data : EnvData k)
    (_hcount : data.count ≤ activeRank k) : ShapeEnv k (activeRank k) where
  toIndex := fun i =>
    data.allBlocks.get ⟨i.val, by
      rw [data.length_allBlocks]
      have hlt : i.val < activeRank k := i.isLt
      have hak : activeRank k ≤ k := Nat.min_le_left k 8
      exact Nat.lt_of_lt_of_le hlt hak⟩
  injective := by
    intro i j heq
    have hbound : data.allBlocks.length = k := data.length_allBlocks
    have hgg := List.Nodup.get_inj data.nodup_allBlocks heq
    apply Fin.ext
    show i.val = j.val
    have hh : (⟨i.val, _⟩ : Fin data.allBlocks.length).val = (⟨j.val, _⟩ : Fin data.allBlocks.length).val :=
      congrArg Fin.val hgg
    exact hh

/-! ## Part K — eval correspondence: `interpWord ∘ encodeWord = id`

We establish the headline correspondence theorems linking `encodeWord` to the
shape interpretation infrastructure:
* `interpWord_encodeWord`: interpreting an encoded shape word under
  `data.toShapeEnv` recovers the original word.
* `interpNF_encodeWord`: the interpreted NF of `ShapeWord.eval` agrees with
  `H.evalWord`.
* `encodeWord_eval_correspondence`: the packaged headline for length ≤ 8 words.
-/

/-! ### Assignment monotonicity through addFresh / touch / encodeStep / encodeWordAux -/

/-- `addFresh` preserves all existing assignments. -/
theorem EnvData.addFresh_assign_mono {k : Nat} (data : EnvData k) (b : Fin k)
    (hfresh : ∀ j : Fin 8, data.assign j ≠ some b) (hcount : data.count < 8)
    {lbl : Fin 8} {b' : Fin k} (h : data.assign lbl = some b') :
    (data.addFresh b hfresh hcount).assign lbl = some b' := by
  -- addFresh.assign = if lbl = ⟨count,_⟩ then some b else data.assign lbl.
  show (if lbl = ⟨data.count, hcount⟩ then some b else data.assign lbl) = some b'
  by_cases hlbl : lbl = ⟨data.count, hcount⟩
  · -- lbl = new_label.  But data.assign lbl = some b', so lbl.val < data.count
    -- via assign_lt_count.  But lbl.val = data.count by hlbl.  Contradiction.
    exfalso
    have hlbl_val : lbl.val = data.count := by rw [hlbl]
    have hsome : (data.assign lbl).isSome := by rw [h]; rfl
    have hlt : lbl.val < data.count := (data.assign_lt_count lbl).mpr hsome
    rw [hlbl_val] at hlt
    exact Nat.lt_irrefl _ hlt
  · rw [if_neg hlbl]; exact h

/-- `touch` preserves all existing assignments. -/
theorem EnvData.touch_assign_mono {k : Nat} (data : EnvData k) (b : Fin k)
    {lbl_t : Fin 8} {d_t : EnvData k} (h : data.touch b = some (lbl_t, d_t))
    {lbl : Fin 8} {b' : Fin k} (hb : data.assign lbl = some b') :
    d_t.assign lbl = some b' := by
  have hbody : data.touch b =
      if hh : (data.lookup b).isSome then
        some ((data.lookup b).get hh, data)
      else if hcount : data.count < 8 then
        some (⟨data.count, hcount⟩, data.addFresh b
          (EnvData.lookup_none_no_assign data b
            (Option.not_isSome_iff_eq_none.mp hh)) hcount)
      else none := rfl
  rw [hbody] at h
  by_cases hs : (data.lookup b).isSome
  · rw [dif_pos hs] at h
    have hp : ((data.lookup b).get hs, data) = (lbl_t, d_t) := Option.some.inj h
    have hd_t : d_t = data := (Prod.mk.inj hp).2.symm
    rw [hd_t]; exact hb
  · rw [dif_neg hs] at h
    by_cases hc : data.count < 8
    · rw [dif_pos hc] at h
      have hp : ((⟨data.count, hc⟩ : Fin 8),
                     data.addFresh b (EnvData.lookup_none_no_assign data b
                       (Option.not_isSome_iff_eq_none.mp hs)) hc) = (lbl_t, d_t) :=
        Option.some.inj h
      have hd_t : d_t = data.addFresh b _ hc := (Prod.mk.inj hp).2.symm
      rw [hd_t]
      exact data.addFresh_assign_mono b _ hc hb
    · rw [dif_neg hc] at h
      cases h

/-- `touch` records the touched block at the returned label. -/
theorem EnvData.touch_assign_some {k : Nat} (data : EnvData k) (b : Fin k)
    {lbl_t : Fin 8} {d_t : EnvData k} (h : data.touch b = some (lbl_t, d_t)) :
    d_t.assign lbl_t = some b := by
  have hbody : data.touch b =
      if hh : (data.lookup b).isSome then
        some ((data.lookup b).get hh, data)
      else if hcount : data.count < 8 then
        some (⟨data.count, hcount⟩, data.addFresh b
          (EnvData.lookup_none_no_assign data b
            (Option.not_isSome_iff_eq_none.mp hh)) hcount)
      else none := rfl
  rw [hbody] at h
  by_cases hs : (data.lookup b).isSome
  · rw [dif_pos hs] at h
    have hp : ((data.lookup b).get hs, data) = (lbl_t, d_t) := Option.some.inj h
    have hlbl : lbl_t = (data.lookup b).get hs := (Prod.mk.inj hp).1.symm
    have hd_t : d_t = data := (Prod.mk.inj hp).2.symm
    rw [hd_t, hlbl]
    have hlk : data.lookup b = some ((data.lookup b).get hs) := (Option.some_get hs).symm
    exact data.lookup_some_assign b _ hlk
  · rw [dif_neg hs] at h
    by_cases hc : data.count < 8
    · rw [dif_pos hc] at h
      have hp : ((⟨data.count, hc⟩ : Fin 8),
                     data.addFresh b (EnvData.lookup_none_no_assign data b
                       (Option.not_isSome_iff_eq_none.mp hs)) hc) = (lbl_t, d_t) :=
        Option.some.inj h
      have hlbl : lbl_t = ⟨data.count, hc⟩ := (Prod.mk.inj hp).1.symm
      have hd_t : d_t = data.addFresh b _ hc := (Prod.mk.inj hp).2.symm
      rw [hd_t, hlbl]
      show (if (⟨data.count, hc⟩ : Fin 8) = ⟨data.count, hc⟩ then some b
            else data.assign ⟨data.count, hc⟩) = some b
      rw [if_pos rfl]
    · rw [dif_neg hc] at h
      cases h

/-- `encodeStep` preserves all existing assignments. -/
theorem encodeStep_assign_mono {k : Nat} (data : EnvData k) (s : Step k)
    {sw : ShapeStep} {d' : EnvData k} (h : encodeStep data s = some (sw, d'))
    {lbl : Fin 8} {b' : Fin k} (hb : data.assign lbl = some b') :
    d'.assign lbl = some b' := by
  cases s with
  | Ap i =>
    have hbody : encodeStep data (Step.Ap i)
        = (data.touch i).map (fun p => (ShapeStep.Ap p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl_t, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Ap lbl_t, d_t) : ShapeStep × EnvData k) = (sw, d') :=
        Option.some.inj h
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      rw [hd']; exact data.touch_assign_mono i htouch hb
  | Am i =>
    have hbody : encodeStep data (Step.Am i)
        = (data.touch i).map (fun p => (ShapeStep.Am p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl_t, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Am lbl_t, d_t) : ShapeStep × EnvData k) = (sw, d') :=
        Option.some.inj h
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      rw [hd']; exact data.touch_assign_mono i htouch hb
  | Cp i =>
    have hbody : encodeStep data (Step.Cp i)
        = (data.touch i).map (fun p => (ShapeStep.Cp p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl_t, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Cp lbl_t, d_t) : ShapeStep × EnvData k) = (sw, d') :=
        Option.some.inj h
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      rw [hd']; exact data.touch_assign_mono i htouch hb
  | Cm i =>
    have hbody : encodeStep data (Step.Cm i)
        = (data.touch i).map (fun p => (ShapeStep.Cm p.1, p.2)) := rfl
    rw [hbody] at h
    match htouch : data.touch i with
    | none => rw [htouch] at h; cases h
    | some (lbl_t, d_t) =>
      rw [htouch] at h
      have hp : ((ShapeStep.Cm lbl_t, d_t) : ShapeStep × EnvData k) = (sw, d') :=
        Option.some.inj h
      have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
      rw [hd']; exact data.touch_assign_mono i htouch hb

/-- `encodeWordAux` preserves all existing assignments. -/
theorem encodeWordAux_assign_mono {k : Nat} (w : Word k) (data : EnvData k)
    {sw : ShapeWord} {d' : EnvData k} (h : encodeWordAux w data = some (sw, d'))
    {lbl : Fin 8} {b' : Fin k} (hb : data.assign lbl = some b') :
    d'.assign lbl = some b' := by
  induction w generalizing data sw d' with
  | nil =>
    have hbody : encodeWordAux ([] : Word k) data = some ([], data) := rfl
    rw [hbody] at h
    have hp : ([], data) = (sw, d') := Option.some.inj h
    have hd' : d' = data := (Prod.mk.inj hp).2.symm
    rw [hd']; exact hb
  | cons s ss ih =>
    have hbody : encodeWordAux (s :: ss) data
        = (match encodeStep data s with
            | none => none
            | some (sw_h, d_h) =>
              match encodeWordAux ss d_h with
              | none => none
              | some (rest, d_t) => some (sw_h :: rest, d_t)) := rfl
    rw [hbody] at h
    match hstep : encodeStep data s with
    | none => rw [hstep] at h; cases h
    | some (sw_h, d_h) =>
      rw [hstep] at h
      have hred : (match (some (sw_h, d_h) : Option (ShapeStep × EnvData k)) with
                    | none => none
                    | some (sw_h, d_h) =>
                      match encodeWordAux ss d_h with
                      | none => none
                      | some (rest, d_t) => some (sw_h :: rest, d_t))
                = (match encodeWordAux ss d_h with
                    | none => none
                    | some (rest, d_t) => some (sw_h :: rest, d_t)) := rfl
      rw [hred] at h
      match hauxtail : encodeWordAux ss d_h with
      | none => rw [hauxtail] at h; cases h
      | some (sw_t, d_t) =>
        rw [hauxtail] at h
        have hred2 : (match (some (sw_t, d_t) : Option (ShapeWord × EnvData k)) with
                      | none => none
                      | some (rest, d_t) => some (sw_h :: rest, d_t))
                  = some (sw_h :: sw_t, d_t) := rfl
        rw [hred2] at h
        have hp : (sw_h :: sw_t, d_t) = (sw, d') := Option.some.inj h
        have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
        rw [hd']
        have h_h : d_h.assign lbl = some b' := encodeStep_assign_mono data s hstep hb
        exact ih d_h hauxtail h_h

/-! ### Step-level extraction lemmas (label of encodeStep) -/

/-- If `encodeStep d (Step.Ap i) = some (sw, d')`, then `sw = ShapeStep.Ap lbl`
for some `lbl : Fin 8` with `d'.assign lbl = some i`. -/
theorem encodeStep_Ap_assign {k : Nat} (data : EnvData k) (i : Fin k)
    {sw : ShapeStep} {d' : EnvData k}
    (h : encodeStep data (Step.Ap i) = some (sw, d')) :
    ∃ lbl : Fin 8, sw = ShapeStep.Ap lbl ∧ d'.assign lbl = some i := by
  have hbody : encodeStep data (Step.Ap i)
      = (data.touch i).map (fun p => (ShapeStep.Ap p.1, p.2)) := rfl
  rw [hbody] at h
  match htouch : data.touch i with
  | none => rw [htouch] at h; cases h
  | some (lbl_t, d_t) =>
    rw [htouch] at h
    have hp : ((ShapeStep.Ap lbl_t, d_t) : ShapeStep × EnvData k) = (sw, d') :=
      Option.some.inj h
    have hsw : sw = ShapeStep.Ap lbl_t := (Prod.mk.inj hp).1.symm
    have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
    refine ⟨lbl_t, hsw, ?_⟩
    rw [hd']
    exact data.touch_assign_some i htouch

/-- If `encodeStep d (Step.Am i) = some (sw, d')`, then `sw = ShapeStep.Am lbl`
for some `lbl : Fin 8` with `d'.assign lbl = some i`. -/
theorem encodeStep_Am_assign {k : Nat} (data : EnvData k) (i : Fin k)
    {sw : ShapeStep} {d' : EnvData k}
    (h : encodeStep data (Step.Am i) = some (sw, d')) :
    ∃ lbl : Fin 8, sw = ShapeStep.Am lbl ∧ d'.assign lbl = some i := by
  have hbody : encodeStep data (Step.Am i)
      = (data.touch i).map (fun p => (ShapeStep.Am p.1, p.2)) := rfl
  rw [hbody] at h
  match htouch : data.touch i with
  | none => rw [htouch] at h; cases h
  | some (lbl_t, d_t) =>
    rw [htouch] at h
    have hp : ((ShapeStep.Am lbl_t, d_t) : ShapeStep × EnvData k) = (sw, d') :=
      Option.some.inj h
    have hsw : sw = ShapeStep.Am lbl_t := (Prod.mk.inj hp).1.symm
    have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
    refine ⟨lbl_t, hsw, ?_⟩
    rw [hd']
    exact data.touch_assign_some i htouch

/-- If `encodeStep d (Step.Cp i) = some (sw, d')`, then `sw = ShapeStep.Cp lbl`
for some `lbl : Fin 8` with `d'.assign lbl = some i`. -/
theorem encodeStep_Cp_assign {k : Nat} (data : EnvData k) (i : Fin k)
    {sw : ShapeStep} {d' : EnvData k}
    (h : encodeStep data (Step.Cp i) = some (sw, d')) :
    ∃ lbl : Fin 8, sw = ShapeStep.Cp lbl ∧ d'.assign lbl = some i := by
  have hbody : encodeStep data (Step.Cp i)
      = (data.touch i).map (fun p => (ShapeStep.Cp p.1, p.2)) := rfl
  rw [hbody] at h
  match htouch : data.touch i with
  | none => rw [htouch] at h; cases h
  | some (lbl_t, d_t) =>
    rw [htouch] at h
    have hp : ((ShapeStep.Cp lbl_t, d_t) : ShapeStep × EnvData k) = (sw, d') :=
      Option.some.inj h
    have hsw : sw = ShapeStep.Cp lbl_t := (Prod.mk.inj hp).1.symm
    have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
    refine ⟨lbl_t, hsw, ?_⟩
    rw [hd']
    exact data.touch_assign_some i htouch

/-- If `encodeStep d (Step.Cm i) = some (sw, d')`, then `sw = ShapeStep.Cm lbl`
for some `lbl : Fin 8` with `d'.assign lbl = some i`. -/
theorem encodeStep_Cm_assign {k : Nat} (data : EnvData k) (i : Fin k)
    {sw : ShapeStep} {d' : EnvData k}
    (h : encodeStep data (Step.Cm i) = some (sw, d')) :
    ∃ lbl : Fin 8, sw = ShapeStep.Cm lbl ∧ d'.assign lbl = some i := by
  have hbody : encodeStep data (Step.Cm i)
      = (data.touch i).map (fun p => (ShapeStep.Cm p.1, p.2)) := rfl
  rw [hbody] at h
  match htouch : data.touch i with
  | none => rw [htouch] at h; cases h
  | some (lbl_t, d_t) =>
    rw [htouch] at h
    have hp : ((ShapeStep.Cm lbl_t, d_t) : ShapeStep × EnvData k) = (sw, d') :=
      Option.some.inj h
    have hsw : sw = ShapeStep.Cm lbl_t := (Prod.mk.inj hp).1.symm
    have hd' : d' = d_t := (Prod.mk.inj hp).2.symm
    refine ⟨lbl_t, hsw, ?_⟩
    rw [hd']
    exact data.touch_assign_some i htouch

/-! ### count ≤ k bound and Active monotonicity -/

/-- The count is bounded by `k`: the used blocks (each a distinct `Fin k`) are
at most `k` in number. -/
theorem EnvData.count_le_k {k : Nat} (data : EnvData k) : data.count ≤ k := by
  rw [← data.length_usedBlocks]
  rw [← data.length_filter_finRange_mem_usedBlocks]
  have hsub : List.Sublist
      ((List.finRange k).filter (fun b => decide (b ∈ data.usedBlocks))) (List.finRange k) :=
    List.filter_sublist
  have hl : ((List.finRange k).filter (fun b => decide (b ∈ data.usedBlocks))).length
       ≤ (List.finRange k).length := hsub.length_le
  rw [List.length_finRange] at hl
  exact hl

/-- `ShapeWord.Active m sw` upgrades to `ShapeWord.Active m' sw` when `m ≤ m'`. -/
theorem ShapeWord.Active.mono {m m' : Nat} (h : m ≤ m') {sw : ShapeWord}
    (hsw : ShapeWord.Active m sw) : ShapeWord.Active m' sw := by
  intro s hs
  exact ShapeStep.Active.mono h (hsw s hs)

/-- For length-≤8 encoded data, `data.count ≤ activeRank k`. -/
theorem encodeWord_count_le_activeRank {k : Nat} {w : Word k} {sw : ShapeWord}
    {d : EnvData k} (_h : encodeWord w = some (sw, d)) (_hw : w.length ≤ 8) :
    d.count ≤ activeRank k := by
  -- From count_le_k, d.count ≤ k.
  -- From the structure's count_le field, d.count ≤ 8.
  -- activeRank k = min k 8, so d.count ≤ activeRank k iff d.count ≤ k and d.count ≤ 8.
  have hk : d.count ≤ k := d.count_le_k
  have h8 : d.count ≤ 8 := d.count_le
  show d.count ≤ Nat.min k 8
  exact Nat.le_min.mpr ⟨hk, h8⟩

/-! ### Bridge: `data.toShapeEnv.toIndex` recovers the assigned block

The technical bridge between the assignment-based view (`data.assign`) and
the list-based view (`usedBlocks`) that `toShapeEnv` builds upon: for
`lbl : Fin 8` with `data.assign lbl = some b`, the `lbl.val`-th position of
`data.usedBlocks` equals `b`.  Proved via an inductive (shift-parameterized)
lemma on prefix length. -/

/-- The casting function from `Fin r` to `Fin 8` with shift `s`. -/
private def castShift (s r : Nat) (h : s + r ≤ 8) (i : Fin r) : Fin 8 :=
  ⟨s + i.val, by have := Nat.add_lt_add_left i.isLt s; omega⟩

/-- Auxiliary: shift-parameterized lemma.  For shift `s` and length `r` with
`s + r ≤ 8`, the `j`-th element of `((finRange r).map (castShift s r _)).filterMap
data.assign` (for `j < r`, `s + j < data.count`) equals `data.assign ⟨s+j, _⟩` unpacked. -/
private theorem filterMap_assign_shifted_get {k : Nat} (data : EnvData k) :
    ∀ (r : Nat) (s : Nat) (hsr : s + r ≤ 8) (j : Nat) (hj : j < r) (_hjc : s + j < data.count)
      (hh : j < (List.filterMap data.assign
        ((List.finRange r).map (castShift s r hsr))).length),
      ∃ b, data.assign ⟨s + j, by have := Nat.add_lt_add_left hj s; omega⟩ = some b
        ∧ (List.filterMap data.assign
            ((List.finRange r).map (castShift s r hsr))).get ⟨j, hh⟩ = b := by
  intro r
  induction r with
  | zero =>
    intro s _ j hj _ _
    exact absurd hj (Nat.not_lt_zero _)
  | succ r ih =>
    intro s hsr j hj hjc hh
    have hsr' : (s + 1) + r ≤ 8 := by omega
    have hr_succ_le : r ≤ r + 1 := Nat.le_succ r
    -- finRange (r+1) = 0 :: (finRange r).map Fin.succ
    have hfr_eq : (List.finRange (r+1) : List (Fin (r+1)))
        = (0 : Fin (r+1)) :: (List.finRange r).map Fin.succ := List.finRange_succ
    have hslt : s < 8 := by omega
    -- After casting, the head is ⟨s, _⟩ and the tail is the shifted (s+1, r) form.
    have hhead : castShift s (r+1) hsr (0 : Fin (r+1)) = (⟨s, hslt⟩ : Fin 8) := by
      apply Fin.ext
      show s + (0 : Fin (r+1)).val = s
      show s + 0 = s
      omega
    have htail :
        ((List.finRange r).map Fin.succ).map (castShift s (r+1) hsr)
          = (List.finRange r).map (castShift (s+1) r hsr') := by
      rw [List.map_map]
      apply List.ext_getElem
      · simp
      · intro n hn _
        have hnr : n < (List.finRange r).length := by
          have : n < (List.map (castShift s (r+1) hsr ∘ Fin.succ) (List.finRange r)).length := hn
          simpa using this
        simp only [List.getElem_map, Function.comp_apply]
        show castShift s (r+1) hsr (Fin.succ ((List.finRange r)[n]'hnr))
            = castShift (s+1) r hsr' ((List.finRange r)[n]'hnr)
        apply Fin.ext
        show s + (Fin.succ ((List.finRange r)[n]'hnr)).val
            = (s + 1) + ((List.finRange r)[n]'hnr).val
        show s + (((List.finRange r)[n]'hnr).val + 1)
            = (s + 1) + ((List.finRange r)[n]'hnr).val
        omega
    have hmap_eq :
        (List.finRange (r+1)).map (castShift s (r+1) hsr)
          = (⟨s, hslt⟩ : Fin 8)
              :: ((List.finRange r).map (castShift (s+1) r hsr')) := by
      rw [hfr_eq, List.map_cons, hhead, htail]
    -- Case on data.assign ⟨s, _⟩.
    have hs_lt_count : s < data.count := by omega
    have hassign_s_isSome : (data.assign ⟨s, hslt⟩).isSome :=
      (data.assign_lt_count _).mp hs_lt_count
    cases hassign_s : data.assign ⟨s, hslt⟩ with
    | none =>
      exfalso
      rw [hassign_s] at hassign_s_isSome
      cases hassign_s_isSome
    | some b₀ =>
      have hL_eq :
          List.filterMap data.assign ((List.finRange (r+1)).map (castShift s (r+1) hsr))
            = b₀ ::
                List.filterMap data.assign ((List.finRange r).map (castShift (s+1) r hsr')) := by
        rw [hmap_eq]
        rw [List.filterMap_cons_some hassign_s]
      -- We split on j here.
      match j, hj, hjc, hh with
      | 0, hj0, hjc0, hh0 =>
        refine ⟨b₀, ?_, ?_⟩
        · -- data.assign ⟨s + 0, _⟩ = some b₀.
          have hidx : (⟨s + 0, by have := Nat.add_lt_add_left hj0 s; omega⟩ : Fin 8) = ⟨s, hslt⟩ := by
            apply Fin.ext; show s + 0 = s; omega
          rw [hidx]; exact hassign_s
        · -- The get at position 0 of (b₀ :: tail) is b₀.
          show (List.filterMap data.assign
                ((List.finRange (r+1)).map (castShift s (r+1) hsr))).get ⟨0, hh0⟩ = b₀
          rw [List.get_eq_getElem]
          rw [List.getElem_of_eq hL_eq hh0]
          rfl
      | j' + 1, hj_succ, hjc_succ, hh_succ =>
        have hj' : j' < r := Nat.lt_of_succ_lt_succ hj_succ
        have hjc' : (s + 1) + j' < data.count := by
          have : s + (j' + 1) < data.count := hjc_succ
          omega
        have hh_tail : j' < (List.filterMap data.assign
              ((List.finRange r).map (castShift (s+1) r hsr'))).length := by
          have hlen_eq :
              (List.filterMap data.assign ((List.finRange (r+1)).map (castShift s (r+1) hsr))).length
                = (List.filterMap data.assign
                    ((List.finRange r).map (castShift (s+1) r hsr'))).length + 1 := by
            rw [hL_eq, List.length_cons]
          omega
        obtain ⟨b, hb_assign, hb_get⟩ := ih (s+1) hsr' j' hj' hjc' hh_tail
        rw [List.get_eq_getElem] at hb_get
        refine ⟨b, ?_, ?_⟩
        · -- data.assign ⟨s + (j' + 1), _⟩ = some b.
          have hidx : (⟨s + (j' + 1), by have := Nat.add_lt_add_left hj_succ s; omega⟩ : Fin 8)
              = ⟨(s + 1) + j', by have := Nat.add_lt_add_left hj' (s+1); omega⟩ := by
            apply Fin.ext; show s + (j' + 1) = (s + 1) + j'; omega
          rw [hidx]; exact hb_assign
        · -- The get at position j'+1 of (b₀ :: tail) is tail.get j'.
          show (List.filterMap data.assign
                ((List.finRange (r+1)).map (castShift s (r+1) hsr))).get ⟨j' + 1, hh_succ⟩ = b
          rw [List.get_eq_getElem]
          rw [List.getElem_of_eq hL_eq hh_succ]
          rw [List.getElem_cons_succ]
          exact hb_get

/-- Identify the shifted-cast list with shift `0` and length `8` as `finRange 8`. -/
private theorem castShift_zero_finRange_eq :
    (List.finRange 8).map (castShift 0 8 (by omega)) = List.finRange 8 := by
  apply List.ext_getElem
  · simp
  · intro n hn _
    simp only [List.getElem_map]
    show castShift 0 8 _ ((List.finRange 8)[n]) = (List.finRange 8)[n]
    apply Fin.ext
    show 0 + ((List.finRange 8)[n]).val = ((List.finRange 8)[n]).val
    omega

/-- The j-th element of `data.usedBlocks` (for `j < data.count`) is the block
assigned to label `⟨j, _⟩`. -/
theorem EnvData.usedBlocks_get_eq_assign {k : Nat} (data : EnvData k)
    {j : Nat} (hj : j < data.count) {b : Fin k} (h8 : j < 8)
    (hassign : data.assign ⟨j, h8⟩ = some b) :
    data.usedBlocks.get ⟨j, by rw [data.length_usedBlocks]; exact hj⟩ = b := by
  have hs0 : (0 : Nat) + 8 ≤ 8 := by omega
  have hjr : j < 8 := h8
  have hjcs : 0 + j < data.count := by omega
  -- The shifted-list at s=0 reduces to finRange 8.
  have hmap_eq := castShift_zero_finRange_eq
  -- After filterMap, the shifted version equals usedBlocks.
  have hub_eq : data.usedBlocks
      = List.filterMap data.assign ((List.finRange 8).map (castShift 0 8 hs0)) := by
    show (List.finRange 8).filterMap data.assign
        = List.filterMap data.assign ((List.finRange 8).map (castShift 0 8 hs0))
    rw [hmap_eq]
  -- Length of the shifted filterMap = data.count.
  have hh_len : j < (List.filterMap data.assign
      ((List.finRange 8).map (castShift 0 8 hs0))).length := by
    rw [← hub_eq]
    rw [data.length_usedBlocks]
    exact hj
  obtain ⟨b', hb_assign, hb_get⟩ := filterMap_assign_shifted_get data 8 0 hs0 j hjr hjcs hh_len
  -- hb_assign : data.assign ⟨0 + j, _⟩ = some b'.
  have heq : (⟨0 + j, by have := Nat.add_lt_add_left hjr 0; omega⟩ : Fin 8) = ⟨j, h8⟩ := by
    apply Fin.ext; show 0 + j = j; omega
  rw [heq] at hb_assign
  have hb_eq : b' = b := by
    have : some b' = some b := by rw [← hb_assign, hassign]
    exact Option.some.inj this
  rw [← hb_eq]
  -- Goal: data.usedBlocks.get ⟨j, _⟩ = b'.
  -- We have hb_get : (shifted filterMap).get ⟨j, hh_len⟩ = b'.
  -- And usedBlocks = shifted filterMap (by hub_eq).
  show data.usedBlocks.get ⟨j, _⟩ = b'
  rw [List.get_eq_getElem]
  rw [List.get_eq_getElem] at hb_get
  -- Now apply hub_eq.symm to go from shifted to usedBlocks.
  have hub_eq' :
      List.filterMap data.assign ((List.finRange 8).map (castShift 0 8 hs0))
        = data.usedBlocks := hub_eq.symm
  rw [List.getElem_of_eq hub_eq' hh_len] at hb_get
  exact hb_get

/-- The crucial bridge: for an assigned label `lbl`, `toShapeEnv`'s `toIndex`
sends `lbl` to its assigned block. -/
theorem EnvData.toIndex_of_assign {k : Nat} [NeZero k] (data : EnvData k)
    (hcount : data.count ≤ activeRank k)
    {lbl : Fin 8} {b : Fin k} (hassign : data.assign lbl = some b)
    (hlt : lbl.val < activeRank k) :
    (data.toShapeEnv hcount).toIndex ⟨lbl.val, hlt⟩ = b := by
  -- toIndex i := data.allBlocks.get ⟨i.val, _⟩.
  -- allBlocks = usedBlocks ++ unusedBlocks.
  -- For i.val < data.count = usedBlocks.length, this is usedBlocks.get ⟨i.val, _⟩.
  -- Then by usedBlocks_get_eq_assign, this equals b.
  show data.allBlocks.get ⟨lbl.val, _⟩ = b
  -- First, lbl.val < data.count (from assign_lt_count).
  have hlbl_lt_count : lbl.val < data.count := by
    have hsome : (data.assign lbl).isSome := by rw [hassign]; rfl
    exact (data.assign_lt_count lbl).mpr hsome
  have hlbl_lt_used : lbl.val < data.usedBlocks.length := by
    rw [data.length_usedBlocks]; exact hlbl_lt_count
  show (data.usedBlocks ++ data.unusedBlocks).get ⟨lbl.val, _⟩ = b
  rw [List.get_eq_getElem]
  rw [List.getElem_append_left hlbl_lt_used]
  -- Goal: data.usedBlocks[lbl.val] = b.
  have hused := data.usedBlocks_get_eq_assign hlbl_lt_count lbl.isLt hassign
  rw [List.get_eq_getElem] at hused
  exact hused

/-! ### Main theorems: `interpWord ∘ encodeWord` recovers the input word -/

/-- Helper: under `data` produced by `encodeWordAux w data₀ = some (sw, data)`, the
shape word `sw` interprets under `data.toShapeEnv` back to `w`.

This is the engineering core: the labels in `sw` were generated during encoding,
and after the encoding process completes, the final `data` records each label's
assignment.  Combined with monotonicity (the assignment from a step is preserved
through subsequent steps), the toShapeEnv recovers the original word. -/
private theorem encodeWordAux_interpWord {k : Nat} [NeZero k] (w : Word k) :
    ∀ (data₀ : EnvData k) (sw : ShapeWord) (data : EnvData k)
      (_henc : encodeWordAux w data₀ = some (sw, data))
      (hcount : data.count ≤ activeRank k),
      (data.toShapeEnv hcount).interpWord sw = some w := by
  induction w with
  | nil =>
    intro data₀ sw data henc hcount
    have hbody : encodeWordAux ([] : Word k) data₀ = some ([], data₀) := rfl
    rw [hbody] at henc
    have hp : ([], data₀) = (sw, data) := Option.some.inj henc
    have hsw : sw = [] := (Prod.mk.inj hp).1.symm
    subst hsw
    show (data.toShapeEnv hcount).interpWord ([] : ShapeWord) = some ([] : Word k)
    rfl
  | cons s ss ih =>
    intro data₀ sw data henc hcount
    have hbody : encodeWordAux (s :: ss) data₀
        = (match encodeStep data₀ s with
            | none => none
            | some (sw_h, d_h) =>
              match encodeWordAux ss d_h with
              | none => none
              | some (rest, d_t) => some (sw_h :: rest, d_t)) := rfl
    rw [hbody] at henc
    match hstep : encodeStep data₀ s with
    | none => rw [hstep] at henc; cases henc
    | some (sw_h, d_h) =>
      rw [hstep] at henc
      have hred : (match (some (sw_h, d_h) : Option (ShapeStep × EnvData k)) with
                    | none => none
                    | some (sw_h, d_h) =>
                      match encodeWordAux ss d_h with
                      | none => none
                      | some (rest, d_t) => some (sw_h :: rest, d_t))
                = (match encodeWordAux ss d_h with
                    | none => none
                    | some (rest, d_t) => some (sw_h :: rest, d_t)) := rfl
      rw [hred] at henc
      match hauxtail : encodeWordAux ss d_h with
      | none => rw [hauxtail] at henc; cases henc
      | some (sw_t, d_t) =>
        rw [hauxtail] at henc
        have hred2 : (match (some (sw_t, d_t) : Option (ShapeWord × EnvData k)) with
                      | none => none
                      | some (rest, d_t) => some (sw_h :: rest, d_t))
                  = some (sw_h :: sw_t, d_t) := rfl
        rw [hred2] at henc
        have hp : (sw_h :: sw_t, d_t) = (sw, data) := Option.some.inj henc
        have hsw : sw = sw_h :: sw_t := (Prod.mk.inj hp).1.symm
        have hd : data = d_t := (Prod.mk.inj hp).2.symm
        subst hsw; subst hd
        cases s with
        | Ap i =>
          obtain ⟨lbl, hsw_h, h_assign_dh⟩ := encodeStep_Ap_assign data₀ i hstep
          subst hsw_h
          have h_assign_data : data.assign lbl = some i :=
            encodeWordAux_assign_mono ss d_h hauxtail h_assign_dh
          have ih_tail : (data.toShapeEnv hcount).interpWord sw_t = some ss :=
            ih d_h sw_t data hauxtail hcount
          have hlbl_lt_count : lbl.val < data.count := by
            have hsome : (data.assign lbl).isSome := by rw [h_assign_data]; rfl
            exact (data.assign_lt_count lbl).mpr hsome
          have hlbl_lt_active : lbl.val < activeRank k :=
            Nat.lt_of_lt_of_le hlbl_lt_count hcount
          have htoIndex : (data.toShapeEnv hcount).toIndex ⟨lbl.val, hlbl_lt_active⟩ = i :=
            data.toIndex_of_assign hcount h_assign_data hlbl_lt_active
          show (data.toShapeEnv hcount).interpWord (ShapeStep.Ap lbl :: sw_t)
                = some (Step.Ap i :: ss)
          have hinterp : (data.toShapeEnv hcount).interpStep (ShapeStep.Ap lbl)
              = some (Step.Ap i) := by
            show (if h : lbl.val < activeRank k
                  then some (Step.Ap ((data.toShapeEnv hcount).toIndex ⟨lbl.val, h⟩))
                  else none) = some (Step.Ap i)
            rw [dif_pos hlbl_lt_active, htoIndex]
          show (match (data.toShapeEnv hcount).interpStep (ShapeStep.Ap lbl) with
                  | none => none
                  | some t => ((data.toShapeEnv hcount).interpWord sw_t).map (fun rest => t :: rest))
                = some (Step.Ap i :: ss)
          rw [hinterp, ih_tail]
          rfl
        | Am i =>
          obtain ⟨lbl, hsw_h, h_assign_dh⟩ := encodeStep_Am_assign data₀ i hstep
          subst hsw_h
          have h_assign_data : data.assign lbl = some i :=
            encodeWordAux_assign_mono ss d_h hauxtail h_assign_dh
          have ih_tail : (data.toShapeEnv hcount).interpWord sw_t = some ss :=
            ih d_h sw_t data hauxtail hcount
          have hlbl_lt_count : lbl.val < data.count := by
            have hsome : (data.assign lbl).isSome := by rw [h_assign_data]; rfl
            exact (data.assign_lt_count lbl).mpr hsome
          have hlbl_lt_active : lbl.val < activeRank k :=
            Nat.lt_of_lt_of_le hlbl_lt_count hcount
          have htoIndex : (data.toShapeEnv hcount).toIndex ⟨lbl.val, hlbl_lt_active⟩ = i :=
            data.toIndex_of_assign hcount h_assign_data hlbl_lt_active
          show (data.toShapeEnv hcount).interpWord (ShapeStep.Am lbl :: sw_t)
                = some (Step.Am i :: ss)
          have hinterp : (data.toShapeEnv hcount).interpStep (ShapeStep.Am lbl)
              = some (Step.Am i) := by
            show (if h : lbl.val < activeRank k
                  then some (Step.Am ((data.toShapeEnv hcount).toIndex ⟨lbl.val, h⟩))
                  else none) = some (Step.Am i)
            rw [dif_pos hlbl_lt_active, htoIndex]
          show (match (data.toShapeEnv hcount).interpStep (ShapeStep.Am lbl) with
                  | none => none
                  | some t => ((data.toShapeEnv hcount).interpWord sw_t).map (fun rest => t :: rest))
                = some (Step.Am i :: ss)
          rw [hinterp, ih_tail]
          rfl
        | Cp i =>
          obtain ⟨lbl, hsw_h, h_assign_dh⟩ := encodeStep_Cp_assign data₀ i hstep
          subst hsw_h
          have h_assign_data : data.assign lbl = some i :=
            encodeWordAux_assign_mono ss d_h hauxtail h_assign_dh
          have ih_tail : (data.toShapeEnv hcount).interpWord sw_t = some ss :=
            ih d_h sw_t data hauxtail hcount
          have hlbl_lt_count : lbl.val < data.count := by
            have hsome : (data.assign lbl).isSome := by rw [h_assign_data]; rfl
            exact (data.assign_lt_count lbl).mpr hsome
          have hlbl_lt_active : lbl.val < activeRank k :=
            Nat.lt_of_lt_of_le hlbl_lt_count hcount
          have htoIndex : (data.toShapeEnv hcount).toIndex ⟨lbl.val, hlbl_lt_active⟩ = i :=
            data.toIndex_of_assign hcount h_assign_data hlbl_lt_active
          show (data.toShapeEnv hcount).interpWord (ShapeStep.Cp lbl :: sw_t)
                = some (Step.Cp i :: ss)
          have hinterp : (data.toShapeEnv hcount).interpStep (ShapeStep.Cp lbl)
              = some (Step.Cp i) := by
            show (if h : lbl.val < activeRank k
                  then some (Step.Cp ((data.toShapeEnv hcount).toIndex ⟨lbl.val, h⟩))
                  else none) = some (Step.Cp i)
            rw [dif_pos hlbl_lt_active, htoIndex]
          show (match (data.toShapeEnv hcount).interpStep (ShapeStep.Cp lbl) with
                  | none => none
                  | some t => ((data.toShapeEnv hcount).interpWord sw_t).map (fun rest => t :: rest))
                = some (Step.Cp i :: ss)
          rw [hinterp, ih_tail]
          rfl
        | Cm i =>
          obtain ⟨lbl, hsw_h, h_assign_dh⟩ := encodeStep_Cm_assign data₀ i hstep
          subst hsw_h
          have h_assign_data : data.assign lbl = some i :=
            encodeWordAux_assign_mono ss d_h hauxtail h_assign_dh
          have ih_tail : (data.toShapeEnv hcount).interpWord sw_t = some ss :=
            ih d_h sw_t data hauxtail hcount
          have hlbl_lt_count : lbl.val < data.count := by
            have hsome : (data.assign lbl).isSome := by rw [h_assign_data]; rfl
            exact (data.assign_lt_count lbl).mpr hsome
          have hlbl_lt_active : lbl.val < activeRank k :=
            Nat.lt_of_lt_of_le hlbl_lt_count hcount
          have htoIndex : (data.toShapeEnv hcount).toIndex ⟨lbl.val, hlbl_lt_active⟩ = i :=
            data.toIndex_of_assign hcount h_assign_data hlbl_lt_active
          show (data.toShapeEnv hcount).interpWord (ShapeStep.Cm lbl :: sw_t)
                = some (Step.Cm i :: ss)
          have hinterp : (data.toShapeEnv hcount).interpStep (ShapeStep.Cm lbl)
              = some (Step.Cm i) := by
            show (if h : lbl.val < activeRank k
                  then some (Step.Cm ((data.toShapeEnv hcount).toIndex ⟨lbl.val, h⟩))
                  else none) = some (Step.Cm i)
            rw [dif_pos hlbl_lt_active, htoIndex]
          show (match (data.toShapeEnv hcount).interpStep (ShapeStep.Cm lbl) with
                  | none => none
                  | some t => ((data.toShapeEnv hcount).interpWord sw_t).map (fun rest => t :: rest))
                = some (Step.Cm i :: ss)
          rw [hinterp, ih_tail]
          rfl

/-- Interpreting the encoded shape word under `toShapeEnv` recovers the original word. -/
theorem interpWord_encodeWord {k : Nat} [NeZero k] {w : Word k} {sw : ShapeWord}
    {data : EnvData k} (henc : encodeWord w = some (sw, data))
    (hcount : data.count ≤ activeRank k) :
    (data.toShapeEnv hcount).interpWord sw = some w :=
  encodeWordAux_interpWord w (EnvData.empty k) sw data henc hcount

/-- The interpreted shape NF of `ShapeWord.eval encodedShapeWord` equals `H.evalWord w`. -/
theorem interpNF_encodeWord {k : Nat} [NeZero k] {w : Word k} {sw : ShapeWord}
    {data : EnvData k} (henc : encodeWord w = some (sw, data))
    (hcount : data.count ≤ activeRank k) :
    (data.toShapeEnv hcount).interpNF (ShapeWord.eval sw) = H.evalWord w := by
  have hinterp : (data.toShapeEnv hcount).interpWord sw = some w :=
    interpWord_encodeWord henc hcount
  have hactive_count : ShapeWord.Active data.count sw := encodeWord_active henc
  have hactive_rank : ShapeWord.Active (activeRank k) sw :=
    hactive_count.mono hcount
  exact (data.toShapeEnv hcount).interpWord_evalCorrespondence hactive_rank hinterp

/-- Headline correspondence for words of length ≤ 8: encodeWord succeeds, produces
an active shape word of the same length, whose interpretation under toShapeEnv
recovers both the original word and its H-eval. -/
theorem encodeWord_eval_correspondence {k : Nat} [NeZero k] (w : Word k) (hw : w.length ≤ 8) :
    ∃ sw : ShapeWord, ∃ data : EnvData k, ∃ hcount : data.count ≤ activeRank k,
      encodeWord w = some (sw, data)
        ∧ sw.length = w.length
        ∧ ShapeWord.Active (activeRank k) sw
        ∧ (data.toShapeEnv hcount).interpWord sw = some w
        ∧ (data.toShapeEnv hcount).interpNF (ShapeWord.eval sw) = H.evalWord w := by
  obtain ⟨sw, data, henc, hlen, _hcount_w, hactive_count⟩ := encodeWord_some_of_length_le_8 w hw
  have hcount : data.count ≤ activeRank k := encodeWord_count_le_activeRank henc hw
  refine ⟨sw, data, hcount, henc, hlen, ?_, ?_, ?_⟩
  · exact hactive_count.mono hcount
  · exact interpWord_encodeWord henc hcount
  · exact interpNF_encodeWord henc hcount

/-! ## Part K — shape endpoint of an actual word (canon v2)

These wrap `encodeWord` + `ShapeWord.eval` + `ShapeNF.canon` (resp.
`ShapeNF.reduceMod n`) into a total function on `Word k`, falling back to
`shapeZ.canon` when `encodeWord` fails (only possible when `w.length > 8`).
For length-≤8 inputs, the packaged lemmas extract the `encodeWord` data and
rewrite to the canonical endpoint of `ShapeWord.eval sw`. -/

/-- The canonical shape endpoint of an actual word in the infinite cover,
computed via `encodeWord` + `canon` (v2). Falls back to `shapeZ.canon` if
`encodeWord` fails (only when `w.length > 8`). -/
def shapeEndpointInfOfWord {k : Nat} [NeZero k] (w : Word k) : ShapeNF :=
  match encodeWord w with
  | some (sw, _) => (ShapeWord.eval sw).canon
  | none => shapeZ.canon

/-- The canonical shape endpoint of an actual word mod `n`. -/
def shapeEndpointModOfWord {k : Nat} [NeZero k] (n : Nat) (w : Word k) : ShapeNF :=
  match encodeWord w with
  | some (sw, _) => ((ShapeWord.eval sw).reduceMod n).canon
  | none => (shapeZ.reduceMod n).canon

/-- Unfold: when `encodeWord w = some (sw, data)`,
`shapeEndpointInfOfWord w = (ShapeWord.eval sw).canon`. -/
theorem shapeEndpointInfOfWord_eq {k : Nat} [NeZero k] {w : Word k}
    {sw : ShapeWord} {data : EnvData k}
    (henc : encodeWord w = some (sw, data)) :
    shapeEndpointInfOfWord w = (ShapeWord.eval sw).canon := by
  unfold shapeEndpointInfOfWord
  rw [henc]

/-- Unfold: when `encodeWord w = some (sw, data)`,
`shapeEndpointModOfWord n w = ((ShapeWord.eval sw).reduceMod n).canon`. -/
theorem shapeEndpointModOfWord_eq {k : Nat} [NeZero k] {n : Nat} {w : Word k}
    {sw : ShapeWord} {data : EnvData k}
    (henc : encodeWord w = some (sw, data)) :
    shapeEndpointModOfWord n w = ((ShapeWord.eval sw).reduceMod n).canon := by
  unfold shapeEndpointModOfWord
  rw [henc]

/-- Length-≤8 packaged version: extracts the `encodeWord_eval_correspondence`
data and applies `shapeEndpointInfOfWord_eq`. -/
theorem shapeEndpointInfOfWord_eq_interpNF_canon {k : Nat} [NeZero k]
    {w : Word k} (hw : w.length ≤ 8) :
    ∃ sw : ShapeWord, ∃ data : EnvData k,
      encodeWord w = some (sw, data)
        ∧ sw.length = w.length
        ∧ ShapeWord.Active (activeRank k) sw
        ∧ shapeEndpointInfOfWord w = (ShapeWord.eval sw).canon := by
  obtain ⟨sw, data, _hcount, henc, hlen, hactive, _, _⟩ :=
    encodeWord_eval_correspondence w hw
  exact ⟨sw, data, henc, hlen, hactive, shapeEndpointInfOfWord_eq henc⟩

/-- Length-≤8 packaged version (mod `n`): extracts the
`encodeWord_eval_correspondence` data and applies `shapeEndpointModOfWord_eq`. -/
theorem shapeEndpointModOfWord_eq_interpNF_canon {k : Nat} [NeZero k] {n : Nat}
    {w : Word k} (hw : w.length ≤ 8) :
    ∃ sw : ShapeWord, ∃ data : EnvData k,
      encodeWord w = some (sw, data)
        ∧ sw.length = w.length
        ∧ ShapeWord.Active (activeRank k) sw
        ∧ shapeEndpointModOfWord n w = ((ShapeWord.eval sw).reduceMod n).canon := by
  obtain ⟨sw, data, _hcount, henc, hlen, hactive, _, _⟩ :=
    encodeWord_eval_correspondence w hw
  exact ⟨sw, data, henc, hlen, hactive, shapeEndpointModOfWord_eq henc⟩

/-- Nonzero (a, c) pairs from a ShapeNF (matches the filter in canon). -/
def ShapeNF.nonzeroPairs (x : ShapeNF) : List (Int × Int) :=
  ((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
    (fun p => decide (p ≠ (0, 0)))

/-- Nonzero (a, c) pairs from an H k value. -/
def H.nonzeroPairs {k : Nat} (h : H k) : List (Int × Int) :=
  ((List.finRange k).map (fun j => (h.a j, h.c j))).filter
    (fun p => decide (p ≠ (0, 0)))

/-- For active-supported `x`, an inactive shape label has both `a` and `c` zero. -/
private theorem activeSupport_pair_inactive {m : Nat} {x : ShapeNF}
    (hx : x.activeSupport m) {l : ShapeLabel} (hl : ¬ l.val < m) :
    (x.a l, x.c l) = (0, 0) := by
  have := hx l (Nat.le_of_not_lt hl)
  rw [this.1, this.2]

/-- The H-side at j NOT in env's image (no active i₀ ∈ Fin 8 with env.toIndex ⟨i₀.val⟩ = j)
gives pair (0, 0), for active-supported x. -/
theorem interpNF_pair_outside_image {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {x : ShapeNF} (hx : x.activeSupport m) {j : Fin k}
    (hj : ∀ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ ≠ j) :
    (env.interpNF x).a j = 0 ∧ (env.interpNF x).c j = 0 := by
  refine ⟨?_, ?_⟩
  · show sumFinInt 8 (fun i => if env.toIndex8 i = j then x.a i else 0) = 0
    apply sumFinInt_eq_zero
    intro i
    by_cases hi : i.val < m
    · rw [env.toIndex8_active hi]
      by_cases heq : env.toIndex ⟨i.val, hi⟩ = j
      · exact absurd heq (hj i hi)
      · rw [if_neg heq]
    · have : x.a i = 0 := (hx i (Nat.le_of_not_lt hi)).1
      by_cases heq : env.toIndex8 i = j
      · rw [if_pos heq, this]
      · rw [if_neg heq]
  · show sumFinInt 8 (fun i => if env.toIndex8 i = j then x.c i else 0) = 0
    apply sumFinInt_eq_zero
    intro i
    by_cases hi : i.val < m
    · rw [env.toIndex8_active hi]
      by_cases heq : env.toIndex ⟨i.val, hi⟩ = j
      · exact absurd heq (hj i hi)
      · rw [if_neg heq]
    · have : x.c i = 0 := (hx i (Nat.le_of_not_lt hi)).2
      by_cases heq : env.toIndex8 i = j
      · rw [if_pos heq, this]
      · rw [if_neg heq]

/-- The "active labels in Fin 8" sublist: labels with `l.val < m`. -/
def activeFin8 (m : Nat) : List ShapeLabel :=
  (List.finRange 8).filter (fun i => decide (i.val < m))

/-- Membership in `activeFin8 m` implies `l.val < m`. -/
theorem activeFin8_mem {m : Nat} {l : ShapeLabel} (h : l ∈ activeFin8 m) :
    l.val < m := by
  rw [activeFin8, List.mem_filter] at h
  exact of_decide_eq_true h.2

/-- Membership of l ∈ Fin 8 in activeFin8 m iff l.val < m. -/
theorem mem_activeFin8 {m : Nat} {l : ShapeLabel} :
    l ∈ activeFin8 m ↔ l.val < m := by
  rw [activeFin8, List.mem_filter]
  constructor
  · intro ⟨_, h⟩; exact of_decide_eq_true h
  · intro h; exact ⟨List.mem_finRange l, decide_eq_true h⟩

/-- `activeFin8 m` has no duplicates. -/
theorem activeFin8_nodup (m : Nat) : (activeFin8 m).Nodup :=
  List.Nodup.filter' _ (List.nodup_finRange 8)

/-- The "blocks in env's active image" sublist: blocks j ∈ Fin k that have an active
preimage under env.toIndex. -/
def envActiveImage {k m : Nat} [NeZero k] (env : ShapeEnv k m) : List (Fin k) :=
  (List.finRange k).filter
    (fun j => decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j))

theorem envActiveImage_nodup {k m : Nat} [NeZero k] (env : ShapeEnv k m) :
    (envActiveImage env).Nodup :=
  List.Nodup.filter' _ (List.nodup_finRange k)

theorem mem_envActiveImage {k m : Nat} [NeZero k] (env : ShapeEnv k m) {j : Fin k} :
    j ∈ envActiveImage env ↔
      ∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j := by
  rw [envActiveImage, List.mem_filter]
  constructor
  · intro ⟨_, h⟩; exact of_decide_eq_true h
  · intro h; exact ⟨List.mem_finRange j, decide_eq_true h⟩

/-- The "active blocks" list: env.toIndex applied to each active Fin 8 label.
Built with `pmap` to thread the `l.val < m` hypothesis. -/
def activeBlockList {k m : Nat} [NeZero k] (env : ShapeEnv k m) : List (Fin k) :=
  (activeFin8 m).pmap
    (fun l (h : l.val < m) => env.toIndex ⟨l.val, h⟩)
    (fun _ hl => activeFin8_mem hl)

theorem mem_activeBlockList {k m : Nat} [NeZero k] (env : ShapeEnv k m) {j : Fin k} :
    j ∈ activeBlockList env ↔
      ∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j := by
  unfold activeBlockList
  rw [List.mem_pmap]
  constructor
  · intro ⟨l, hl, heq⟩
    exact ⟨l, activeFin8_mem hl, heq⟩
  · intro ⟨i, h, heq⟩
    refine ⟨i, ?_, heq⟩
    exact mem_activeFin8.mpr h

/-- `activeBlockList env` and `envActiveImage env` have the same members. -/
theorem activeBlockList_mem_iff_envActiveImage {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) (j : Fin k) :
    j ∈ activeBlockList env ↔ j ∈ envActiveImage env := by
  rw [mem_activeBlockList, mem_envActiveImage]

/-- `activeBlockList env` has no duplicates: env.toIndex is injective on Fin m,
and active Fin 8 labels are distinct in their value.val. -/
theorem activeBlockList_nodup {k m : Nat} [NeZero k] (env : ShapeEnv k m) :
    (activeBlockList env).Nodup := by
  -- Direct induction on (activeFin8 m).
  unfold activeBlockList
  -- Define the pmap result as a function of L and a property witness H.
  suffices h : ∀ (L : List ShapeLabel) (H : ∀ l, l ∈ L → l.val < m),
      L.Nodup → (L.pmap (fun l (h : l.val < m) => env.toIndex ⟨l.val, h⟩) H).Nodup by
    exact h _ _ (activeFin8_nodup m)
  intro L H hnd
  induction L with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih =>
    rw [List.pmap_cons, List.nodup_cons]
    constructor
    · -- env.toIndex ⟨hd.val, _⟩ ∉ pmap ... tl
      intro hmem
      rw [List.mem_pmap] at hmem
      obtain ⟨l, hl_in_tl, heq⟩ := hmem
      -- env.toIndex ⟨l.val, _⟩ = env.toIndex ⟨hd.val, _⟩
      have hl_pos : l.val < m := H l (List.mem_cons_of_mem _ hl_in_tl)
      have hd_pos : hd.val < m := H hd (List.mem_cons_self)
      have hinj := env.injective ⟨l.val, hl_pos⟩ ⟨hd.val, hd_pos⟩ heq
      have hval : l.val = hd.val := by
        have := congrArg Fin.val hinj; exact this
      have hl_eq_hd : l = hd := Fin.ext hval
      rw [List.nodup_cons] at hnd
      exact hnd.1 (hl_eq_hd ▸ hl_in_tl)
    · -- recursion
      rw [List.nodup_cons] at hnd
      exact ih (fun l hl => H l (List.mem_cons_of_mem _ hl)) hnd.2

/-- `activeBlockList env` is a permutation of `envActiveImage env`. -/
theorem activeBlockList_perm_envActiveImage {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) :
    (activeBlockList env).Perm (envActiveImage env) := by
  apply List.perm_iff_count.mpr
  intro j
  rw [(activeBlockList_nodup env).count, (envActiveImage_nodup env).count]
  by_cases hj : j ∈ activeBlockList env
  · rw [if_pos hj]
    rw [if_pos ((activeBlockList_mem_iff_envActiveImage env j).mp hj)]
  · rw [if_neg hj]
    rw [if_neg (fun habs => hj ((activeBlockList_mem_iff_envActiveImage env j).mpr habs))]

/-- **The main perm theorem.** For active-supported x and any env, the H-side
nonzero pairs are a permutation of the shape-side nonzero pairs. -/
theorem interpNF_nonzeroPairs_perm {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {x : ShapeNF} (hx : x.activeSupport m) :
    ((env.interpNF x).nonzeroPairs).Perm (x.nonzeroPairs) := by
  apply List.perm_iff_count.mpr
  intro p
  by_cases hp : p = (0, 0)
  · -- p = (0, 0): both filtered lists exclude (0, 0).
    subst hp
    unfold H.nonzeroPairs ShapeNF.nonzeroPairs
    -- count (0, 0) (filter ... map) = 0 since filter removes (0, 0).
    have h1 : List.count ((0:Int), (0:Int))
        (((List.finRange k).map (fun j => ((env.interpNF x).a j, (env.interpNF x).c j))).filter
          (fun p => decide (p ≠ (0, 0)))) = 0 := by
      apply List.count_eq_zero.mpr
      intro hmem
      rw [List.mem_filter] at hmem
      have := of_decide_eq_true hmem.2
      exact this rfl
    have h2 : List.count ((0:Int), (0:Int))
        (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
          (fun p => decide (p ≠ (0, 0)))) = 0 := by
      apply List.count_eq_zero.mpr
      intro hmem
      rw [List.mem_filter] at hmem
      have := of_decide_eq_true hmem.2
      exact this rfl
    rw [h1, h2]
  · -- p ≠ (0, 0): apply count_filter, then count_map, then countP rewriting.
    unfold H.nonzeroPairs ShapeNF.nonzeroPairs
    have hfilter_p : decide (p ≠ (0, 0)) = true := decide_eq_true hp
    rw [List.count_filter (l := ((List.finRange k).map (fun j => ((env.interpNF x).a j, (env.interpNF x).c j)))) hfilter_p,
        List.count_filter (l := ((List.finRange 8).map (fun l => (x.a l, x.c l)))) hfilter_p]
    -- Now: count p ((List.finRange k).map ...) = count p ((List.finRange 8).map ...)
    rw [List.count_eq_countP, List.count_eq_countP]
    rw [List.countP_map, List.countP_map]
    -- countP ((· == p) ∘ f) (List.finRange k) = countP ((· == p) ∘ g) (List.finRange 8)
    show List.countP (fun j : Fin k => ((env.interpNF x).a j, (env.interpNF x).c j) == p)
            (List.finRange k)
       = List.countP (fun l : ShapeLabel => (x.a l, x.c l) == p) (List.finRange 8)
    -- The plan: decompose both sides into "active" + "complement" using countP_eq_countP_filter_add,
    -- then complement contributes 0, then the active parts are equal via env.toIndex bijection.
    -- LHS: split via Q_h = "j in env's active image"
    have hLHS_split := List.countP_eq_countP_filter_add (List.finRange k)
      (p := fun j : Fin k => ((env.interpNF x).a j, (env.interpNF x).c j) == p)
      (q := fun j : Fin k =>
        decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j))
    have hRHS_split := List.countP_eq_countP_filter_add (List.finRange 8)
      (p := fun l : ShapeLabel => (x.a l, x.c l) == p)
      (q := fun l : ShapeLabel => decide (l.val < m))
    -- The "complement" parts are 0:
    have hLHS_compl_zero : List.countP
        (fun j : Fin k => ((env.interpNF x).a j, (env.interpNF x).c j) == p)
        ((List.finRange k).filter (fun j => ! decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j))) = 0 := by
      apply List.countP_eq_zero.mpr
      intro j hj
      rw [List.mem_filter] at hj
      have hbang := hj.2
      have hno_witness : ¬ ∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j := by
        intro hex
        rw [decide_eq_true hex] at hbang
        simp at hbang
      have hpair := interpNF_pair_outside_image env hx (fun i h heq => hno_witness ⟨i, h, heq⟩)
      simp only [hpair.1, hpair.2]
      intro hbeq
      have : ((0 : Int), (0 : Int)) = p := by
        have := beq_iff_eq.mp hbeq
        exact this
      exact hp this.symm
    have hRHS_compl_zero : List.countP
        (fun l : ShapeLabel => (x.a l, x.c l) == p)
        ((List.finRange 8).filter (fun l => ! decide (l.val < m))) = 0 := by
      apply List.countP_eq_zero.mpr
      intro l hl
      rw [List.mem_filter] at hl
      have hbang := hl.2
      have hnot_active : ¬ l.val < m := by
        intro hlt
        rw [decide_eq_true hlt] at hbang
        simp at hbang
      have hpair := activeSupport_pair_inactive hx hnot_active
      rw [hpair]
      intro hbeq
      have : ((0 : Int), (0 : Int)) = p := beq_iff_eq.mp hbeq
      exact hp this.symm
    rw [hLHS_split, hRHS_split, hLHS_compl_zero, hRHS_compl_zero, Nat.add_zero, Nat.add_zero]
    -- Now: countP P (active image filter) = countP P' (active labels filter)
    -- Both filtered sublists equal activeBlockList env (perm-wise) and activeFin8 m respectively.
    -- We use the perm: (List.finRange k).filter Q == envActiveImage env ~ activeBlockList env.
    have hLHS_eq_image :
        ((List.finRange k).filter (fun j => decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j)))
          = envActiveImage env := rfl
    have hRHS_eq_active :
        ((List.finRange 8).filter (fun l : ShapeLabel => decide (l.val < m))) = activeFin8 m := rfl
    rw [hLHS_eq_image, hRHS_eq_active]
    -- LHS: countP P (envActiveImage env) = countP P (activeBlockList env) (perm)
    have hLHS_countP := (activeBlockList_perm_envActiveImage env).symm.countP_eq
      (p := fun j : Fin k => ((env.interpNF x).a j, (env.interpNF x).c j) == p)
    rw [hLHS_countP]
    -- Now countP P (activeBlockList env)
    -- activeBlockList env = (activeFin8 m).pmap (fun l h => env.toIndex ⟨l.val, h⟩) ...
    show List.countP (fun j : Fin k => ((env.interpNF x).a j, (env.interpNF x).c j) == p)
            (activeBlockList env)
       = List.countP (fun l : ShapeLabel => (x.a l, x.c l) == p) (activeFin8 m)
    unfold activeBlockList
    rw [List.countP_pmap]
    -- countP via attach: (activeFin8 m).attach.countP (fun ⟨l, h⟩ => P (env.toIndex ⟨l.val, ...⟩))
    -- Rewrite the inner predicate via value-extraction, then countP_attach.
    have hrw : (fun (a : { x // x ∈ activeFin8 m }) =>
        ((env.interpNF x).a (env.toIndex ⟨a.val.val, activeFin8_mem a.property⟩),
          (env.interpNF x).c (env.toIndex ⟨a.val.val, activeFin8_mem a.property⟩)) == p)
      = (fun (a : { x // x ∈ activeFin8 m }) => ((x.a a.val, x.c a.val) == p)) := by
      funext ⟨l, hl⟩
      have h_l : l.val < m := activeFin8_mem hl
      have hva := env.interpNF_active_value_a hx h_l
      have hvc := env.interpNF_active_value_c hx h_l
      rw [hva, hvc]
    rw [hrw]
    -- Now: countP (fun a => (x.a a.val, x.c a.val) == p) (activeFin8 m).attach
    --    = countP (fun l => (x.a l, x.c l) == p) (activeFin8 m)
    -- This is essentially countP_attach with p_lambda = (fun l => (x.a l, x.c l) == p).
    exact List.countP_attach (l := activeFin8 m)
      (p := fun l : ShapeLabel => (x.a l, x.c l) == p)

/-- Auxiliary: if two shape NFs have the same sortedPairs of nonzero (a,c) AND same z,
then their canons are equal. (Re-statement of the file-private `canon_eq_of_sorted_eq`
from RedShapeCert.) -/
private theorem canon_eq_of_sortedPairs_eq {x y : ShapeNF}
    (h : sortPairs x.nonzeroPairs = sortPairs y.nonzeroPairs)
    (hz : x.z = y.z) : x.canon = y.canon := by
  -- Unfold canon: it's a structure record with three fields.
  show
    ({ a := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
                  (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.1
            | none => 0,
        c := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
                  (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.2
            | none => 0,
        z := x.z } : ShapeNF) =
      { a := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
                  (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.1
            | none => 0,
        c := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
                  (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.2
            | none => 0,
        z := y.z }
  rw [show (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => decide (p ≠ (0, 0)))) = x.nonzeroPairs from rfl,
      show (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
        (fun p => decide (p ≠ (0, 0)))) = y.nonzeroPairs from rfl]
  rw [h, hz]

/-- `x.activeSupport m` propagates through `reduceMod n`. -/
theorem ShapeNF.activeSupport_reduceMod {m n : Nat} {x : ShapeNF}
    (hx : x.activeSupport m) : (x.reduceMod n).activeSupport m := by
  intro i hi
  obtain ⟨ha, hc⟩ := hx i hi
  refine ⟨?_, ?_⟩
  · show Int.emod (x.a i) n = 0
    rw [ha]; exact Int.zero_emod _
  · show Int.emod (x.c i) n = 0
    rw [hc]; exact Int.zero_emod _

/-- For active-supported `x` and any `j : Fin k`, the H-side a-coord at j of
`env.interpNF (x.reduceMod n)` equals `((env.interpNF x).a j).emod n`. -/
theorem interpNF_reduceMod_a {k m n : Nat} [NeZero k]
    (env : ShapeEnv k m) {x : ShapeNF} (hx : x.activeSupport m) (j : Fin k) :
    ((env.interpNF x).a j).emod n = (env.interpNF (x.reduceMod n)).a j := by
  by_cases hex : ∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j
  · obtain ⟨i, h, heq⟩ := hex
    -- LHS = (x.a i).emod n, RHS = (x.reduceMod n).a i = Int.emod (x.a i) n.
    subst heq
    rw [env.interpNF_active_value_a hx h]
    have h_red : (x.reduceMod n).activeSupport m := ShapeNF.activeSupport_reduceMod hx
    have := env.interpNF_active_value_a h_red (i₀ := i) h
    show (x.a i).emod n = (env.interpNF (x.reduceMod n)).a (env.toIndex ⟨i.val, h⟩)
    rw [this]
    rfl
  · -- LHS = 0.emod n = 0, RHS = 0.
    have h_red : (x.reduceMod n).activeSupport m := ShapeNF.activeSupport_reduceMod hx
    have hpair_x := interpNF_pair_outside_image env hx
                    (fun i h heq => hex ⟨i, h, heq⟩)
    have hpair_r := interpNF_pair_outside_image env h_red
                    (fun i h heq => hex ⟨i, h, heq⟩)
    rw [hpair_x.1, hpair_r.1]
    rfl

/-- For active-supported `x` and any `j : Fin k`, the H-side c-coord at j of
`env.interpNF (x.reduceMod n)` equals `((env.interpNF x).c j).emod n`. -/
theorem interpNF_reduceMod_c {k m n : Nat} [NeZero k]
    (env : ShapeEnv k m) {x : ShapeNF} (hx : x.activeSupport m) (j : Fin k) :
    ((env.interpNF x).c j).emod n = (env.interpNF (x.reduceMod n)).c j := by
  by_cases hex : ∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j
  · obtain ⟨i, h, heq⟩ := hex
    subst heq
    rw [env.interpNF_active_value_c hx h]
    have h_red : (x.reduceMod n).activeSupport m := ShapeNF.activeSupport_reduceMod hx
    have := env.interpNF_active_value_c h_red (i₀ := i) h
    show (x.c i).emod n = (env.interpNF (x.reduceMod n)).c (env.toIndex ⟨i.val, h⟩)
    rw [this]
    rfl
  · have h_red : (x.reduceMod n).activeSupport m := ShapeNF.activeSupport_reduceMod hx
    have hpair_x := interpNF_pair_outside_image env hx
                    (fun i h heq => hex ⟨i, h, heq⟩)
    have hpair_r := interpNF_pair_outside_image env h_red
                    (fun i h heq => hex ⟨i, h, heq⟩)
    rw [hpair_x.2, hpair_r.2]
    rfl

/-! ### Sum-over-Fin-k vs Fin-8 carry equality for active-supported x

The strategy: rewrite both sides as foldr-sums, split by image/complement, and use
the fact that f 0 = 0 plus the activeFin8/activeBlockList perm. -/

/-- Sum of `(· + ·)` foldr of a list of 0s is 0. -/
private theorem foldr_add_replicate_zero (n : Nat) :
    (List.replicate n (0 : Int)).foldr (· + ·) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (0 + (List.replicate n (0 : Int)).foldr (· + ·) 0 : Int) = 0
    rw [ih]; rfl

/-- foldr (· + ·) 0 of a list with all-zero elements is 0. -/
private theorem foldr_add_zero_of_all_zero (l : List Int)
    (h : ∀ x ∈ l, x = 0) : l.foldr (· + ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    show (hd + tl.foldr (· + ·) 0 : Int) = 0
    rw [h hd (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- Perm.foldr_eq for (· + ·) with init 0 on Int — using commutativity. -/
private theorem perm_foldr_add (l₁ l₂ : List Int) (h : l₁.Perm l₂) :
    l₁.foldr (· + ·) 0 = l₂.foldr (· + ·) 0 := by
  apply h.foldr_eq'
  intro x _ y _ z
  -- Goal: y + (x + z) = x + (y + z)
  rw [← Int.add_assoc, ← Int.add_assoc, Int.add_comm y x]

/-- For active-supported `x` and any `f : Int → Int` with `f 0 = 0`,
`sumFinInt k (fun j => f ((env.interpNF x).a j)) = sumFinInt 8 (fun i => f (x.a i))`. -/
theorem sumFinInt_interpNF_a {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {x : ShapeNF} (hx : x.activeSupport m)
    (f : Int → Int) (hf : f 0 = 0) :
    sumFinInt k (fun j => f ((env.interpNF x).a j))
      = sumFinInt 8 (fun i => f (x.a i)) := by
  -- Plan: split both Fin k and Fin 8 sums into "active part" + "rest = 0".
  -- LHS: split Fin k by Q := "j ∈ env's active image"; rest is 0 since f((interp x).a j) = f 0 = 0.
  -- The active part is a perm of the pmap'd active labels, giving sum over active i of f(x.a i).
  -- RHS: split Fin 8 by Q' := "i active"; inactive part is 0 since x.a i = 0 ⟹ f(x.a i) = 0.
  -- Active part = sum over active i of f(x.a i).
  -- Both sums equal sum over active i of f(x.a i). Equal.
  show ((List.finRange k).map (fun j => f ((env.interpNF x).a j))).foldr (· + ·) 0
       = ((List.finRange 8).map (fun i => f (x.a i))).foldr (· + ·) 0
  -- Step 1: rewrite LHS via filter_append_perm and foldr_append.
  have hLHS_perm : (List.finRange k).Perm
      (((List.finRange k).filter (fun j : Fin k =>
           decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j)))
        ++ ((List.finRange k).filter (fun j : Fin k =>
            !decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j)))) :=
    (List.filter_append_perm _ _).symm
  have hRHS_perm : (List.finRange 8).Perm
      (((List.finRange 8).filter (fun i : ShapeLabel => decide (i.val < m)))
        ++ ((List.finRange 8).filter (fun i : ShapeLabel => !decide (i.val < m)))) :=
    (List.filter_append_perm _ _).symm
  -- Step 2: apply map (preserves perm).
  have hLHS_mapped : ((List.finRange k).map (fun j => f ((env.interpNF x).a j))).Perm
      ((((List.finRange k).filter (fun j : Fin k =>
           decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j))).map
            (fun j => f ((env.interpNF x).a j)))
        ++ (((List.finRange k).filter (fun j : Fin k =>
            !decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j))).map
            (fun j => f ((env.interpNF x).a j)))) := by
    have := hLHS_perm.map (fun j => f ((env.interpNF x).a j))
    rw [List.map_append] at this
    exact this
  have hRHS_mapped : ((List.finRange 8).map (fun i => f (x.a i))).Perm
      ((((List.finRange 8).filter (fun i : ShapeLabel => decide (i.val < m))).map
            (fun i => f (x.a i)))
        ++ (((List.finRange 8).filter (fun i : ShapeLabel => !decide (i.val < m))).map
            (fun i => f (x.a i)))) := by
    have := hRHS_perm.map (fun i => f (x.a i))
    rw [List.map_append] at this
    exact this
  rw [perm_foldr_add _ _ hLHS_mapped, perm_foldr_add _ _ hRHS_mapped]
  rw [List.foldr_append, List.foldr_append]
  -- Step 3: complement parts (¬Q, ¬Q') sum to 0.
  have hLHS_compl_zero : (((List.finRange k).filter (fun j : Fin k =>
        !decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j))).map
        (fun j => f ((env.interpNF x).a j))).foldr (· + ·) 0 = 0 := by
    apply foldr_add_zero_of_all_zero
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨j, hj, hveq⟩ := hv
    rw [List.mem_filter] at hj
    have hbang := hj.2
    have hno : ¬ ∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j := by
      intro hex
      rw [decide_eq_true hex] at hbang
      simp at hbang
    have hpair := interpNF_pair_outside_image env hx
                  (fun i h heq => hno ⟨i, h, heq⟩)
    rw [← hveq, hpair.1, hf]
  have hRHS_compl_zero : (((List.finRange 8).filter (fun i : ShapeLabel =>
        !decide (i.val < m))).map (fun i => f (x.a i))).foldr (· + ·) 0 = 0 := by
    apply foldr_add_zero_of_all_zero
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨i, hi, hveq⟩ := hv
    rw [List.mem_filter] at hi
    have hbang := hi.2
    have hnot_active : ¬ i.val < m := by
      intro hlt
      rw [decide_eq_true hlt] at hbang
      simp at hbang
    have hxa := (hx i (Nat.le_of_not_lt hnot_active)).1
    rw [← hveq, hxa, hf]
  -- foldr_append above produced foldr a (· + ·) (foldr b (· + ·) 0).
  -- Use hLHS_compl_zero and hRHS_compl_zero to substitute the inner 0.
  rw [hLHS_compl_zero, hRHS_compl_zero]
  -- Step 4: relate the "active" parts.
  -- LHS active part: foldr over filter Q where Q is "j in env's image".
  -- RHS active part: foldr over activeFin8 m (= filter "i active").
  show (((List.finRange k).filter (fun j : Fin k =>
           decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j))).map
        (fun j => f ((env.interpNF x).a j))).foldr (· + ·) 0
     = (((List.finRange 8).filter (fun i : ShapeLabel => decide (i.val < m))).map
        (fun i => f (x.a i))).foldr (· + ·) 0
  -- The Q-filter equals envActiveImage env, the Q'-filter equals activeFin8 m.
  have h_envImg : ((List.finRange k).filter
      (fun j : Fin k =>
        decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j)))
      = envActiveImage env := rfl
  have h_actF8 : ((List.finRange 8).filter (fun i : ShapeLabel => decide (i.val < m)))
      = activeFin8 m := rfl
  rw [h_envImg, h_actF8]
  -- LHS = foldr ((envActiveImage env).map (fun j => f ((env.interpNF x).a j))) (· + ·) 0
  -- By perm activeBlockList ~ envActiveImage, this equals foldr ((activeBlockList env).map ...) (· + ·) 0.
  have hLHS_perm2 : ((envActiveImage env).map (fun j => f ((env.interpNF x).a j))).Perm
      ((activeBlockList env).map (fun j => f ((env.interpNF x).a j))) :=
    ((activeBlockList_perm_envActiveImage env).symm).map _
  rw [perm_foldr_add _ _ hLHS_perm2]
  -- Now activeBlockList env = (activeFin8 m).pmap ...
  -- map over pmap: extract via attach.
  show ((activeBlockList env).map (fun j => f ((env.interpNF x).a j))).foldr (· + ·) 0
     = ((activeFin8 m).map (fun i => f (x.a i))).foldr (· + ·) 0
  unfold activeBlockList
  rw [List.pmap_eq_map_attach, List.map_map]
  -- foldr ((map ... attach) ++ same)
  -- Use that map of pmap rewrites via attach; the inner function evaluated on (l, hl) gives f((interp x).a (env.toIndex ⟨l.val, _⟩)) = f (x.a l).
  have hrw : (fun (a : { x // x ∈ activeFin8 m }) => f ((env.interpNF x).a
      (env.toIndex ⟨a.val.val, activeFin8_mem a.property⟩)))
      = (fun (a : { x // x ∈ activeFin8 m }) => f (x.a a.val)) := by
    funext ⟨l, hl⟩
    have h_l : l.val < m := activeFin8_mem hl
    rw [env.interpNF_active_value_a hx h_l]
  show (((activeFin8 m).attach).map
      ((fun j => f ((env.interpNF x).a j)) ∘ (fun (a : { x // x ∈ activeFin8 m }) =>
        env.toIndex ⟨a.val.val, activeFin8_mem a.property⟩))).foldr (· + ·) 0
      = ((activeFin8 m).map (fun i => f (x.a i))).foldr (· + ·) 0
  show (((activeFin8 m).attach).map
      (fun (a : { x // x ∈ activeFin8 m }) =>
        f ((env.interpNF x).a (env.toIndex ⟨a.val.val, activeFin8_mem a.property⟩)))).foldr (· + ·) 0
      = ((activeFin8 m).map (fun i => f (x.a i))).foldr (· + ·) 0
  rw [hrw]
  -- Now: foldr ((attach.map (fun a => f (x.a a.val))) ...) = foldr ((finRange.map (fun l => f (x.a l))) ...)
  show (((activeFin8 m).attach).map (fun (a : { x // x ∈ activeFin8 m }) => f (x.a a.val))).foldr (· + ·) 0
      = ((activeFin8 m).map (fun i => f (x.a i))).foldr (· + ·) 0
  -- attach.map (fun a => g a.val) = map g ...
  -- This is the relation: l.attach.map (fun ⟨a, h⟩ => g a) = l.map g.
  have : ((activeFin8 m).attach).map (fun (a : { x // x ∈ activeFin8 m }) => f (x.a a.val))
       = (activeFin8 m).map (fun i => f (x.a i)) := by
    rw [List.attach_map_val (l := activeFin8 m) (f := fun i => f (x.a i))]
  rw [this]

/-- Analogous for the c-coord. -/
theorem sumFinInt_interpNF_c {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {x : ShapeNF} (hx : x.activeSupport m)
    (f : Int → Int) (hf : f 0 = 0) :
    sumFinInt k (fun j => f ((env.interpNF x).c j))
      = sumFinInt 8 (fun i => f (x.c i)) := by
  show ((List.finRange k).map (fun j => f ((env.interpNF x).c j))).foldr (· + ·) 0
       = ((List.finRange 8).map (fun i => f (x.c i))).foldr (· + ·) 0
  have hLHS_perm : (List.finRange k).Perm
      (((List.finRange k).filter (fun j : Fin k =>
           decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j)))
        ++ ((List.finRange k).filter (fun j : Fin k =>
            !decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j)))) :=
    (List.filter_append_perm _ _).symm
  have hRHS_perm : (List.finRange 8).Perm
      (((List.finRange 8).filter (fun i : ShapeLabel => decide (i.val < m)))
        ++ ((List.finRange 8).filter (fun i : ShapeLabel => !decide (i.val < m)))) :=
    (List.filter_append_perm _ _).symm
  have hLHS_mapped : ((List.finRange k).map (fun j => f ((env.interpNF x).c j))).Perm
      ((((List.finRange k).filter (fun j : Fin k =>
           decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j))).map
            (fun j => f ((env.interpNF x).c j)))
        ++ (((List.finRange k).filter (fun j : Fin k =>
            !decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j))).map
            (fun j => f ((env.interpNF x).c j)))) := by
    have := hLHS_perm.map (fun j => f ((env.interpNF x).c j))
    rw [List.map_append] at this
    exact this
  have hRHS_mapped : ((List.finRange 8).map (fun i => f (x.c i))).Perm
      ((((List.finRange 8).filter (fun i : ShapeLabel => decide (i.val < m))).map
            (fun i => f (x.c i)))
        ++ (((List.finRange 8).filter (fun i : ShapeLabel => !decide (i.val < m))).map
            (fun i => f (x.c i)))) := by
    have := hRHS_perm.map (fun i => f (x.c i))
    rw [List.map_append] at this
    exact this
  rw [perm_foldr_add _ _ hLHS_mapped, perm_foldr_add _ _ hRHS_mapped]
  rw [List.foldr_append, List.foldr_append]
  have hLHS_compl_zero : (((List.finRange k).filter (fun j : Fin k =>
        !decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j))).map
        (fun j => f ((env.interpNF x).c j))).foldr (· + ·) 0 = 0 := by
    apply foldr_add_zero_of_all_zero
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨j, hj, hveq⟩ := hv
    rw [List.mem_filter] at hj
    have hbang := hj.2
    have hno : ¬ ∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j := by
      intro hex
      rw [decide_eq_true hex] at hbang
      simp at hbang
    have hpair := interpNF_pair_outside_image env hx
                  (fun i h heq => hno ⟨i, h, heq⟩)
    rw [← hveq, hpair.2, hf]
  have hRHS_compl_zero : (((List.finRange 8).filter (fun i : ShapeLabel =>
        !decide (i.val < m))).map (fun i => f (x.c i))).foldr (· + ·) 0 = 0 := by
    apply foldr_add_zero_of_all_zero
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨i, hi, hveq⟩ := hv
    rw [List.mem_filter] at hi
    have hbang := hi.2
    have hnot_active : ¬ i.val < m := by
      intro hlt
      rw [decide_eq_true hlt] at hbang
      simp at hbang
    have hxc := (hx i (Nat.le_of_not_lt hnot_active)).2
    rw [← hveq, hxc, hf]
  rw [hLHS_compl_zero, hRHS_compl_zero]
  show (((List.finRange k).filter (fun j : Fin k =>
           decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j))).map
        (fun j => f ((env.interpNF x).c j))).foldr (· + ·) 0
     = (((List.finRange 8).filter (fun i : ShapeLabel => decide (i.val < m))).map
        (fun i => f (x.c i))).foldr (· + ·) 0
  have h_envImg : ((List.finRange k).filter
      (fun j : Fin k =>
        decide (∃ (i : Fin 8) (h : i.val < m), env.toIndex ⟨i.val, h⟩ = j)))
      = envActiveImage env := rfl
  have h_actF8 : ((List.finRange 8).filter (fun i : ShapeLabel => decide (i.val < m)))
      = activeFin8 m := rfl
  rw [h_envImg, h_actF8]
  have hLHS_perm2 : ((envActiveImage env).map (fun j => f ((env.interpNF x).c j))).Perm
      ((activeBlockList env).map (fun j => f ((env.interpNF x).c j))) :=
    ((activeBlockList_perm_envActiveImage env).symm).map _
  rw [perm_foldr_add _ _ hLHS_perm2]
  show ((activeBlockList env).map (fun j => f ((env.interpNF x).c j))).foldr (· + ·) 0
     = ((activeFin8 m).map (fun i => f (x.c i))).foldr (· + ·) 0
  unfold activeBlockList
  rw [List.pmap_eq_map_attach, List.map_map]
  have hrw : (fun (a : { x // x ∈ activeFin8 m }) => f ((env.interpNF x).c
      (env.toIndex ⟨a.val.val, activeFin8_mem a.property⟩)))
      = (fun (a : { x // x ∈ activeFin8 m }) => f (x.c a.val)) := by
    funext ⟨l, hl⟩
    have h_l : l.val < m := activeFin8_mem hl
    rw [env.interpNF_active_value_c hx h_l]
  show (((activeFin8 m).attach).map
      ((fun j => f ((env.interpNF x).c j)) ∘ (fun (a : { x // x ∈ activeFin8 m }) =>
        env.toIndex ⟨a.val.val, activeFin8_mem a.property⟩))).foldr (· + ·) 0
      = ((activeFin8 m).map (fun i => f (x.c i))).foldr (· + ·) 0
  show (((activeFin8 m).attach).map
      (fun (a : { x // x ∈ activeFin8 m }) =>
        f ((env.interpNF x).c (env.toIndex ⟨a.val.val, activeFin8_mem a.property⟩)))).foldr (· + ·) 0
      = ((activeFin8 m).map (fun i => f (x.c i))).foldr (· + ·) 0
  rw [hrw]
  show (((activeFin8 m).attach).map (fun (a : { x // x ∈ activeFin8 m }) => f (x.c a.val))).foldr (· + ·) 0
      = ((activeFin8 m).map (fun i => f (x.c i))).foldr (· + ·) 0
  have : ((activeFin8 m).attach).map (fun (a : { x // x ∈ activeFin8 m }) => f (x.c a.val))
       = (activeFin8 m).map (fun i => f (x.c i)) := by
    rw [List.attach_map_val (l := activeFin8 m) (f := fun i => f (x.c i))]
  rw [this]

/-- **Generic canon equality under interpretation.** If two active-supported shape NFs
interpret to the same `H k` value (under possibly different envs), their canons agree. -/
theorem ShapeNF.canon_eq_of_interpNF_eq {k m : Nat} [NeZero k]
    (env₁ env₂ : ShapeEnv k m) {x y : ShapeNF}
    (hx : ShapeNF.activeSupport m x) (hy : ShapeNF.activeSupport m y)
    (h : env₁.interpNF x = env₂.interpNF y) :
    x.canon = y.canon := by
  -- Strategy: relate x.nonzeroPairs and y.nonzeroPairs via the H value's nonzeroPairs.
  -- 1. x.nonzeroPairs ~ (env₁.interpNF x).nonzeroPairs (by perm theorem; reverse direction)
  -- 2. (env₁.interpNF x).nonzeroPairs = (env₂.interpNF y).nonzeroPairs (by h)
  -- 3. (env₂.interpNF y).nonzeroPairs ~ y.nonzeroPairs (by perm theorem)
  -- Transitivity gives x.nonzeroPairs ~ y.nonzeroPairs.
  have hperm_x : (x.nonzeroPairs).Perm ((env₁.interpNF x).nonzeroPairs) :=
    (interpNF_nonzeroPairs_perm env₁ hx).symm
  have hperm_y : ((env₂.interpNF y).nonzeroPairs).Perm (y.nonzeroPairs) :=
    interpNF_nonzeroPairs_perm env₂ hy
  have heq_h : (env₁.interpNF x).nonzeroPairs = (env₂.interpNF y).nonzeroPairs := by
    rw [h]
  have hperm_xy : (x.nonzeroPairs).Perm (y.nonzeroPairs) := by
    have := hperm_x.trans (heq_h ▸ hperm_y)
    exact this
  -- Apply sortPairs perm-invariance and canon_eq_of_sortedPairs_eq.
  have hsort : sortPairs x.nonzeroPairs = sortPairs y.nonzeroPairs :=
    sortPairs_eq_of_perm hperm_xy
  have hz : x.z = y.z := by
    have := congrArg H.z h
    have hx_z : (env₁.interpNF x).z = x.z := rfl
    have hy_z : (env₂.interpNF y).z = y.z := rfl
    rw [← hx_z, ← hy_z, this]
  exact canon_eq_of_sortedPairs_eq hsort hz

/-! ## Part L — Mod variant: `reduce ∘ interpNF` commutes with `reduceMod`

For active-supported `x`, `lift (reduce k n (env.interpNF x)) = env.interpNF (x.reduceMod n)`.
Then the mod variant follows from the infinite variant applied to `x.reduceMod n`
and `y.reduceMod n`. -/

/-- **Lift-reduce commutes with reduceMod**: for active-supported `x`,
`lift (reduce k n (env.interpNF x)) = env.interpNF (x.reduceMod n)`. -/
theorem lift_reduce_interpNF_eq_interpNF_reduceMod {k m n : Nat} [NeZero k] [NeZero n]
    (env : ShapeEnv k m) {x : ShapeNF} (hx : x.activeSupport m) :
    lift (reduce k n (env.interpNF x)) = env.interpNF (x.reduceMod n) := by
  apply H.ext
  · funext j
    -- (lift (reduce ...)).a j = ((reduce ...).a j .val : Int) = ((env.interpNF x).a j).emod n
    show ((intToFin n ((env.interpNF x).a j)).val : Int) = (env.interpNF (x.reduceMod n)).a j
    rw [intToFin_val_int]
    exact interpNF_reduceMod_a env hx j
  · funext j
    show ((intToFin n ((env.interpNF x).c j)).val : Int) = (env.interpNF (x.reduceMod n)).c j
    rw [intToFin_val_int]
    exact interpNF_reduceMod_c env hx j
  · -- (lift (reduce ...)).z = (x.reduceMod n).z = (env.interpNF (x.reduceMod n)).z
    show ((intToFin n ((env.interpNF x).z +
            sumFinInt k (fun j => ((env.interpNF x).a j).ediv n) -
            sumFinInt k (fun j => ((env.interpNF x).c j).ediv n))).val : Int)
       = (env.interpNF (x.reduceMod n)).z
    rw [intToFin_val_int]
    -- (env.interpNF x).z = x.z by interpNF def.
    -- sumFinInt k = sumFinInt 8 by sumFinInt_interpNF_a/c (with f := · ediv n).
    have hez : (env.interpNF x).z = x.z := rfl
    rw [hez]
    have h_sum_a := sumFinInt_interpNF_a env hx (fun v => v.ediv n) (Int.zero_ediv _)
    have h_sum_c := sumFinInt_interpNF_c env hx (fun v => v.ediv n) (Int.zero_ediv _)
    rw [h_sum_a, h_sum_c]
    -- Goal: (x.z + sumFinInt 8 (... a-ediv ...) - sumFinInt 8 (... c-ediv ...)).emod n
    --     = (env.interpNF (x.reduceMod n)).z
    -- (env.interpNF (x.reduceMod n)).z = (x.reduceMod n).z = (x.z + foldr a-ediv - foldr c-ediv).emod n.
    show (x.z + sumFinInt 8 (fun i => (x.a i).ediv n)
           - sumFinInt 8 (fun i => (x.c i).ediv n)).emod n
       = (env.interpNF (x.reduceMod n)).z
    have hrz : (env.interpNF (x.reduceMod n)).z = (x.reduceMod n).z := rfl
    rw [hrz]
    -- (x.reduceMod n).z = Int.emod (x.z + foldr a-ediv - foldr c-ediv) n.
    show (x.z + sumFinInt 8 (fun i => (x.a i).ediv n)
           - sumFinInt 8 (fun i => (x.c i).ediv n)).emod n
       = Int.emod (x.z
            + (List.finRange 8).foldr (fun i acc => Int.ediv (x.a i) n + acc) 0
            - (List.finRange 8).foldr (fun i acc => Int.ediv (x.c i) n + acc) 0) n
    rw [shapeFoldr_eq_sumFinInt, shapeFoldr_eq_sumFinInt]

/-- **Mod variant of the canon equality theorem.** If two active-supported shape NFs
have interpretations (under possibly different envs) that reduce to the same `X k n`
value, then their `reduceMod n`-canons agree. -/
theorem ShapeNF.canon_reduceMod_eq_of_reduce_interpNF_eq {k m n : Nat} [NeZero k] [NeZero n]
    (env₁ env₂ : ShapeEnv k m) {x y : ShapeNF}
    (hx : ShapeNF.activeSupport m x) (hy : ShapeNF.activeSupport m y)
    (h : reduce k n (env₁.interpNF x) = reduce k n (env₂.interpNF y)) :
    (x.reduceMod n).canon = (y.reduceMod n).canon := by
  -- Apply lift to both sides of h.
  have h_lift : lift (reduce k n (env₁.interpNF x)) = lift (reduce k n (env₂.interpNF y)) := by
    rw [h]
  -- Substitute the lift-reduce-interpNF lemma.
  rw [lift_reduce_interpNF_eq_interpNF_reduceMod env₁ hx,
      lift_reduce_interpNF_eq_interpNF_reduceMod env₂ hy] at h_lift
  -- Now h_lift : env₁.interpNF (x.reduceMod n) = env₂.interpNF (y.reduceMod n).
  -- Apply the infinite canon equality theorem to x.reduceMod n and y.reduceMod n.
  exact ShapeNF.canon_eq_of_interpNF_eq env₁ env₂
    (ShapeNF.activeSupport_reduceMod hx) (ShapeNF.activeSupport_reduceMod hy) h_lift

/-! ## Part M — word-level shape endpoint equalities

Word-level wrappers around `ShapeNF.canon_eq_of_interpNF_eq` (infinite cover) and
`ShapeNF.canon_reduceMod_eq_of_reduce_interpNF_eq` (mod `n`).  Convert a
finite-cover word equality `evalWord k n u = evalWord k n v` into a shape
endpoint equality. -/

/-- If two length-≤8 black words evaluate to the same `X k n` value, their
shape endpoints mod `n` agree. -/
theorem shapeEndpointMod_eq_of_evalWord_eq {k n : Nat} [NeZero k] [NeZero n]
    {u v : Word k} (hu : u.length ≤ 8) (hv : v.length ≤ 8)
    (h : evalWord k n u = evalWord k n v) :
    shapeEndpointModOfWord n u = shapeEndpointModOfWord n v := by
  obtain ⟨sw_u, data_u, hcount_u, henc_u, _hlen_u, hactive_u, _hinterpWord_u, hinterpNF_u⟩ :=
    encodeWord_eval_correspondence u hu
  obtain ⟨sw_v, data_v, hcount_v, henc_v, _hlen_v, hactive_v, _hinterpWord_v, hinterpNF_v⟩ :=
    encodeWord_eval_correspondence v hv
  -- Lift the finite equality to a `reduce`-equality on the cover side.
  have hreduce : reduce k n (H.evalWord u) = reduce k n (H.evalWord v) := by
    rw [reduce_evalWord, reduce_evalWord]; exact h
  -- Rewrite both H.evalWord terms via the interpNF correspondence.
  rw [← hinterpNF_u, ← hinterpNF_v] at hreduce
  -- Active-support hypotheses for the eval'd shape words.
  have hactive_eval_u : ShapeNF.activeSupport (activeRank k) (ShapeWord.eval sw_u) :=
    ShapeWord.eval_activeSupport hactive_u
  have hactive_eval_v : ShapeNF.activeSupport (activeRank k) (ShapeWord.eval sw_v) :=
    ShapeWord.eval_activeSupport hactive_v
  -- Apply the mod canon equality theorem.
  have hcanon : ((ShapeWord.eval sw_u).reduceMod n).canon
              = ((ShapeWord.eval sw_v).reduceMod n).canon :=
    ShapeNF.canon_reduceMod_eq_of_reduce_interpNF_eq
      (data_u.toShapeEnv hcount_u) (data_v.toShapeEnv hcount_v)
      hactive_eval_u hactive_eval_v hreduce
  -- Unfold shapeEndpointModOfWord on both sides via henc_u, henc_v.
  rw [shapeEndpointModOfWord_eq henc_u, shapeEndpointModOfWord_eq henc_v]
  exact hcanon

/-- If two words with combined length ≤ 8 evaluate to the same `X k n` value
for some `n ≥ 17`, their infinite-cover shape endpoints agree. -/
theorem shapeEndpointInf_eq_of_evalWord_eq_large {k n : Nat} [NeZero k] [NeZero n]
    (hn : 17 ≤ n) {u v : Word k}
    (hlen : u.length + v.length ≤ 8)
    (h : evalWord k n u = evalWord k n v) :
    shapeEndpointInfOfWord u = shapeEndpointInfOfWord v := by
  -- Lift the finite equality to a cover equality via the large-`n` transfer.
  have hH : H.evalWord u = H.evalWord v :=
    H.evalWord_eq_of_reduce_evalWord_eq_large hn hlen h
  -- Derive individual length bounds from the combined bound.
  have hu : u.length ≤ 8 := by omega
  have hv : v.length ≤ 8 := by omega
  obtain ⟨sw_u, data_u, hcount_u, henc_u, _hlen_u, hactive_u, _hinterpWord_u, hinterpNF_u⟩ :=
    encodeWord_eval_correspondence u hu
  obtain ⟨sw_v, data_v, hcount_v, henc_v, _hlen_v, hactive_v, _hinterpWord_v, hinterpNF_v⟩ :=
    encodeWord_eval_correspondence v hv
  -- Rewrite both H.evalWord terms via the interpNF correspondence.
  rw [← hinterpNF_u, ← hinterpNF_v] at hH
  -- Active-support hypotheses for the eval'd shape words.
  have hactive_eval_u : ShapeNF.activeSupport (activeRank k) (ShapeWord.eval sw_u) :=
    ShapeWord.eval_activeSupport hactive_u
  have hactive_eval_v : ShapeNF.activeSupport (activeRank k) (ShapeWord.eval sw_v) :=
    ShapeWord.eval_activeSupport hactive_v
  -- Apply the infinite canon equality theorem.
  have hcanon : (ShapeWord.eval sw_u).canon = (ShapeWord.eval sw_v).canon :=
    ShapeNF.canon_eq_of_interpNF_eq
      (data_u.toShapeEnv hcount_u) (data_v.toShapeEnv hcount_v)
      hactive_eval_u hactive_eval_v hH
  -- Unfold shapeEndpointInfOfWord on both sides via henc_u, henc_v.
  rw [shapeEndpointInfOfWord_eq henc_u, shapeEndpointInfOfWord_eq henc_v]
  exact hcanon

/-! ## Part N — endpoint membership and actual-to-shape `distLe` transfer (7c5c-1c)

This part bridges the actual word-distance `Prop` `distLe k n (1 : X k n) r q` to
the `Bool` shape-distance check `shapeDistLeInf` / `shapeDistLeMod`.  The chain:

* (1) **Membership**: `shapeEndpointInfOfWord w ∈ shapeEndpointsUpTo (activeRank k) r`
  when `w.length ≤ r ≤ 8`.  Analogous for the `mod` variant.
* (2) **Transfer**: combining membership with the word-level endpoint equalities
  (`shapeEndpointMod_eq_of_evalWord_eq` / `shapeEndpointInf_eq_of_evalWord_eq_large`)
  gives `shapeDistLeMod / Inf = true` on `shapeEndpointModOfWord n wq` /
  `shapeEndpointInfOfWord wq`.

The membership lemmas require: given the shape word `sw = encodeWord w`, find a
shape word `sw'` in the canonical enumeration `canonicalShapeWordsUpTo m r` with
`(ShapeWord.eval sw').canon = (ShapeWord.eval sw).canon`.

`encodeWord` produces shape words in *left-to-right* first-occurrence canonical
form (the first new label seen reading left-to-right is `0`, the next is `1`, …).
`canonicalShapeWordsUpToOfLength` enumerates shape words built by prepending,
which produces *right-to-left* first-occurrence canonical form (the rightmost
position holds label `0`, the next-rightmost new label is `1`, …).  These two
conventions DIFFER on words like `[Ap 0, Ap 1, Ap 2, Ap 0]` (L-to-R canonical
but not R-to-L canonical: the tail `[Ap 1, Ap 2, Ap 0]` is not generated since
its tail `[Ap 2, Ap 0]` requires label `2` before label `1` first appears in the
seed).

The bridge between the two conventions is `ShapeNF.canon_relabel`: any bijective
relabelling preserves `canon` (the multiset of nonzero pairs is invariant).  So
the L-to-R canonical encoded word `sw` and its R-to-L canonical block-relabelled
twin `sw'` produce the same `(ShapeWord.eval _).canon`.  The transfer therefore
reduces to constructing the canonical-list R-to-L canonical word and showing
canon equality via `canon_relabel`. -/

/-! ### Helpers: `canon` idempotency

The first auxiliary lemma is `canon` idempotency, derived structurally from the
pair-list manipulation: `canon y` writes `sortPairs (nonzero y)` at labels
`0, …, k-1` (zeros elsewhere); collecting nonzero pairs from `canon y` recovers
`sortPairs (nonzero y)` exactly, and sorting it again is idempotent. -/

/-- `insertPair` produces a permutation of `p :: xs`. -/
private theorem insertPair_perm (p : Int × Int) :
    ∀ xs : List (Int × Int), (insertPair p xs).Perm (p :: xs)
  | [] => List.Perm.refl _
  | q :: qs => by
    unfold insertPair
    by_cases h : pairLe p q = true
    · rw [if_pos h]
    · rw [if_neg h]
      exact ((insertPair_perm p qs).cons q).trans (List.Perm.swap p q qs)

/-- `sortPairs xs` is a permutation of `xs`. -/
private theorem sortPairs_perm : ∀ xs : List (Int × Int), (sortPairs xs).Perm xs
  | [] => List.Perm.refl _
  | p :: ps => by
    unfold sortPairs
    exact (insertPair_perm p (sortPairs ps)).trans ((sortPairs_perm ps).cons p)

/-- `sortPairs` is idempotent. -/
private theorem sortPairs_idempotent (xs : List (Int × Int)) :
    sortPairs (sortPairs xs) = sortPairs xs :=
  sortPairs_eq_of_perm (sortPairs_perm xs)

/-- The filtered nonzero pair list of `y.canon` equals `sortPairs (filtered nonzero pair list of y)`.

`y.canon` is built so coords at labels `0..k-1` are the sorted nonzero pairs of
`y` and coords at labels `k..7` are zero.  Hence the filtered (nonzero) pair
list of `y.canon` is `sortPairs y_nz`. -/
private theorem ShapeNF.canon_nonzeroPairs_eq (y : ShapeNF) :
    (((List.finRange 8).map (fun l => (y.canon.a l, y.canon.c l))).filter
        (fun p => decide (p ≠ (0, 0))))
      = sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
            (fun p => decide (p ≠ (0, 0)))) := by
  -- y_nz.length ≤ 8 (filter of a length-8 list).
  have hy_nz_len : (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
        (fun p => decide (p ≠ (0, 0)))).length ≤ 8 := by
    have := List.length_filter_le (fun p : Int × Int => decide (p ≠ (0, 0)))
              ((List.finRange 8).map (fun l => (y.a l, y.c l)))
    rw [List.length_map, List.length_finRange] at this
    exact this
  have hsorted_len : (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
        (fun p => decide (p ≠ (0, 0))))).length ≤ 8 := by
    rw [(sortPairs_perm _).length_eq]; exact hy_nz_len
  -- All entries of sortPairs are nonzero (filter excludes (0,0)).
  have hsorted_nonzero : ∀ p ∈ sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
        (fun p => decide (p ≠ (0, 0)))), p ≠ (0, 0) := by
    intro p hp
    have hmem : p ∈ ((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
        (fun p => decide (p ≠ (0, 0))) := (sortPairs_perm _).mem_iff.mp hp
    rw [List.mem_filter] at hmem
    exact of_decide_eq_true hmem.2
  -- We show pair list of canon y = sortPairs(nz y) ++ replicate (8 - sorted.length) (0, 0).
  have hpair_list_eq :
      ((List.finRange 8).map (fun l => (y.canon.a l, y.canon.c l)))
        = (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
            (fun p => decide (p ≠ (0, 0)))))
          ++ List.replicate (8 - (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
              (fun p => decide (p ≠ (0, 0))))).length) ((0 : Int), (0 : Int)) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, List.length_append, List.length_replicate]
      omega
    · intro n h₁ h₂
      have hn8 : n < 8 := by rw [List.length_map, List.length_finRange] at h₁; exact h₁
      rw [List.getElem_map]
      have hfr : ((List.finRange 8)[n]'(by rw [List.length_finRange]; exact hn8)).val = n := by
        rw [List.getElem_finRange]
        rfl
      show ((y.canon.a ((List.finRange 8)[n]'_), y.canon.c ((List.finRange 8)[n]'_)) : Int × Int) = _
      -- Unfold y.canon.
      show ((match (sortPairs _)[((List.finRange 8)[n]'_).val]? with | some p => p.1 | none => 0,
              match (sortPairs _)[((List.finRange 8)[n]'_).val]? with | some p => p.2 | none => 0) : Int × Int)
          = _
      rw [hfr]
      by_cases hn : n < (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
            (fun p => decide (p ≠ (0, 0))))).length
      · -- n < sorted.length: sorted[n]? = some sorted[n].
        have hget_some : (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
            (fun p => decide (p ≠ (0, 0)))))[n]?
            = some ((sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
                (fun p => decide (p ≠ (0, 0)))))[n]'hn) := by
          rw [List.getElem?_eq_getElem hn]
        rw [hget_some]
        show (((sortPairs _)[n]'hn).1, ((sortPairs _)[n]'hn).2)
            = ((sortPairs _) ++ List.replicate _ ((0 : Int), (0 : Int)))[n]'h₂
        rw [List.getElem_append_left (h := hn)]
      · -- n ≥ sorted.length: sorted[n]? = none.
        have hngeq : (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
            (fun p => decide (p ≠ (0, 0))))).length ≤ n := Nat.le_of_not_lt hn
        have hget_none : (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
            (fun p => decide (p ≠ (0, 0)))))[n]? = none := by
          rw [List.getElem?_eq_none_iff]; exact hngeq
        rw [hget_none]
        show ((0 : Int), (0 : Int))
            = ((sortPairs _) ++ List.replicate _ ((0 : Int), (0 : Int)))[n]'h₂
        have hsr : n - (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
            (fun p => decide (p ≠ (0, 0))))).length
            < 8 - (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
            (fun p => decide (p ≠ (0, 0))))).length := by omega
        rw [List.getElem_append_right hngeq]
        exact (List.getElem_replicate _).symm
  rw [hpair_list_eq, List.filter_append]
  have hfilt_replicate : (List.replicate (8 - (sortPairs (((List.finRange 8).map
        (fun l => (y.a l, y.c l))).filter (fun p => decide (p ≠ (0, 0))))).length)
        ((0 : Int), (0 : Int))).filter (fun p => decide (p ≠ (0, 0))) = [] := by
    induction (8 - (sortPairs (((List.finRange 8).map
        (fun l => (y.a l, y.c l))).filter (fun p => decide (p ≠ (0, 0))))).length) with
    | zero => rfl
    | succ k ih =>
      show (((0 : Int), (0 : Int)) :: List.replicate k ((0 : Int), (0 : Int))).filter
          (fun p => decide (p ≠ (0, 0))) = []
      rw [List.filter_cons]
      have : (decide (((0 : Int), (0 : Int)) ≠ (0, 0)) : Bool) = false := by decide
      rw [this]
      exact ih
  rw [hfilt_replicate, List.append_nil]
  apply List.filter_eq_self.mpr
  intro p hp
  have hpn : p ≠ (0, 0) := hsorted_nonzero p hp
  show decide (p ≠ (0, 0)) = true
  exact decide_eq_true hpn

/-- `canon` is idempotent. -/
theorem ShapeNF.canon_canon (y : ShapeNF) : y.canon.canon = y.canon := by
  -- Direct funext + the chain.
  show ({ a := fun l : Fin 8 =>
            match (sortPairs (((List.finRange 8).map (fun l => (y.canon.a l, y.canon.c l))).filter
                    (fun p => decide (p ≠ (0, 0)))))[l.val]? with
              | some p => p.1
              | none => 0,
          c := fun l : Fin 8 =>
            match (sortPairs (((List.finRange 8).map (fun l => (y.canon.a l, y.canon.c l))).filter
                    (fun p => decide (p ≠ (0, 0)))))[l.val]? with
              | some p => p.2
              | none => 0,
          z := y.canon.z } : ShapeNF) = y.canon
  rw [ShapeNF.canon_nonzeroPairs_eq y, sortPairs_idempotent]
  -- Now the inner sortPairs is sortPairs(nz_y); the LHS becomes y.canon by definition.
  show ({ a := fun l : Fin 8 =>
            match (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
                    (fun p => decide (p ≠ (0, 0)))))[l.val]? with
              | some p => p.1
              | none => 0,
          c := fun l : Fin 8 =>
            match (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
                    (fun p => decide (p ≠ (0, 0)))))[l.val]? with
              | some p => p.2
              | none => 0,
          z := y.canon.z } : ShapeNF) = y.canon
  rfl

/-! ### Helper extension: `ShapeNF` extensionality lemma -/

/-- `ShapeNF` is determined by its a, c, z components. -/
theorem ShapeNF.ext {x y : ShapeNF} (ha : ∀ i, x.a i = y.a i) (hc : ∀ i, x.c i = y.c i)
    (hz : x.z = y.z) : x = y := by
  cases x; cases y
  congr 1
  · funext i; exact ha i
  · funext i; exact hc i

/-! ### `reduceMod` idempotency

`reduceMod n` reduces each horizontal coordinate `Int.emod n` and adjusts the
central `z` by the carry difference (per-block `ediv n` of a minus `ediv n` of c).
A second application: `a`/`c` are already in `[0, n)` so `emod n` is identity
on them, and the carry sums are zero (`ediv` of an in-range value is `0`).  Thus
the second `reduceMod n` is the identity. -/

/-- `(x.reduceMod n).reduceMod n = x.reduceMod n` for `n > 0`. -/
theorem ShapeNF.reduceMod_idempotent {n : Nat} (hn : 0 < n) (x : ShapeNF) :
    (x.reduceMod n).reduceMod n = x.reduceMod n := by
  refine ShapeNF.ext ?_ ?_ ?_
  · intro i
    show Int.emod (Int.emod (x.a i) n) n = Int.emod (x.a i) n
    exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)
  · intro i
    show Int.emod (Int.emod (x.c i) n) n = Int.emod (x.c i) n
    exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)
  · -- z: complex sum.
    have hn_int : (0 : Int) < (n : Int) := by exact_mod_cast hn
    have hn_ne : (n : Nat) ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    have hediv_a : ∀ i, Int.ediv ((x.reduceMod n).a i) n = 0 := by
      intro i
      show Int.ediv (Int.emod (x.a i) n) n = 0
      apply Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ (by exact_mod_cast hn_ne))
        (Int.emod_lt_of_pos _ hn_int)
    have hediv_c : ∀ i, Int.ediv ((x.reduceMod n).c i) n = 0 := by
      intro i
      show Int.ediv (Int.emod (x.c i) n) n = 0
      apply Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ (by exact_mod_cast hn_ne))
        (Int.emod_lt_of_pos _ hn_int)
    have hsum_a : (List.finRange 8).foldr (fun i acc => Int.ediv ((x.reduceMod n).a i) n + acc) 0
        = 0 := by
      induction (List.finRange 8) with
      | nil => rfl
      | cons i is ih =>
        show Int.ediv ((x.reduceMod n).a i) n + (is.foldr _ 0) = 0
        rw [hediv_a, ih]; rfl
    have hsum_c : (List.finRange 8).foldr (fun i acc => Int.ediv ((x.reduceMod n).c i) n + acc) 0
        = 0 := by
      induction (List.finRange 8) with
      | nil => rfl
      | cons i is ih =>
        show Int.ediv ((x.reduceMod n).c i) n + (is.foldr _ 0) = 0
        rw [hediv_c, ih]; rfl
    show Int.emod ((x.reduceMod n).z
        + (List.finRange 8).foldr (fun i acc => Int.ediv ((x.reduceMod n).a i) n + acc) 0
        - (List.finRange 8).foldr (fun i acc => Int.ediv ((x.reduceMod n).c i) n + acc) 0) n
      = (x.reduceMod n).z
    rw [hsum_a, hsum_c]
    -- Goal: Int.emod ((x.reduceMod n).z + 0 - 0) n = (x.reduceMod n).z
    have hadd : (x.reduceMod n).z + 0 - 0 = (x.reduceMod n).z := by omega
    rw [hadd]
    -- Goal: Int.emod (x.reduceMod n).z n = (x.reduceMod n).z.
    -- (x.reduceMod n).z is already in [0, n), so emod is identity.
    show Int.emod (x.reduceMod n).z n = (x.reduceMod n).z
    have hz_eq : (x.reduceMod n).z = Int.emod (x.z
        + (List.finRange 8).foldr (fun i acc => Int.ediv (x.a i) n + acc) 0
        - (List.finRange 8).foldr (fun i acc => Int.ediv (x.c i) n + acc) 0) n := rfl
    rw [hz_eq]
    exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)

/-! ### `ShapeNF.beq` reflexivity -/

/-- `ShapeNF.beq` is reflexive: `beq x x = true`. -/
theorem ShapeNF.beq_refl (x : ShapeNF) : ShapeNF.beq x x = true := by
  unfold ShapeNF.beq
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · -- (List.finRange 8).all (fun i => decide (x.a i = x.a i) && decide (x.c i = x.c i)) = true.
    rw [List.all_eq_true]
    intro i _
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true rfl, decide_eq_true rfl⟩
  · exact decide_eq_true rfl

/-- `ShapeNF.beq x y = true` when `x = y`. -/
theorem ShapeNF.beq_of_eq {x y : ShapeNF} (h : x = y) : ShapeNF.beq x y = true := by
  rw [h]; exact ShapeNF.beq_refl y

/-! ### `mapLabel` infrastructure: stepwise relabel of a `ShapeWord` -/

/-- Apply a label-relabelling `σ : ShapeLabel → ShapeLabel` to a single shape step. -/
def ShapeStep.mapLabel (σ : ShapeLabel → ShapeLabel) : ShapeStep → ShapeStep
  | .Ap i => .Ap (σ i)
  | .Am i => .Am (σ i)
  | .Cp i => .Cp (σ i)
  | .Cm i => .Cm (σ i)

/-- Apply a label-relabelling `σ : ShapeLabel → ShapeLabel` to every step of a
shape word. -/
def ShapeWord.mapLabel (σ : ShapeLabel → ShapeLabel) : ShapeWord → ShapeWord :=
  List.map (ShapeStep.mapLabel σ)

@[simp] theorem ShapeWord.mapLabel_nil (σ : ShapeLabel → ShapeLabel) :
    ShapeWord.mapLabel σ [] = [] := rfl

@[simp] theorem ShapeWord.mapLabel_cons (σ : ShapeLabel → ShapeLabel)
    (s : ShapeStep) (ss : ShapeWord) :
    ShapeWord.mapLabel σ (s :: ss) = s.mapLabel σ :: ShapeWord.mapLabel σ ss := rfl

theorem ShapeWord.length_mapLabel (σ : ShapeLabel → ShapeLabel) (w : ShapeWord) :
    (ShapeWord.mapLabel σ w).length = w.length := by
  unfold ShapeWord.mapLabel
  rw [List.length_map]

/-- If σ keeps labels `< m`, then `mapLabel σ` preserves activeness. -/
theorem ShapeWord.Active.mapLabel {m : Nat} {σ : ShapeLabel → ShapeLabel}
    (hσ : ∀ i : ShapeLabel, i.val < m → (σ i).val < m)
    {w : ShapeWord} (h : ShapeWord.Active m w) :
    ShapeWord.Active m (ShapeWord.mapLabel σ w) := by
  intro s hs
  rw [ShapeWord.mapLabel, List.mem_map] at hs
  obtain ⟨t, ht, htrans⟩ := hs
  subst htrans
  have hta : ShapeStep.Active m t := h t ht
  cases t with
  | Ap i => exact hσ i hta
  | Am i => exact hσ i hta
  | Cp i => exact hσ i hta
  | Cm i => exact hσ i hta

/-! ### Inverse on `ShapeLabel = Fin 8` for a bijective σ -/

/-- An explicit left inverse of `σ : ShapeLabel → ShapeLabel`: search for the
unique `i : Fin 8` with `σ i = l` (using surjectivity), or return `⟨0, _⟩` if
no such `i` exists (the latter never occurs for surjective σ). -/
def invShapeLabel (σ : ShapeLabel → ShapeLabel) (l : ShapeLabel) : ShapeLabel :=
  match (List.finRange 8).find? (fun i => decide (σ i = l)) with
  | some i => i
  | none => ⟨0, by decide⟩

/-- For surjective σ: `σ (invShapeLabel σ l) = l`. -/
theorem invShapeLabel_right {σ : ShapeLabel → ShapeLabel}
    (hsurj : Function.Surjective σ) (l : ShapeLabel) :
    σ (invShapeLabel σ l) = l := by
  unfold invShapeLabel
  -- Use surjectivity to obtain some i₀ with σ i₀ = l.
  obtain ⟨i₀, hi₀⟩ := hsurj l
  have hi₀_mem : i₀ ∈ List.finRange 8 := List.mem_finRange i₀
  have hi₀_pred : decide (σ i₀ = l) = true := decide_eq_true hi₀
  -- The list has at least one element with the predicate true, so `find?` returns some.
  have hex : ∃ i ∈ List.finRange 8, (fun i => decide (σ i = l)) i = true := ⟨i₀, hi₀_mem, hi₀_pred⟩
  -- Replace explicit find? with the some-case.
  rcases hcase : (List.finRange 8).find? (fun i => decide (σ i = l)) with _ | i
  · -- find? = none impossible.
    exfalso
    rw [List.find?_eq_none] at hcase
    exact hcase i₀ hi₀_mem hi₀_pred
  · -- find? = some i ⇒ σ i = l (decide-true property).
    have hi := List.find?_some hcase
    exact of_decide_eq_true hi

/-- For injective σ: `invShapeLabel σ (σ i) = i`. -/
theorem invShapeLabel_left {σ : ShapeLabel → ShapeLabel}
    (hinj : Function.Injective σ) (i : ShapeLabel) :
    invShapeLabel σ (σ i) = i := by
  unfold invShapeLabel
  have hi_mem : i ∈ List.finRange 8 := List.mem_finRange i
  have hi_pred : decide (σ i = σ i) = true := decide_eq_true rfl
  -- find? returns some j with σ j = σ i; by injectivity j = i.
  rcases hcase : (List.finRange 8).find? (fun j => decide (σ j = σ i)) with _ | j
  · exfalso
    rw [List.find?_eq_none] at hcase
    exact hcase i hi_mem hi_pred
  · have hj := List.find?_some hcase
    exact hinj (of_decide_eq_true hj)

/-- The inverse of a bijection is injective. -/
theorem invShapeLabel_injective {σ : ShapeLabel → ShapeLabel}
    (_hinj : Function.Injective σ) (hsurj : Function.Surjective σ) :
    Function.Injective (invShapeLabel σ) := by
  intro l₁ l₂ h
  have h1 := invShapeLabel_right hsurj l₁
  have h2 := invShapeLabel_right hsurj l₂
  rw [← h1, ← h2, h]

/-- The inverse of a bijection is surjective. -/
theorem invShapeLabel_surjective {σ : ShapeLabel → ShapeLabel}
    (hinj : Function.Injective σ) :
    Function.Surjective (invShapeLabel σ) := by
  intro i
  exact ⟨σ i, invShapeLabel_left hinj i⟩

/-! ### `eval (mapLabel σ w)` equals `relabel (invShapeLabel σ) (eval w)` -/

/-- For a single step, `eval (mapLabel σ s) = relabel (invShapeLabel σ) s.eval`
when σ is a bijection on `Fin 8`. -/
theorem ShapeStep.eval_mapLabel {σ : ShapeLabel → ShapeLabel}
    (hinj : Function.Injective σ) (hsurj : Function.Surjective σ) (s : ShapeStep) :
    ShapeStep.eval (s.mapLabel σ) = ShapeNF.relabel (invShapeLabel σ) (ShapeStep.eval s) := by
  cases s with
  | Ap i =>
    show ShapeStep.eval (.Ap (σ i)) = ShapeNF.relabel (invShapeLabel σ) (ShapeStep.eval (.Ap i))
    apply ShapeNF.ext
    · intro l
      show shapeSingle (σ i) 1 l = shapeSingle i 1 (invShapeLabel σ l)
      show (if l = σ i then (1 : Int) else 0) = (if invShapeLabel σ l = i then 1 else 0)
      by_cases h : l = σ i
      · rw [if_pos h]
        rw [if_pos]
        rw [h]; exact invShapeLabel_left hinj i
      · rw [if_neg h, if_neg]
        intro heq
        -- heq : invShapeLabel σ l = i.  Then σ (invShapeLabel σ l) = σ i, so l = σ i.
        have : σ (invShapeLabel σ l) = σ i := by rw [heq]
        rw [invShapeLabel_right hsurj] at this
        exact h this
    · intro l; rfl
    · rfl
  | Am i =>
    show ShapeStep.eval (.Am (σ i)) = ShapeNF.relabel (invShapeLabel σ) (ShapeStep.eval (.Am i))
    apply ShapeNF.ext
    · intro l
      show shapeSingle (σ i) (-1) l = shapeSingle i (-1) (invShapeLabel σ l)
      show (if l = σ i then (-1 : Int) else 0) = (if invShapeLabel σ l = i then -1 else 0)
      by_cases h : l = σ i
      · rw [if_pos h, if_pos]
        rw [h]; exact invShapeLabel_left hinj i
      · rw [if_neg h, if_neg]
        intro heq
        have : σ (invShapeLabel σ l) = σ i := by rw [heq]
        rw [invShapeLabel_right hsurj] at this
        exact h this
    · intro l; rfl
    · rfl
  | Cp i =>
    show ShapeStep.eval (.Cp (σ i)) = ShapeNF.relabel (invShapeLabel σ) (ShapeStep.eval (.Cp i))
    apply ShapeNF.ext
    · intro l; rfl
    · intro l
      show shapeSingle (σ i) 1 l = shapeSingle i 1 (invShapeLabel σ l)
      show (if l = σ i then (1 : Int) else 0) = (if invShapeLabel σ l = i then 1 else 0)
      by_cases h : l = σ i
      · rw [if_pos h, if_pos]
        rw [h]; exact invShapeLabel_left hinj i
      · rw [if_neg h, if_neg]
        intro heq
        have : σ (invShapeLabel σ l) = σ i := by rw [heq]
        rw [invShapeLabel_right hsurj] at this
        exact h this
    · rfl
  | Cm i =>
    show ShapeStep.eval (.Cm (σ i)) = ShapeNF.relabel (invShapeLabel σ) (ShapeStep.eval (.Cm i))
    apply ShapeNF.ext
    · intro l; rfl
    · intro l
      show shapeSingle (σ i) (-1) l = shapeSingle i (-1) (invShapeLabel σ l)
      show (if l = σ i then (-1 : Int) else 0) = (if invShapeLabel σ l = i then -1 else 0)
      by_cases h : l = σ i
      · rw [if_pos h, if_pos]
        rw [h]; exact invShapeLabel_left hinj i
      · rw [if_neg h, if_neg]
        intro heq
        have : σ (invShapeLabel σ l) = σ i := by rw [heq]
        rw [invShapeLabel_right hsurj] at this
        exact h this
    · rfl

/-- `relabel` is a homomorphism: `relabel τ (mul x y) = mul (relabel τ x) (relabel τ y)`
when τ is a bijection on `Fin 8`.  The `a` and `c` parts work coordinate-wise; the
`z` part uses permutation-invariance of the inner foldr-sum. -/
theorem ShapeNF.relabel_mul {τ : ShapeLabel → ShapeLabel}
    (hinj : Function.Injective τ) (hsurj : Function.Surjective τ) (x y : ShapeNF) :
    ShapeNF.relabel τ (ShapeNF.mul x y)
      = ShapeNF.mul (ShapeNF.relabel τ x) (ShapeNF.relabel τ y) := by
  apply ShapeNF.ext
  · intro l; rfl
  · intro l; rfl
  · -- z part: needs permutation invariance of the foldr.
    show (ShapeNF.mul x y).z =
      x.z + y.z +
        (List.finRange 8).foldr (fun i acc => x.a (τ i) * y.c (τ i) + acc) 0
    show x.z + y.z + (List.finRange 8).foldr (fun i acc => x.a i * y.c i + acc) 0
      = x.z + y.z + (List.finRange 8).foldr (fun i acc => x.a (τ i) * y.c (τ i) + acc) 0
    -- The two foldr sums are permutations of each other (τ permutes Fin 8).
    have hperm : ((List.finRange 8).map τ).Perm (List.finRange 8) :=
      finRange_map_perm_of_injSurj τ hinj hsurj
    have hmap_eq : (List.finRange 8).map (fun i => x.a (τ i) * y.c (τ i))
        = ((List.finRange 8).map τ).map (fun l => x.a l * y.c l) := by
      rw [List.map_map]; rfl
    have hperm_int : ((List.finRange 8).map (fun i => x.a (τ i) * y.c (τ i))).Perm
        ((List.finRange 8).map (fun l => x.a l * y.c l)) := by
      rw [hmap_eq]
      exact hperm.map (fun l => x.a l * y.c l)
    have hfoldr : (List.finRange 8).foldr (fun i acc => x.a (τ i) * y.c (τ i) + acc) 0
        = (List.finRange 8).foldr (fun i acc => x.a i * y.c i + acc) 0 := by
      have hL : ((List.finRange 8).map (fun i => x.a (τ i) * y.c (τ i))).foldr (· + ·) 0
              = ((List.finRange 8).map (fun l => x.a l * y.c l)).foldr (· + ·) 0 :=
        perm_foldr_add _ _ hperm_int
      have hLrw : ((List.finRange 8).map (fun i => x.a (τ i) * y.c (τ i))).foldr (· + ·) 0
              = (List.finRange 8).foldr (fun i acc => x.a (τ i) * y.c (τ i) + acc) 0 := by
        induction (List.finRange 8) with
        | nil => rfl
        | cons h t ih =>
          show x.a (τ h) * y.c (τ h) + (t.map _).foldr _ 0
              = x.a (τ h) * y.c (τ h) + t.foldr (fun i acc => x.a (τ i) * y.c (τ i) + acc) 0
          rw [ih]
      have hRrw : ((List.finRange 8).map (fun l => x.a l * y.c l)).foldr (· + ·) 0
              = (List.finRange 8).foldr (fun i acc => x.a i * y.c i + acc) 0 := by
        induction (List.finRange 8) with
        | nil => rfl
        | cons h t ih =>
          show x.a h * y.c h + (t.map _).foldr _ 0
              = x.a h * y.c h + t.foldr (fun i acc => x.a i * y.c i + acc) 0
          rw [ih]
      rw [← hLrw, ← hRrw]; exact hL
    rw [hfoldr]

/-- For a shape word, `eval (mapLabel σ w) = relabel (invShapeLabel σ) (eval w)`. -/
theorem ShapeWord.eval_mapLabel {σ : ShapeLabel → ShapeLabel}
    (hinj : Function.Injective σ) (hsurj : Function.Surjective σ) (w : ShapeWord) :
    ShapeWord.eval (ShapeWord.mapLabel σ w)
      = ShapeNF.relabel (invShapeLabel σ) (ShapeWord.eval w) := by
  induction w with
  | nil =>
    show ShapeNF.one = ShapeNF.relabel (invShapeLabel σ) ShapeNF.one
    apply ShapeNF.ext
    · intro l; rfl
    · intro l; rfl
    · rfl
  | cons s ss ih =>
    show ShapeNF.mul (s.mapLabel σ).eval (ShapeWord.eval (ShapeWord.mapLabel σ ss))
      = ShapeNF.relabel (invShapeLabel σ) (ShapeNF.mul s.eval (ShapeWord.eval ss))
    rw [ShapeStep.eval_mapLabel hinj hsurj s, ih]
    -- mul (relabel x) (relabel y) = relabel (mul x y) under bijective τ.
    exact (ShapeNF.relabel_mul
      (invShapeLabel_injective hinj hsurj)
      (invShapeLabel_surjective hinj) s.eval (ShapeWord.eval ss)).symm

/-- **Canon-invariance under `mapLabel`**: for σ bijective on `Fin 8`,
`(eval (mapLabel σ w)).canon = (eval w).canon`. -/
theorem ShapeWord.eval_mapLabel_canon {σ : ShapeLabel → ShapeLabel}
    (hinj : Function.Injective σ) (hsurj : Function.Surjective σ) (w : ShapeWord) :
    (ShapeWord.eval (ShapeWord.mapLabel σ w)).canon = (ShapeWord.eval w).canon := by
  rw [ShapeWord.eval_mapLabel hinj hsurj]
  exact ShapeNF.canon_relabel _ (invShapeLabel_injective hinj hsurj)
    (invShapeLabel_surjective hinj) _

/-- **Canon-invariance under `mapLabel` + reduceMod**: for σ bijective on `Fin 8`,
`((eval (mapLabel σ w)).reduceMod n).canon = ((eval w).reduceMod n).canon`.

`reduceMod n` is pointwise on `a` and `c`, so it commutes with `relabel`. -/
theorem ShapeWord.eval_mapLabel_reduceMod_canon {σ : ShapeLabel → ShapeLabel}
    (hinj : Function.Injective σ) (hsurj : Function.Surjective σ) (n : Nat) (w : ShapeWord) :
    ((ShapeWord.eval (ShapeWord.mapLabel σ w)).reduceMod n).canon
      = ((ShapeWord.eval w).reduceMod n).canon := by
  rw [ShapeWord.eval_mapLabel hinj hsurj]
  -- Want: ((relabel τ x).reduceMod n).canon = (x.reduceMod n).canon, where τ = invShapeLabel σ.
  -- We show (relabel τ x).reduceMod n = relabel τ (x.reduceMod n), then apply canon_relabel.
  have hτ_inj : Function.Injective (invShapeLabel σ) :=
    invShapeLabel_injective hinj hsurj
  have hτ_surj : Function.Surjective (invShapeLabel σ) :=
    invShapeLabel_surjective hinj
  let τ : ShapeLabel → ShapeLabel := invShapeLabel σ
  -- relabel commutes with reduceMod on a and c (pointwise).
  have hcom : (ShapeNF.relabel τ (ShapeWord.eval w)).reduceMod n
      = ShapeNF.relabel τ ((ShapeWord.eval w).reduceMod n) := by
    apply ShapeNF.ext
    · intro l; rfl
    · intro l; rfl
    · -- z parts: need permutation invariance of the carry sums.
      show Int.emod ((ShapeWord.eval w).z
            + (List.finRange 8).foldr
                (fun i acc => Int.ediv ((ShapeWord.eval w).a (τ i)) n + acc) 0
            - (List.finRange 8).foldr
                (fun i acc => Int.ediv ((ShapeWord.eval w).c (τ i)) n + acc) 0) n
          = Int.emod ((ShapeWord.eval w).z
            + (List.finRange 8).foldr
                (fun i acc => Int.ediv ((ShapeWord.eval w).a i) n + acc) 0
            - (List.finRange 8).foldr
                (fun i acc => Int.ediv ((ShapeWord.eval w).c i) n + acc) 0) n
      have hpermτ : ((List.finRange 8).map τ).Perm (List.finRange 8) :=
        finRange_map_perm_of_injSurj τ hτ_inj hτ_surj
      have ha_eq : (List.finRange 8).foldr
            (fun i acc => Int.ediv ((ShapeWord.eval w).a (τ i)) n + acc) 0
          = (List.finRange 8).foldr
            (fun i acc => Int.ediv ((ShapeWord.eval w).a i) n + acc) 0 := by
        have hmap_eq : (List.finRange 8).map
              (fun i => Int.ediv ((ShapeWord.eval w).a (τ i)) n)
            = ((List.finRange 8).map τ).map
              (fun l => Int.ediv ((ShapeWord.eval w).a l) n) := by
          rw [List.map_map]; rfl
        have hperm_int : ((List.finRange 8).map
              (fun i => Int.ediv ((ShapeWord.eval w).a (τ i)) n)).Perm
            ((List.finRange 8).map (fun l => Int.ediv ((ShapeWord.eval w).a l) n)) := by
          rw [hmap_eq]
          exact hpermτ.map _
        have hL : ((List.finRange 8).map
              (fun i => Int.ediv ((ShapeWord.eval w).a (τ i)) n)).foldr (· + ·) 0
            = ((List.finRange 8).map
              (fun l => Int.ediv ((ShapeWord.eval w).a l) n)).foldr (· + ·) 0 :=
          perm_foldr_add _ _ hperm_int
        have hLrw : ((List.finRange 8).map
              (fun i => Int.ediv ((ShapeWord.eval w).a (τ i)) n)).foldr (· + ·) 0
            = (List.finRange 8).foldr
              (fun i acc => Int.ediv ((ShapeWord.eval w).a (τ i)) n + acc) 0 := by
          induction (List.finRange 8) with
          | nil => rfl
          | cons h t ih =>
            show Int.ediv ((ShapeWord.eval w).a (τ h)) n + (t.map _).foldr _ 0
                = Int.ediv ((ShapeWord.eval w).a (τ h)) n
                  + t.foldr (fun i acc => Int.ediv ((ShapeWord.eval w).a (τ i)) n + acc) 0
            rw [ih]
        have hRrw : ((List.finRange 8).map
              (fun l => Int.ediv ((ShapeWord.eval w).a l) n)).foldr (· + ·) 0
            = (List.finRange 8).foldr
              (fun i acc => Int.ediv ((ShapeWord.eval w).a i) n + acc) 0 := by
          induction (List.finRange 8) with
          | nil => rfl
          | cons h t ih =>
            show Int.ediv ((ShapeWord.eval w).a h) n + (t.map _).foldr _ 0
                = Int.ediv ((ShapeWord.eval w).a h) n
                  + t.foldr (fun i acc => Int.ediv ((ShapeWord.eval w).a i) n + acc) 0
            rw [ih]
        rw [← hLrw, ← hRrw]; exact hL
      have hc_eq : (List.finRange 8).foldr
            (fun i acc => Int.ediv ((ShapeWord.eval w).c (τ i)) n + acc) 0
          = (List.finRange 8).foldr
            (fun i acc => Int.ediv ((ShapeWord.eval w).c i) n + acc) 0 := by
        have hmap_eq : (List.finRange 8).map
              (fun i => Int.ediv ((ShapeWord.eval w).c (τ i)) n)
            = ((List.finRange 8).map τ).map
              (fun l => Int.ediv ((ShapeWord.eval w).c l) n) := by
          rw [List.map_map]; rfl
        have hperm_int : ((List.finRange 8).map
              (fun i => Int.ediv ((ShapeWord.eval w).c (τ i)) n)).Perm
            ((List.finRange 8).map (fun l => Int.ediv ((ShapeWord.eval w).c l) n)) := by
          rw [hmap_eq]
          exact hpermτ.map _
        have hL : ((List.finRange 8).map
              (fun i => Int.ediv ((ShapeWord.eval w).c (τ i)) n)).foldr (· + ·) 0
            = ((List.finRange 8).map
              (fun l => Int.ediv ((ShapeWord.eval w).c l) n)).foldr (· + ·) 0 :=
          perm_foldr_add _ _ hperm_int
        have hLrw : ((List.finRange 8).map
              (fun i => Int.ediv ((ShapeWord.eval w).c (τ i)) n)).foldr (· + ·) 0
            = (List.finRange 8).foldr
              (fun i acc => Int.ediv ((ShapeWord.eval w).c (τ i)) n + acc) 0 := by
          induction (List.finRange 8) with
          | nil => rfl
          | cons h t ih =>
            show Int.ediv ((ShapeWord.eval w).c (τ h)) n + (t.map _).foldr _ 0
                = Int.ediv ((ShapeWord.eval w).c (τ h)) n
                  + t.foldr (fun i acc => Int.ediv ((ShapeWord.eval w).c (τ i)) n + acc) 0
            rw [ih]
        have hRrw : ((List.finRange 8).map
              (fun l => Int.ediv ((ShapeWord.eval w).c l) n)).foldr (· + ·) 0
            = (List.finRange 8).foldr
              (fun i acc => Int.ediv ((ShapeWord.eval w).c i) n + acc) 0 := by
          induction (List.finRange 8) with
          | nil => rfl
          | cons h t ih =>
            show Int.ediv ((ShapeWord.eval w).c h) n + (t.map _).foldr _ 0
                = Int.ediv ((ShapeWord.eval w).c h) n
                  + t.foldr (fun i acc => Int.ediv ((ShapeWord.eval w).c i) n + acc) 0
            rw [ih]
        rw [← hLrw, ← hRrw]; exact hL
      rw [ha_eq, hc_eq]
  rw [hcom]
  exact ShapeNF.canon_relabel _ hτ_inj hτ_surj _

/-! ### `canon_reduceMod_canon`: `((canon x).reduceMod n).canon = (x.reduceMod n).canon`

We exploit two facts: (1) `canon x` has the same multiset of pair-list entries as `x`
(via the pair-list decomposition of `canon`), (2) `reduceMod n` applies a pointwise
function to the pair list and pointwise functions on `a`/`c`.

The proof shows that `(canon x).reduceMod n` and `x.reduceMod n` have the same pair-list
multiset (up to permutation), hence the same `canon`. -/

/-- Pointwise reduceMod transformation on a pair. -/
private def reduceModPair (n : Nat) (p : Int × Int) : Int × Int :=
  (Int.emod p.1 n, Int.emod p.2 n)

/-- Pair list under `x.reduceMod n` equals pointwise reduceModPair of x's pair list. -/
private theorem pair_list_reduceMod (n : Nat) (x : ShapeNF) :
    (List.finRange 8).map (fun l => ((x.reduceMod n).a l, (x.reduceMod n).c l))
      = ((List.finRange 8).map (fun l => (x.a l, x.c l))).map (reduceModPair n) := by
  rw [List.map_map]
  rfl

/-- The pair list of `canon x` is the result of taking the original pair list,
filtering nonzero, sorting, and padding with zeros to length 8.

This formula is the key structural decomposition. -/
private theorem pair_list_canon (x : ShapeNF) :
    (List.finRange 8).map (fun l => (x.canon.a l, x.canon.c l))
      = sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
            (fun p => decide (p ≠ (0, 0))))
        ++ List.replicate
          (8 - (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
            (fun p => decide (p ≠ (0, 0))))).length)
          ((0 : Int), (0 : Int)) := by
  have hxpair_len : ((List.finRange 8).map (fun l => (x.a l, x.c l))).length = 8 := by
    rw [List.length_map, List.length_finRange]
  have hxnz_len : (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => decide (p ≠ (0, 0)))).length ≤ 8 := by
    have := List.length_filter_le (fun p : Int × Int => decide (p ≠ (0, 0)))
              ((List.finRange 8).map (fun l => (x.a l, x.c l)))
    rw [hxpair_len] at this
    exact this
  have hsorted_len : (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => decide (p ≠ (0, 0))))).length ≤ 8 := by
    rw [(sortPairs_perm _).length_eq]; exact hxnz_len
  apply List.ext_getElem
  · rw [List.length_map, List.length_finRange, List.length_append, List.length_replicate]
    omega
  · intro nn hh₁ hh₂
    have hnn8 : nn < 8 := by rw [List.length_map, List.length_finRange] at hh₁; exact hh₁
    rw [List.getElem_map]
    have hfr : ((List.finRange 8)[nn]'(by rw [List.length_finRange]; exact hnn8)).val = nn := by
      rw [List.getElem_finRange]
      rfl
    show ((x.canon.a ((List.finRange 8)[nn]'_), x.canon.c ((List.finRange 8)[nn]'_)) : Int × Int) = _
    show ((match (sortPairs _)[((List.finRange 8)[nn]'_).val]? with | some p => p.1 | none => 0,
            match (sortPairs _)[((List.finRange 8)[nn]'_).val]? with | some p => p.2 | none => 0) : Int × Int)
        = _
    rw [hfr]
    by_cases hn : nn < (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
          (fun p => decide (p ≠ (0, 0))))).length
    · have hget_some : (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
          (fun p => decide (p ≠ (0, 0)))))[nn]?
          = some ((sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
              (fun p => decide (p ≠ (0, 0)))))[nn]'hn) := by
        rw [List.getElem?_eq_getElem hn]
      rw [hget_some]
      show (((sortPairs _)[nn]'hn).1, ((sortPairs _)[nn]'hn).2)
          = ((sortPairs _) ++ List.replicate _ ((0 : Int), (0 : Int)))[nn]'hh₂
      rw [List.getElem_append_left (h := hn)]
    · have hngeq : (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
          (fun p => decide (p ≠ (0, 0))))).length ≤ nn := Nat.le_of_not_lt hn
      have hget_none : (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
          (fun p => decide (p ≠ (0, 0)))))[nn]? = none := by
        rw [List.getElem?_eq_none_iff]; exact hngeq
      rw [hget_none]
      show ((0 : Int), (0 : Int))
          = ((sortPairs _) ++ List.replicate _ ((0 : Int), (0 : Int)))[nn]'hh₂
      rw [List.getElem_append_right hngeq]
      exact (List.getElem_replicate _).symm

/-- **The key permutation lemma**: the pair list of `canon x` is a permutation of the
pair list of `x`.  Both contain the same multiset of pairs (nonzero pairs sorted +
zero pairs filling the rest). -/
private theorem pair_list_canon_perm (x : ShapeNF) :
    ((List.finRange 8).map (fun l => (x.canon.a l, x.canon.c l))).Perm
      ((List.finRange 8).map (fun l => (x.a l, x.c l))) := by
  rw [pair_list_canon x]
  -- xpair ~ xnz ++ x_zero_pairs (filter_append_perm)
  -- xnz ~ sortPairs xnz, x_zero_pairs = replicate _ (0,0)
  have hxpair_len : ((List.finRange 8).map (fun l => (x.a l, x.c l))).length = 8 := by
    rw [List.length_map, List.length_finRange]
  have hxpair_split : ((List.finRange 8).map (fun l => (x.a l, x.c l))).Perm
      ((((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
            (fun p => decide (p ≠ (0, 0))))
        ++ (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
            (fun p => !decide (p ≠ (0, 0))))) :=
    (List.filter_append_perm _ _).symm
  have hxpair_zeros_eq : ((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => !decide (p ≠ (0, 0)))
      = List.replicate (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
          (fun p => !decide (p ≠ (0, 0)))).length ((0 : Int), (0 : Int)) := by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, ?_⟩
    intro p hp
    rw [List.mem_filter] at hp
    have hp2 : (!decide (p ≠ (0, 0))) = true := hp.2
    -- Derive p = (0, 0) directly.
    have hp3 : decide (p ≠ (0, 0)) = false := by
      cases hh : decide (p ≠ (0, 0)) with
      | true => rw [hh] at hp2; exact Bool.noConfusion hp2
      | false => rfl
    -- decide P = false iff ¬P.
    have hp4 : ¬ (p ≠ (0, 0)) := of_decide_eq_false hp3
    -- ¬ (p ≠ q) ↔ p = q
    exact Decidable.not_not.mp hp4
  have hlen_sum : (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => decide (p ≠ (0, 0)))).length
      + (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => !decide (p ≠ (0, 0)))).length = 8 := by
    have hlen := List.length_filter_add_filter_neg ((List.finRange 8).map (fun l => (x.a l, x.c l)))
      (fun p => decide (p ≠ (0, 0)))
    rw [hxpair_len] at hlen
    exact hlen
  have hzeros_len : (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => !decide (p ≠ (0, 0)))).length
      = 8 - (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => decide (p ≠ (0, 0)))).length := by omega
  have hsort_perm : (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => decide (p ≠ (0, 0))))).Perm
      (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => decide (p ≠ (0, 0)))) :=
    sortPairs_perm _
  have hsort_len_eq : (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => decide (p ≠ (0, 0))))).length
      = (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => decide (p ≠ (0, 0)))).length :=
    hsort_perm.length_eq
  -- Now assemble.
  have h1 : (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => decide (p ≠ (0, 0))))
      ++ List.replicate
          (8 - (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
              (fun p => decide (p ≠ (0, 0))))).length)
          ((0 : Int), (0 : Int))).Perm
      ((((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
            (fun p => decide (p ≠ (0, 0))))
        ++ List.replicate
            (8 - (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
              (fun p => decide (p ≠ (0, 0)))).length)
            ((0 : Int), (0 : Int))) := by
    rw [hsort_len_eq]
    exact hsort_perm.append_right _
  have h2 : ((((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
        (fun p => decide (p ≠ (0, 0))))
      ++ List.replicate
          (8 - (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
              (fun p => decide (p ≠ (0, 0)))).length)
          ((0 : Int), (0 : Int))).Perm
      ((((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
            (fun p => decide (p ≠ (0, 0))))
        ++ (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
            (fun p => !decide (p ≠ (0, 0))))) := by
    rw [hxpair_zeros_eq, hzeros_len]
  exact (h1.trans h2).trans hxpair_split.symm

/-- `canon_reduceMod_canon`: `((x.canon).reduceMod n).canon = (x.reduceMod n).canon`.

Both NFs have the same pair-list multiset (after `reduceModPair n` is applied
pointwise to the pair lists of `canon x` and `x` respectively, which are
permutations of each other).  Hence `canon` gives the same result. -/
theorem canon_reduceMod_canon (n : Nat) (x : ShapeNF) :
    ((x.canon).reduceMod n).canon = (x.reduceMod n).canon := by
  -- Step 1: pair_list (canon x).reduceMod n is a permutation of pair_list (x.reduceMod n).
  have hpair_perm_reduceMod :
      ((List.finRange 8).map (fun l => ((x.canon.reduceMod n).a l, (x.canon.reduceMod n).c l))).Perm
      ((List.finRange 8).map (fun l => ((x.reduceMod n).a l, (x.reduceMod n).c l))) := by
    rw [pair_list_reduceMod, pair_list_reduceMod]
    exact (pair_list_canon_perm x).map (reduceModPair n)
  -- Step 2: filter nonzero, then sort, gives equal sorted lists.
  have hsorted_eq :
      sortPairs ((((List.finRange 8).map (fun l =>
          ((x.canon.reduceMod n).a l, (x.canon.reduceMod n).c l))).filter
            (fun p => decide (p ≠ (0, 0)))))
        = sortPairs ((((List.finRange 8).map (fun l =>
          ((x.reduceMod n).a l, (x.reduceMod n).c l))).filter
            (fun p => decide (p ≠ (0, 0))))) :=
    sortPairs_eq_of_perm (hpair_perm_reduceMod.filter _)
  -- Step 3: z parts agree.
  -- (canon x).reduceMod n).z = emod ((canon x).z + Σ ediv (canon x).a n - Σ ediv (canon x).c n) n
  -- The Σ ediv sums are permutation-invariant under the canon-perm.
  have hz_eq : (x.canon.reduceMod n).z = (x.reduceMod n).z := by
    show Int.emod (x.canon.z
          + (List.finRange 8).foldr (fun i acc => Int.ediv (x.canon.a i) n + acc) 0
          - (List.finRange 8).foldr (fun i acc => Int.ediv (x.canon.c i) n + acc) 0) n
        = Int.emod (x.z
          + (List.finRange 8).foldr (fun i acc => Int.ediv (x.a i) n + acc) 0
          - (List.finRange 8).foldr (fun i acc => Int.ediv (x.c i) n + acc) 0) n
    -- (canon x).z = x.z.
    have hcanon_z : x.canon.z = x.z := rfl
    rw [hcanon_z]
    -- The pair_list permutation gives multiset equality on the first-comp and second-comp
    -- projections after applying ediv.
    have ha_perm_ediv : ((List.finRange 8).map (fun l => Int.ediv (x.canon.a l) n)).Perm
        ((List.finRange 8).map (fun l => Int.ediv (x.a l) n)) := by
      have hmap_eq1 : ((List.finRange 8).map (fun l => (x.canon.a l, x.canon.c l))).map
            (fun p : Int × Int => Int.ediv p.1 n)
          = (List.finRange 8).map (fun l => Int.ediv (x.canon.a l) n) := by
        rw [List.map_map]; rfl
      have hmap_eq2 : ((List.finRange 8).map (fun l => (x.a l, x.c l))).map
            (fun p : Int × Int => Int.ediv p.1 n)
          = (List.finRange 8).map (fun l => Int.ediv (x.a l) n) := by
        rw [List.map_map]; rfl
      have hmapped := (pair_list_canon_perm x).map (fun p : Int × Int => Int.ediv p.1 n)
      rw [hmap_eq1, hmap_eq2] at hmapped
      exact hmapped
    have hc_perm_ediv : ((List.finRange 8).map (fun l => Int.ediv (x.canon.c l) n)).Perm
        ((List.finRange 8).map (fun l => Int.ediv (x.c l) n)) := by
      have hmap_eq1 : ((List.finRange 8).map (fun l => (x.canon.a l, x.canon.c l))).map
            (fun p : Int × Int => Int.ediv p.2 n)
          = (List.finRange 8).map (fun l => Int.ediv (x.canon.c l) n) := by
        rw [List.map_map]; rfl
      have hmap_eq2 : ((List.finRange 8).map (fun l => (x.a l, x.c l))).map
            (fun p : Int × Int => Int.ediv p.2 n)
          = (List.finRange 8).map (fun l => Int.ediv (x.c l) n) := by
        rw [List.map_map]; rfl
      have hmapped := (pair_list_canon_perm x).map (fun p : Int × Int => Int.ediv p.2 n)
      rw [hmap_eq1, hmap_eq2] at hmapped
      exact hmapped
    -- Convert foldr to map-foldr and apply perm_foldr_add.
    have ha_foldr_eq : (List.finRange 8).foldr (fun i acc => Int.ediv (x.canon.a i) n + acc) 0
        = (List.finRange 8).foldr (fun i acc => Int.ediv (x.a i) n + acc) 0 := by
      have hLrw : ((List.finRange 8).map (fun l => Int.ediv (x.canon.a l) n)).foldr (· + ·) 0
              = (List.finRange 8).foldr (fun i acc => Int.ediv (x.canon.a i) n + acc) 0 := by
        induction (List.finRange 8) with
        | nil => rfl
        | cons h t ih =>
          show Int.ediv (x.canon.a h) n + (t.map _).foldr _ 0
              = Int.ediv (x.canon.a h) n + t.foldr (fun i acc => Int.ediv (x.canon.a i) n + acc) 0
          rw [ih]
      have hRrw : ((List.finRange 8).map (fun l => Int.ediv (x.a l) n)).foldr (· + ·) 0
              = (List.finRange 8).foldr (fun i acc => Int.ediv (x.a i) n + acc) 0 := by
        induction (List.finRange 8) with
        | nil => rfl
        | cons h t ih =>
          show Int.ediv (x.a h) n + (t.map _).foldr _ 0
              = Int.ediv (x.a h) n + t.foldr (fun i acc => Int.ediv (x.a i) n + acc) 0
          rw [ih]
      rw [← hLrw, ← hRrw]
      exact perm_foldr_add _ _ ha_perm_ediv
    have hc_foldr_eq : (List.finRange 8).foldr (fun i acc => Int.ediv (x.canon.c i) n + acc) 0
        = (List.finRange 8).foldr (fun i acc => Int.ediv (x.c i) n + acc) 0 := by
      have hLrw : ((List.finRange 8).map (fun l => Int.ediv (x.canon.c l) n)).foldr (· + ·) 0
              = (List.finRange 8).foldr (fun i acc => Int.ediv (x.canon.c i) n + acc) 0 := by
        induction (List.finRange 8) with
        | nil => rfl
        | cons h t ih =>
          show Int.ediv (x.canon.c h) n + (t.map _).foldr _ 0
              = Int.ediv (x.canon.c h) n + t.foldr (fun i acc => Int.ediv (x.canon.c i) n + acc) 0
          rw [ih]
      have hRrw : ((List.finRange 8).map (fun l => Int.ediv (x.c l) n)).foldr (· + ·) 0
              = (List.finRange 8).foldr (fun i acc => Int.ediv (x.c i) n + acc) 0 := by
        induction (List.finRange 8) with
        | nil => rfl
        | cons h t ih =>
          show Int.ediv (x.c h) n + (t.map _).foldr _ 0
              = Int.ediv (x.c h) n + t.foldr (fun i acc => Int.ediv (x.c i) n + acc) 0
          rw [ih]
      rw [← hLrw, ← hRrw]
      exact perm_foldr_add _ _ hc_perm_ediv
    rw [ha_foldr_eq, hc_foldr_eq]
  -- Finally, combine sorted_eq + z_eq using the canon definition.
  show
    ({ a := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l =>
              ((x.canon.reduceMod n).a l, (x.canon.reduceMod n).c l))).filter
              (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.1
            | none => 0,
        c := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l =>
              ((x.canon.reduceMod n).a l, (x.canon.reduceMod n).c l))).filter
              (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.2
            | none => 0,
        z := (x.canon.reduceMod n).z } : ShapeNF) =
      { a := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l =>
              ((x.reduceMod n).a l, (x.reduceMod n).c l))).filter
              (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.1
            | none => 0,
        c := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l =>
              ((x.reduceMod n).a l, (x.reduceMod n).c l))).filter
              (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.2
            | none => 0,
        z := (x.reduceMod n).z }
  rw [hsorted_eq, hz_eq]

/-! ### R-to-L canonical relabel: `rtlPerm`

For an active shape word `sw`, we construct a bijection `rtlPerm sw : Fin 8 → Fin 8`
such that `mapLabel (rtlPerm sw) sw` lies in `canonicalShapeWordsUpToOfLength m sw.length`
(R-to-L canonical), then a fortiori in `canonicalShapeWordsUpTo m r` for `sw.length ≤ r`. -/

/-- Extract the label of a shape step. -/
def ShapeStep.label : ShapeStep → ShapeLabel
  | .Ap i => i
  | .Am i => i
  | .Cp i => i
  | .Cm i => i

@[simp] theorem ShapeStep.label_Ap (i : ShapeLabel) : (ShapeStep.Ap i).label = i := rfl
@[simp] theorem ShapeStep.label_Am (i : ShapeLabel) : (ShapeStep.Am i).label = i := rfl
@[simp] theorem ShapeStep.label_Cp (i : ShapeLabel) : (ShapeStep.Cp i).label = i := rfl
@[simp] theorem ShapeStep.label_Cm (i : ShapeLabel) : (ShapeStep.Cm i).label = i := rfl

/-- Scan `sw` right-to-left, accumulating labels in R-to-L first-occurrence order.
The k-th element of the result is the k-th distinct label encountered scanning R-to-L. -/
def rtlSeenLabels (sw : ShapeWord) : List ShapeLabel :=
  sw.foldr (fun s acc =>
    if s.label ∈ acc then acc else acc ++ [s.label]) []

theorem rtlSeenLabels_nil : rtlSeenLabels [] = [] := rfl

theorem rtlSeenLabels_cons (s : ShapeStep) (ss : ShapeWord) :
    rtlSeenLabels (s :: ss) =
      (if s.label ∈ rtlSeenLabels ss then rtlSeenLabels ss
       else rtlSeenLabels ss ++ [s.label]) := rfl

/-- All elements of `rtlSeenLabels sw` are distinct. -/
theorem rtlSeenLabels_nodup (sw : ShapeWord) : (rtlSeenLabels sw).Nodup := by
  induction sw with
  | nil => exact List.nodup_nil
  | cons s ss ih =>
    rw [rtlSeenLabels_cons]
    by_cases hmem : s.label ∈ rtlSeenLabels ss
    · rw [if_pos hmem]; exact ih
    · rw [if_neg hmem]
      rw [List.nodup_append]
      refine ⟨ih, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨List.not_mem_nil, List.nodup_nil⟩
      · intro x hx y hy hxy
        rw [List.mem_singleton] at hy
        subst hy
        subst hxy
        exact hmem hx

/-- A label is in `rtlSeenLabels sw` iff it appears as the label of some step in `sw`. -/
theorem mem_rtlSeenLabels {sw : ShapeWord} {l : ShapeLabel} :
    l ∈ rtlSeenLabels sw ↔ ∃ s ∈ sw, s.label = l := by
  induction sw with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro h; cases h
    · rintro ⟨_, hs, _⟩; cases hs
  | cons s ss ih =>
    rw [rtlSeenLabels_cons]
    refine ⟨?_, ?_⟩
    · intro h
      by_cases hmem : s.label ∈ rtlSeenLabels ss
      · rw [if_pos hmem] at h
        obtain ⟨t, ht, htl⟩ := ih.mp h
        exact ⟨t, List.mem_cons_of_mem _ ht, htl⟩
      · rw [if_neg hmem] at h
        rcases List.mem_append.mp h with hh | hh
        · obtain ⟨t, ht, htl⟩ := ih.mp hh
          exact ⟨t, List.mem_cons_of_mem _ ht, htl⟩
        · rw [List.mem_singleton] at hh
          exact ⟨s, List.mem_cons_self, hh.symm⟩
    · rintro ⟨t, ht, htl⟩
      rcases List.mem_cons.mp ht with heq | hmem
      · -- heq : t = s; we use this without subst.
        have hsl : s.label = l := by rw [← heq]; exact htl
        by_cases hslabel_mem : s.label ∈ rtlSeenLabels ss
        · rw [if_pos hslabel_mem]; exact hsl ▸ hslabel_mem
        · rw [if_neg hslabel_mem]
          exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr hsl.symm))
      · by_cases hslabel_mem : s.label ∈ rtlSeenLabels ss
        · rw [if_pos hslabel_mem]; exact ih.mpr ⟨t, hmem, htl⟩
        · rw [if_neg hslabel_mem]
          exact List.mem_append.mpr (Or.inl (ih.mpr ⟨t, hmem, htl⟩))

/-- For active sw (labels < m), all of `rtlSeenLabels sw` are labels < m. -/
theorem rtlSeenLabels_active {m : Nat} {sw : ShapeWord} (h : ShapeWord.Active m sw)
    {l : ShapeLabel} (hl : l ∈ rtlSeenLabels sw) : l.val < m := by
  rcases mem_rtlSeenLabels.mp hl with ⟨s, hs, hsl⟩
  have hsa : ShapeStep.Active m s := h s hs
  cases s with
  | Ap i => simp at hsl; subst hsl; exact hsa
  | Am i => simp at hsl; subst hsl; exact hsa
  | Cp i => simp at hsl; subst hsl; exact hsa
  | Cm i => simp at hsl; subst hsl; exact hsa

/-- `rtlSeenLabels sw` has length ≤ 8.

Derived via perm-count: `rtlSeenLabels sw` is permutation-equivalent (by count) to a
sublist of `List.finRange 8` (the filter of `finRange 8` keeping elements in
rtlSeenLabels sw).  Hence length ≤ |finRange 8| = 8. -/
theorem rtlSeenLabels_length_le_8 (sw : ShapeWord) : (rtlSeenLabels sw).length ≤ 8 := by
  have hnodup_seen := rtlSeenLabels_nodup sw
  have hnodup_filt : ((List.finRange 8).filter
      (fun i : ShapeLabel => decide (i ∈ rtlSeenLabels sw))).Nodup :=
    List.Nodup.filter' _ (List.nodup_finRange 8)
  have hperm : (rtlSeenLabels sw).Perm
      ((List.finRange 8).filter (fun i => decide (i ∈ rtlSeenLabels sw))) := by
    rw [List.perm_iff_count]
    intro a
    rw [hnodup_seen.count, hnodup_filt.count]
    by_cases hmem : a ∈ rtlSeenLabels sw
    · rw [if_pos hmem, if_pos]
      rw [List.mem_filter]
      exact ⟨List.mem_finRange a, decide_eq_true hmem⟩
    · rw [if_neg hmem, if_neg]
      rw [List.mem_filter]
      intro h
      exact hmem (of_decide_eq_true h.2)
  have hlen_eq : (rtlSeenLabels sw).length =
      ((List.finRange 8).filter (fun i => decide (i ∈ rtlSeenLabels sw))).length :=
    hperm.length_eq
  have hflen_le : ((List.finRange 8).filter
      (fun i : ShapeLabel => decide (i ∈ rtlSeenLabels sw))).length ≤ 8 := by
    have := List.length_filter_le
      (fun i : ShapeLabel => decide (i ∈ rtlSeenLabels sw)) (List.finRange 8)
    rw [List.length_finRange] at this
    exact this
  omega

/-- Index of a label in a list (returns `xs.length` if not found). -/
def labelIdx : List ShapeLabel → ShapeLabel → Nat
  | [], _ => 0
  | y :: ys, l => if y = l then 0 else (labelIdx ys l) + 1

theorem labelIdx_nil (l : ShapeLabel) : labelIdx [] l = 0 := rfl

theorem labelIdx_cons (y : ShapeLabel) (ys : List ShapeLabel) (l : ShapeLabel) :
    labelIdx (y :: ys) l = if y = l then 0 else (labelIdx ys l) + 1 := rfl

theorem labelIdx_lt_length {xs : List ShapeLabel} {l : ShapeLabel} (h : l ∈ xs) :
    labelIdx xs l < xs.length := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [labelIdx_cons]
    rcases List.mem_cons.mp h with hyl | hmem
    · subst hyl
      rw [if_pos rfl]
      exact Nat.succ_pos _
    · by_cases hyl : y = l
      · rw [if_pos hyl]; exact Nat.succ_pos _
      · rw [if_neg hyl]
        show (labelIdx ys l) + 1 < (y :: ys).length
        have := ih hmem
        show (labelIdx ys l) + 1 < ys.length + 1
        omega

theorem labelIdx_of_not_mem {xs : List ShapeLabel} {l : ShapeLabel} (h : l ∉ xs) :
    labelIdx xs l = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [labelIdx_cons]
    have hy : y ≠ l := fun he => h (he ▸ List.mem_cons_self)
    rw [if_neg hy]
    have hl_notin : l ∉ ys := fun he => h (List.mem_cons_of_mem _ he)
    rw [ih hl_notin]
    rfl

/-- `labelIdx` of an element in the LEFT factor of an append equals labelIdx of the
left factor. -/
theorem labelIdx_append_left {xs ys : List ShapeLabel} {l : ShapeLabel}
    (h : l ∈ xs) : labelIdx (xs ++ ys) l = labelIdx xs l := by
  induction xs with
  | nil => cases h
  | cons y ys' ih =>
    show labelIdx (y :: (ys' ++ ys)) l = labelIdx (y :: ys') l
    rw [labelIdx_cons, labelIdx_cons]
    by_cases hy : y = l
    · rw [if_pos hy, if_pos hy]
    · rw [if_neg hy, if_neg hy]
      rcases List.mem_cons.mp h with hyl | hmem'
      · exact absurd hyl.symm hy
      · rw [ih hmem']

/-- `labelIdx (xs ++ ys) l` when l ∉ xs equals xs.length + labelIdx ys l. -/
theorem labelIdx_append_right {xs ys : List ShapeLabel} {l : ShapeLabel}
    (h : l ∉ xs) : labelIdx (xs ++ ys) l = xs.length + labelIdx ys l := by
  induction xs with
  | nil =>
    show labelIdx ys l = 0 + labelIdx ys l
    rw [Nat.zero_add]
  | cons y ys' ih =>
    show labelIdx (y :: (ys' ++ ys)) l = (y :: ys').length + labelIdx ys l
    rw [labelIdx_cons]
    have hy : y ≠ l := fun he => h (he ▸ List.mem_cons_self)
    rw [if_neg hy]
    have h' : l ∉ ys' := fun he => h (List.mem_cons_of_mem _ he)
    rw [ih h']
    show ys'.length + labelIdx ys l + 1 = (y :: ys').length + labelIdx ys l
    show ys'.length + labelIdx ys l + 1 = (ys'.length + 1) + labelIdx ys l
    omega

/-- `labelIdx [l] l = 0`. -/
theorem labelIdx_singleton_self (l : ShapeLabel) : labelIdx [l] l = 0 := by
  rw [labelIdx_cons, if_pos rfl]

/-- `labelIdx` injectivity on Nodup lists. -/
theorem labelIdx_injOn_Nodup {xs : List ShapeLabel} (hnodup : xs.Nodup)
    {l₁ l₂ : ShapeLabel} (h₁ : l₁ ∈ xs) (h₂ : l₂ ∈ xs)
    (h : labelIdx xs l₁ = labelIdx xs l₂) : l₁ = l₂ := by
  induction xs with
  | nil => cases h₁
  | cons y ys ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hyni, hnodup'⟩ := hnodup
    rw [labelIdx_cons, labelIdx_cons] at h
    by_cases hyl₁ : y = l₁
    · -- y = l₁
      rw [if_pos hyl₁] at h
      by_cases hyl₂ : y = l₂
      · -- both equal y, so l₁ = l₂ = y.
        -- hyl₁ : y = l₁, hyl₂ : y = l₂.  So l₁ = y = l₂.
        rw [← hyl₁, hyl₂]
      · rw [if_neg hyl₂] at h
        exact absurd h.symm (Nat.succ_ne_zero _)
    · rw [if_neg hyl₁] at h
      by_cases hyl₂ : y = l₂
      · rw [if_pos hyl₂] at h
        exact absurd h (Nat.succ_ne_zero _)
      · rw [if_neg hyl₂] at h
        have hne_idx := Nat.succ_inj.mp h
        have hl₁' : l₁ ∈ ys := by
          rcases List.mem_cons.mp h₁ with he | hh
          · exact absurd he.symm hyl₁
          · exact hh
        have hl₂' : l₂ ∈ ys := by
          rcases List.mem_cons.mp h₂ with he | hh
          · exact absurd he.symm hyl₂
          · exact hh
        exact ih hnodup' hl₁' hl₂' hne_idx

/-- `labelIdx xs (xs[k])` = k for Nodup xs and k < length. -/
theorem labelIdx_getElem {xs : List ShapeLabel} (hnodup : xs.Nodup)
    {k : Nat} (hk : k < xs.length) : labelIdx xs (xs[k]'hk) = k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hyni, hnodup'⟩ := hnodup
    cases k with
    | zero =>
      show labelIdx (y :: ys) ((y :: ys)[0]'hk) = 0
      have h0 : (y :: ys)[0]'hk = y := rfl
      rw [h0, labelIdx_cons, if_pos rfl]
    | succ kk =>
      show labelIdx (y :: ys) ((y :: ys)[kk + 1]'hk) = kk + 1
      have hkk_lt : kk < ys.length := Nat.succ_lt_succ_iff.mp hk
      have hget : (y :: ys)[kk + 1]'hk = ys[kk]'hkk_lt := rfl
      rw [hget, labelIdx_cons]
      have hys_mem : ys[kk]'hkk_lt ∈ ys := List.getElem_mem _
      have hyne : y ≠ ys[kk]'hkk_lt := fun he => hyni (he ▸ hys_mem)
      rw [if_neg hyne, ih hnodup' hkk_lt]

/-- The R-to-L ordered labels list: seen labels (R-to-L first-occurrence) followed by
unused labels (in finRange-8 order). -/
def rtlOrderedLabels (sw : ShapeWord) : List ShapeLabel :=
  rtlSeenLabels sw ++ (List.finRange 8).filter (fun i => decide (i ∉ rtlSeenLabels sw))

theorem rtlOrderedLabels_nodup (sw : ShapeWord) : (rtlOrderedLabels sw).Nodup := by
  unfold rtlOrderedLabels
  rw [List.nodup_append]
  refine ⟨rtlSeenLabels_nodup sw, List.Nodup.filter' _ (List.nodup_finRange 8), ?_⟩
  intro a hxseen b hxunused hab
  rw [List.mem_filter] at hxunused
  subst hab
  exact (of_decide_eq_true hxunused.2) hxseen

theorem mem_rtlOrderedLabels (sw : ShapeWord) (l : ShapeLabel) :
    l ∈ rtlOrderedLabels sw := by
  unfold rtlOrderedLabels
  by_cases hmem : l ∈ rtlSeenLabels sw
  · exact List.mem_append.mpr (Or.inl hmem)
  · refine List.mem_append.mpr (Or.inr ?_)
    rw [List.mem_filter]
    exact ⟨List.mem_finRange l, decide_eq_true hmem⟩

theorem rtlOrderedLabels_length (sw : ShapeWord) : (rtlOrderedLabels sw).length = 8 := by
  unfold rtlOrderedLabels
  rw [List.length_append]
  -- Length of seen + length of (filter not-in-seen finRange 8) = 8.
  -- Use perm: finRange 8 ~ (filter (mem seen) finRange 8) ++ (filter (not mem seen) finRange 8).
  have hsplit : ((List.finRange 8).filter (fun i => decide (i ∈ rtlSeenLabels sw))).length
      + ((List.finRange 8).filter (fun i => decide (i ∉ rtlSeenLabels sw))).length = 8 := by
    have hpred_eq : (fun i : ShapeLabel => !decide (i ∈ rtlSeenLabels sw))
        = (fun i => decide (i ∉ rtlSeenLabels sw)) := by
      funext i
      cases hh : decide (i ∈ rtlSeenLabels sw) with
      | false =>
        have : ¬ i ∈ rtlSeenLabels sw := of_decide_eq_false hh
        show (!false : Bool) = decide (i ∉ rtlSeenLabels sw)
        rw [decide_eq_true this]; rfl
      | true =>
        have : i ∈ rtlSeenLabels sw := of_decide_eq_true hh
        show (!true : Bool) = decide (i ∉ rtlSeenLabels sw)
        have : ¬ (i ∉ rtlSeenLabels sw) := fun hn => hn this
        rw [decide_eq_false this]; rfl
    have hlen := List.length_filter_add_filter_neg (List.finRange 8)
        (fun i => decide (i ∈ rtlSeenLabels sw))
    rw [List.length_finRange] at hlen
    rw [← hpred_eq]
    exact hlen
  -- |seen| = |filter (mem seen) finRange 8| (since seen ⊆ finRange 8 and Nodup).
  have hseen_len : (rtlSeenLabels sw).length
      = ((List.finRange 8).filter (fun i => decide (i ∈ rtlSeenLabels sw))).length := by
    have hnodup_seen := rtlSeenLabels_nodup sw
    have hnodup_filt := List.Nodup.filter'
        (fun i : ShapeLabel => decide (i ∈ rtlSeenLabels sw)) (List.nodup_finRange 8)
    have hperm : (rtlSeenLabels sw).Perm
        ((List.finRange 8).filter (fun i => decide (i ∈ rtlSeenLabels sw))) := by
      rw [List.perm_iff_count]
      intro a
      rw [hnodup_seen.count, hnodup_filt.count]
      by_cases hmem : a ∈ rtlSeenLabels sw
      · rw [if_pos hmem, if_pos]
        rw [List.mem_filter]
        exact ⟨List.mem_finRange a, decide_eq_true hmem⟩
      · rw [if_neg hmem, if_neg]
        rw [List.mem_filter]
        intro h
        exact hmem (of_decide_eq_true h.2)
    exact hperm.length_eq
  omega

/-- The rtl-permutation: σ l = index of l in rtlOrderedLabels sw. -/
def rtlPerm (sw : ShapeWord) (l : ShapeLabel) : ShapeLabel :=
  ⟨labelIdx (rtlOrderedLabels sw) l, by
    have hmem := mem_rtlOrderedLabels sw l
    have hlt := labelIdx_lt_length hmem
    rw [rtlOrderedLabels_length] at hlt
    exact hlt⟩

theorem rtlPerm_val (sw : ShapeWord) (l : ShapeLabel) :
    (rtlPerm sw l).val = labelIdx (rtlOrderedLabels sw) l := rfl

/-- `rtlPerm sw` is injective. -/
theorem rtlPerm_injective (sw : ShapeWord) : Function.Injective (rtlPerm sw) := by
  intro l₁ l₂ h
  have hval : labelIdx (rtlOrderedLabels sw) l₁ = labelIdx (rtlOrderedLabels sw) l₂ := by
    have := congrArg Fin.val h
    exact this
  exact labelIdx_injOn_Nodup (rtlOrderedLabels_nodup sw)
    (mem_rtlOrderedLabels sw l₁) (mem_rtlOrderedLabels sw l₂) hval

/-- `rtlPerm sw` is surjective. -/
theorem rtlPerm_surjective (sw : ShapeWord) : Function.Surjective (rtlPerm sw) := by
  intro j
  have hj_lt : j.val < (rtlOrderedLabels sw).length := by
    rw [rtlOrderedLabels_length]; exact j.isLt
  refine ⟨(rtlOrderedLabels sw)[j.val]'hj_lt, ?_⟩
  apply Fin.ext
  show labelIdx (rtlOrderedLabels sw) ((rtlOrderedLabels sw)[j.val]'hj_lt) = j.val
  exact labelIdx_getElem (rtlOrderedLabels_nodup sw) hj_lt

/-! ### Agreement lemma: rtlPerm of (s :: ss) agrees with rtlPerm of ss on labels in ss -/

/-- `rtlSeenLabels (s :: ss)` extends `rtlSeenLabels ss` on the right (with [s.label]
appended iff s.label is fresh). -/
theorem rtlSeenLabels_cons_prefix (s : ShapeStep) (ss : ShapeWord) :
    rtlSeenLabels ss <+: rtlSeenLabels (s :: ss) := by
  rw [rtlSeenLabels_cons]
  by_cases hmem : s.label ∈ rtlSeenLabels ss
  · rw [if_pos hmem]; exact List.prefix_refl _
  · rw [if_neg hmem]; exact ⟨_, rfl⟩

/-- For l in rtlSeenLabels ss, labelIdx in rtlSeenLabels (s :: ss) equals labelIdx in
rtlSeenLabels ss. -/
theorem labelIdx_rtlSeenLabels_cons_of_mem (s : ShapeStep) (ss : ShapeWord)
    {l : ShapeLabel} (h : l ∈ rtlSeenLabels ss) :
    labelIdx (rtlSeenLabels (s :: ss)) l = labelIdx (rtlSeenLabels ss) l := by
  rw [rtlSeenLabels_cons]
  by_cases hmem : s.label ∈ rtlSeenLabels ss
  · rw [if_pos hmem]
  · rw [if_neg hmem]
    exact labelIdx_append_left h

/-- For l in rtlSeenLabels sw, labelIdx in rtlOrderedLabels sw equals labelIdx in
rtlSeenLabels sw. -/
theorem labelIdx_rtlOrderedLabels_of_mem_seen {sw : ShapeWord} {l : ShapeLabel}
    (h : l ∈ rtlSeenLabels sw) :
    labelIdx (rtlOrderedLabels sw) l = labelIdx (rtlSeenLabels sw) l := by
  unfold rtlOrderedLabels
  exact labelIdx_append_left h

/-- The agreement lemma: for l ∈ rtlSeenLabels ss (labels used in ss),
`rtlPerm (s :: ss) l = rtlPerm ss l`. -/
theorem rtlPerm_cons_of_mem_seen (s : ShapeStep) (ss : ShapeWord)
    {l : ShapeLabel} (h : l ∈ rtlSeenLabels ss) :
    rtlPerm (s :: ss) l = rtlPerm ss l := by
  apply Fin.ext
  show labelIdx (rtlOrderedLabels (s :: ss)) l = labelIdx (rtlOrderedLabels ss) l
  have h_ss_extends : l ∈ rtlSeenLabels (s :: ss) := by
    rcases rtlSeenLabels_cons_prefix s ss with ⟨tail, htail⟩
    rw [← htail]
    exact List.mem_append.mpr (Or.inl h)
  rw [labelIdx_rtlOrderedLabels_of_mem_seen h_ss_extends,
      labelIdx_rtlOrderedLabels_of_mem_seen h]
  exact labelIdx_rtlSeenLabels_cons_of_mem s ss h

/-- For step t in ss, `(rtlPerm (s :: ss)) t.label = (rtlPerm ss) t.label`. -/
theorem rtlPerm_cons_step_in_tail {s t : ShapeStep} {ss : ShapeWord}
    (h : t ∈ ss) : rtlPerm (s :: ss) t.label = rtlPerm ss t.label := by
  apply rtlPerm_cons_of_mem_seen s ss
  exact mem_rtlSeenLabels.mpr ⟨t, h, rfl⟩

/-- The mapLabel of (rtlPerm (s :: ss)) on ss = mapLabel of (rtlPerm ss) on ss. -/
theorem mapLabel_rtlPerm_cons_tail (s : ShapeStep) (ss : ShapeWord) :
    ShapeWord.mapLabel (rtlPerm (s :: ss)) ss = ShapeWord.mapLabel (rtlPerm ss) ss := by
  apply List.map_congr_left
  intro t ht
  cases t with
  | Ap i =>
    show ShapeStep.Ap (rtlPerm (s :: ss) i) = ShapeStep.Ap (rtlPerm ss i)
    have : i = (ShapeStep.Ap i).label := rfl
    rw [this, rtlPerm_cons_step_in_tail ht]
  | Am i =>
    show ShapeStep.Am (rtlPerm (s :: ss) i) = ShapeStep.Am (rtlPerm ss i)
    have : i = (ShapeStep.Am i).label := rfl
    rw [this, rtlPerm_cons_step_in_tail ht]
  | Cp i =>
    show ShapeStep.Cp (rtlPerm (s :: ss) i) = ShapeStep.Cp (rtlPerm ss i)
    have : i = (ShapeStep.Cp i).label := rfl
    rw [this, rtlPerm_cons_step_in_tail ht]
  | Cm i =>
    show ShapeStep.Cm (rtlPerm (s :: ss) i) = ShapeStep.Cm (rtlPerm ss i)
    have : i = (ShapeStep.Cm i).label := rfl
    rw [this, rtlPerm_cons_step_in_tail ht]

/-! ### shapeUsedCount of mapLabel-renamed words -/

theorem shapeUsedCount_nil : shapeUsedCount [] = 0 := rfl

theorem shapeUsedCount_cons (s : ShapeStep) (ss : ShapeWord) :
    shapeUsedCount (s :: ss) = Nat.max (s.label.val + 1) (shapeUsedCount ss) := by
  unfold shapeUsedCount
  cases s with
  | Ap i => rfl
  | Am i => rfl
  | Cp i => rfl
  | Cm i => rfl

theorem ShapeStep.label_mapLabel (σ : ShapeLabel → ShapeLabel) (s : ShapeStep) :
    (s.mapLabel σ).label = σ s.label := by
  cases s with
  | Ap i => rfl
  | Am i => rfl
  | Cp i => rfl
  | Cm i => rfl

/-- For an active sw, `shapeUsedCount (mapLabel (rtlPerm sw) sw) = (rtlSeenLabels sw).length`. -/
theorem shapeUsedCount_mapLabel_rtlPerm (sw : ShapeWord) :
    shapeUsedCount (ShapeWord.mapLabel (rtlPerm sw) sw) = (rtlSeenLabels sw).length := by
  induction sw with
  | nil => rfl
  | cons s ss ih =>
    show shapeUsedCount (ShapeWord.mapLabel (rtlPerm (s :: ss)) (s :: ss))
        = (rtlSeenLabels (s :: ss)).length
    rw [ShapeWord.mapLabel_cons, shapeUsedCount_cons, ShapeStep.label_mapLabel,
        mapLabel_rtlPerm_cons_tail s ss, ih]
    rw [rtlSeenLabels_cons]
    rw [rtlPerm_val]
    by_cases hmem : s.label ∈ rtlSeenLabels ss
    · rw [if_pos hmem]
      -- σ s.label = labelIdx (rtlOrderedLabels (s :: ss)) s.label.
      have hs_mem_full : s.label ∈ rtlSeenLabels (s :: ss) := by
        rw [rtlSeenLabels_cons, if_pos hmem]; exact hmem
      rw [labelIdx_rtlOrderedLabels_of_mem_seen hs_mem_full]
      rw [labelIdx_rtlSeenLabels_cons_of_mem s ss hmem]
      have hidx_lt : labelIdx (rtlSeenLabels ss) s.label < (rtlSeenLabels ss).length :=
        labelIdx_lt_length hmem
      -- max (idx + 1) seen_length = seen_length since idx + 1 ≤ seen_length.
      exact Nat.max_eq_right hidx_lt
    · rw [if_neg hmem]
      -- σ s.label = labelIdx (rtlOrderedLabels (s :: ss)) s.label.
      have hs_mem_full : s.label ∈ rtlSeenLabels (s :: ss) := by
        rw [rtlSeenLabels_cons, if_neg hmem]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
      rw [labelIdx_rtlOrderedLabels_of_mem_seen hs_mem_full]
      rw [rtlSeenLabels_cons, if_neg hmem]
      rw [labelIdx_append_right hmem, labelIdx_singleton_self]
      -- Goal: max ((rtlSeenLabels ss).length + 0 + 1) (rtlSeenLabels ss).length = (rtlSeenLabels ss ++ [s.label]).length
      rw [List.length_append]
      -- The Nat.max is displayed as `.max` infix notation.
      -- Use omega to close.
      have hle : (rtlSeenLabels ss).length ≤ (rtlSeenLabels ss).length + 0 + 1 := by omega
      have : ((rtlSeenLabels ss).length + 0 + 1).max (rtlSeenLabels ss).length
          = (rtlSeenLabels ss).length + 0 + 1 := Nat.max_eq_left hle
      rw [this]
      show (rtlSeenLabels ss).length + 0 + 1 = (rtlSeenLabels ss).length + [s.label].length
      rfl

/-- Helper: Nodup list with elements in a larger list has bounded length. -/
theorem nodup_subset_length_le {α : Type _} [DecidableEq α]
    {xs ys : List α} (hxnodup : xs.Nodup)
    (hsub : ∀ a ∈ xs, a ∈ ys) {n : Nat} (hyl : ys.length ≤ n) : xs.length ≤ n := by
  induction xs generalizing ys n with
  | nil => exact Nat.zero_le _
  | cons x xs' ih =>
    rw [List.nodup_cons] at hxnodup
    obtain ⟨hxni, hxnodup'⟩ := hxnodup
    have hx_in_ys : x ∈ ys := hsub x List.mem_cons_self
    have hys_erase_len : (ys.erase x).length + 1 = ys.length := by
      have hle : (ys.erase x).length = if x ∈ ys then ys.length - 1 else ys.length :=
        List.length_erase
      rw [if_pos hx_in_ys] at hle
      have : 0 < ys.length := List.length_pos_of_mem hx_in_ys
      omega
    have hsub' : ∀ a ∈ xs', a ∈ ys.erase x := by
      intro a ha
      have hane : a ≠ x := fun he => hxni (he ▸ ha)
      have hain : a ∈ ys := hsub a (List.mem_cons_of_mem _ ha)
      rw [List.mem_erase_of_ne hane]
      exact hain
    by_cases hn : n = 0
    · subst hn
      exfalso
      have hyl0 : ys.length = 0 := Nat.le_zero.mp hyl
      have hyle : ys = [] := List.length_eq_zero_iff.mp hyl0
      subst hyle
      exact List.not_mem_nil hx_in_ys
    · have hyl' : (ys.erase x).length ≤ n - 1 := by omega
      have hih := ih hxnodup' hsub' hyl'
      show xs'.length + 1 ≤ n
      omega

/-- A Nodup list of `ShapeLabel`s with all values < m has length ≤ m. -/
theorem nodup_active_labels_length_le {m : Nat} {xs : List ShapeLabel}
    (hnodup : xs.Nodup) (hactive : ∀ l ∈ xs, l.val < m) : xs.length ≤ m := by
  have hmap_nodup : (xs.map Fin.val).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp hnodup).imp ?_
    intro a b h heq
    exact h (Fin.ext heq)
  have hmap_active : ∀ n ∈ xs.map Fin.val, n < m := by
    intro n hn
    rw [List.mem_map] at hn
    obtain ⟨l, hlmem, hleq⟩ := hn
    rw [← hleq]
    exact hactive l hlmem
  have hlen_eq : (xs.map Fin.val).length = xs.length := List.length_map ..
  rw [← hlen_eq]
  have hsub_range : ∀ n ∈ xs.map Fin.val, n ∈ List.range m := fun n hn => by
    rw [List.mem_range]; exact hmap_active n hn
  apply nodup_subset_length_le hmap_nodup hsub_range
  exact Nat.le_of_eq List.length_range

/-- For active sw, `(rtlSeenLabels sw).length ≤ m`. -/
theorem rtlSeenLabels_length_le_m_active {m : Nat} {sw : ShapeWord}
    (hactive : ShapeWord.Active m sw) : (rtlSeenLabels sw).length ≤ m := by
  apply nodup_active_labels_length_le (rtlSeenLabels_nodup sw)
  intro l hl
  exact rtlSeenLabels_active hactive hl

-- For our use, we only care that the labels in `mapLabel σ sw` are < m, which
-- is captured indirectly via `mapLabel_rtlPerm_mem_canonical`.

/-! ### Membership of mapLabel-renamed words in `canonicalShapeWordsUpToOfLength` -/

/-- The shapeStepsAt produces exactly the four step-types at label `i`. -/
theorem mapLabel_step_mem_shapeStepsAt (σ : ShapeLabel → ShapeLabel) (s : ShapeStep) :
    s.mapLabel σ ∈ shapeStepsAt (σ s.label) := by
  cases s with
  | Ap i =>
    show ShapeStep.Ap (σ i) ∈ shapeStepsAt (σ i)
    unfold shapeStepsAt
    exact List.mem_cons_self
  | Am i =>
    show ShapeStep.Am (σ i) ∈ shapeStepsAt (σ i)
    unfold shapeStepsAt
    exact List.mem_cons_of_mem _ List.mem_cons_self
  | Cp i =>
    show ShapeStep.Cp (σ i) ∈ shapeStepsAt (σ i)
    unfold shapeStepsAt
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | Cm i =>
    show ShapeStep.Cm (σ i) ∈ shapeStepsAt (σ i)
    unfold shapeStepsAt
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))

/-- `canonicalShapeWordsUpTo` is monotone in the length parameter. -/
theorem canonicalShapeWordsUpTo_mono (m : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂)
    {w : ShapeWord} (hw : w ∈ canonicalShapeWordsUpTo m r₁) :
    w ∈ canonicalShapeWordsUpTo m r₂ := by
  unfold canonicalShapeWordsUpTo at hw ⊢
  rw [List.mem_flatMap] at hw ⊢
  obtain ⟨k, hk_in, hk⟩ := hw
  refine ⟨k, ?_, hk⟩
  rw [List.mem_range] at hk_in ⊢
  omega

/-- A word in `canonicalShapeWordsUpToOfLength m r` is also in `canonicalShapeWordsUpTo m r`. -/
theorem mem_canonicalShapeWordsUpTo_of_mem_length (m r : Nat) {w : ShapeWord}
    (h : w ∈ canonicalShapeWordsUpToOfLength m r) : w ∈ canonicalShapeWordsUpTo m r := by
  unfold canonicalShapeWordsUpTo
  rw [List.mem_flatMap]
  refine ⟨r, ?_, h⟩
  rw [List.mem_range]
  omega

/-- For active sw and `m ≤ 8`, `mapLabel (rtlPerm sw) sw ∈ canonicalShapeWordsUpToOfLength m sw.length`. -/
theorem mapLabel_rtlPerm_mem_canonical {m : Nat} {sw : ShapeWord}
    (hactive : ShapeWord.Active m sw) (hm : m ≤ 8) :
    ShapeWord.mapLabel (rtlPerm sw) sw ∈ canonicalShapeWordsUpToOfLength m sw.length := by
  induction sw with
  | nil =>
    show ShapeWord.mapLabel (rtlPerm []) [] ∈ canonicalShapeWordsUpToOfLength m 0
    show ([] : ShapeWord) ∈ canonicalShapeWordsUpToOfLength m 0
    show ([] : ShapeWord) ∈ [[]]
    exact List.mem_singleton.mpr rfl
  | cons s ss ih =>
    have hactive_ss : ShapeWord.Active m ss :=
      fun t ht => hactive t (List.mem_cons_of_mem _ ht)
    have hactive_s : ShapeStep.Active m s := hactive s List.mem_cons_self
    have hih := ih hactive_ss
    show ShapeWord.mapLabel (rtlPerm (s :: ss)) (s :: ss)
        ∈ canonicalShapeWordsUpToOfLength m (s :: ss).length
    -- (s :: ss).length = ss.length + 1
    -- canonicalShapeWordsUpToOfLength m (ss.length + 1) = (canonicalShapeWordsUpToOfLength m ss.length).flatMap ...
    show ShapeWord.mapLabel (rtlPerm (s :: ss)) (s :: ss)
        ∈ canonicalShapeWordsUpToOfLength m (ss.length + 1)
    rw [show canonicalShapeWordsUpToOfLength m (ss.length + 1)
          = (canonicalShapeWordsUpToOfLength m ss.length).flatMap (fun w =>
              (canonicalLabelsUpTo m (shapeUsedCount w)).flatMap (fun i =>
                (shapeStepsAt i).map (fun s => s :: w))) from rfl]
    rw [List.mem_flatMap]
    -- We pick w = mapLabel (rtlPerm ss) ss.
    refine ⟨ShapeWord.mapLabel (rtlPerm ss) ss, ?_, ?_⟩
    · exact hih
    · rw [List.mem_flatMap]
      -- Now we pick i = (rtlPerm (s :: ss) s.label).
      have hσ_label : (rtlPerm (s :: ss)) s.label
          = (s.mapLabel (rtlPerm (s :: ss))).label := by
        rw [ShapeStep.label_mapLabel]
      refine ⟨(rtlPerm (s :: ss)) s.label, ?_, ?_⟩
      · -- (rtlPerm (s :: ss)) s.label ∈ canonicalLabelsUpTo m (shapeUsedCount (mapLabel σ_ss ss))
        unfold canonicalLabelsUpTo
        rw [List.mem_filter]
        refine ⟨List.mem_finRange _, ?_⟩
        apply decide_eq_true
        -- Show: ((rtlPerm (s :: ss)) s.label).val < min(shapeUsedCount w + 1, min m 8)
        --   where w = mapLabel (rtlPerm ss) ss.
        -- shapeUsedCount w = (rtlSeenLabels ss).length.
        rw [show shapeUsedCount (ShapeWord.mapLabel (rtlPerm ss) ss) = (rtlSeenLabels ss).length
            from shapeUsedCount_mapLabel_rtlPerm ss]
        rw [rtlPerm_val]
        -- Two cases on hmem.
        by_cases hmem : s.label ∈ rtlSeenLabels ss
        · -- σ s.label = labelIdx (rtlOrderedLabels (s :: ss)) s.label.
          have hs_mem_full : s.label ∈ rtlSeenLabels (s :: ss) := by
            rw [rtlSeenLabels_cons, if_pos hmem]; exact hmem
          rw [labelIdx_rtlOrderedLabels_of_mem_seen hs_mem_full]
          rw [labelIdx_rtlSeenLabels_cons_of_mem s ss hmem]
          have hidx_lt : labelIdx (rtlSeenLabels ss) s.label < (rtlSeenLabels ss).length :=
            labelIdx_lt_length hmem
          have hseen_le_m : (rtlSeenLabels ss).length ≤ m :=
            rtlSeenLabels_length_le_m_active hactive_ss
          show labelIdx (rtlSeenLabels ss) s.label
              < Nat.min ((rtlSeenLabels ss).length + 1) (Nat.min m 8)
          have hmin_m8 : Nat.min m 8 = m := Nat.min_eq_left hm
          rw [hmin_m8]
          -- labelIdx < (rtlSeenLabels ss).length ≤ m.  So < min((rtlSeenLabels ss).length + 1, m).
          have h_le : labelIdx (rtlSeenLabels ss) s.label + 1 ≤ (rtlSeenLabels ss).length + 1 :=
            Nat.add_le_add_right (Nat.le_of_lt hidx_lt) 1
          have h_le_m : labelIdx (rtlSeenLabels ss) s.label < m :=
            Nat.lt_of_lt_of_le hidx_lt hseen_le_m
          have h_le_min : labelIdx (rtlSeenLabels ss) s.label
              < Nat.min ((rtlSeenLabels ss).length + 1) m := by
            apply Nat.lt_min.mpr
            exact ⟨Nat.lt_of_lt_of_le hidx_lt (Nat.le_succ _), h_le_m⟩
          exact h_le_min
        · -- σ s.label = (rtlSeenLabels ss).length (the "fresh" position).
          have hs_mem_full : s.label ∈ rtlSeenLabels (s :: ss) := by
            rw [rtlSeenLabels_cons, if_neg hmem]
            exact List.mem_append.mpr (Or.inr List.mem_cons_self)
          rw [labelIdx_rtlOrderedLabels_of_mem_seen hs_mem_full]
          rw [rtlSeenLabels_cons, if_neg hmem]
          rw [labelIdx_append_right hmem, labelIdx_singleton_self]
          have hseen_cons_le_m : (rtlSeenLabels (s :: ss)).length ≤ m :=
            rtlSeenLabels_length_le_m_active hactive
          rw [rtlSeenLabels_cons, if_neg hmem, List.length_append] at hseen_cons_le_m
          show (rtlSeenLabels ss).length + 0 < Nat.min ((rtlSeenLabels ss).length + 1) (Nat.min m 8)
          have hmin_m8 : Nat.min m 8 = m := Nat.min_eq_left hm
          rw [hmin_m8]
          -- hseen_cons_le_m says (rtlSeenLabels ss).length + [s.label].length ≤ m, i.e. _+1 ≤ m.
          have hone : ([s.label] : List ShapeLabel).length = 1 := rfl
          rw [hone] at hseen_cons_le_m
          have hmin_eq : Nat.min ((rtlSeenLabels ss).length + 1) m = (rtlSeenLabels ss).length + 1 :=
            Nat.min_eq_left hseen_cons_le_m
          rw [hmin_eq]
          omega
      · -- shapeStep ∈ shapeStepsAt i with the right structure.
        rw [List.mem_map]
        refine ⟨s.mapLabel (rtlPerm (s :: ss)), ?_, ?_⟩
        · -- s.mapLabel σ ∈ shapeStepsAt (σ s.label).
          exact mapLabel_step_mem_shapeStepsAt _ s
        · -- s_mapped :: mapLabel σ_full ss = mapLabel σ_full (s :: ss).
          -- mapLabel_cons gives: mapLabel σ (s :: ss) = s.mapLabel σ :: mapLabel σ ss.
          show s.mapLabel (rtlPerm (s :: ss)) :: ShapeWord.mapLabel (rtlPerm ss) ss
              = ShapeWord.mapLabel (rtlPerm (s :: ss)) (s :: ss)
          rw [ShapeWord.mapLabel_cons, mapLabel_rtlPerm_cons_tail s ss]

/-! ### Endpoint membership: actual theorems

The membership lemmas — that a `shapeEndpointInfOfWord w` (resp. mod variant) lies
in the canonical endpoint list — using the `mapLabel + rtlPerm` infrastructure. -/

/-- **Inf membership**: for a word with length ≤ r ≤ 8, its `shapeEndpointInfOfWord`
lies in `shapeEndpointsUpTo (activeRank k) r`. -/
theorem shapeEndpointInf_mem_endpoints {k : Nat} [NeZero k] {w : Word k} {r : Nat}
    (h : w.length ≤ r) (hr : r ≤ 8) :
    shapeEndpointInfOfWord w ∈ shapeEndpointsUpTo (activeRank k) r := by
  -- w.length ≤ 8 from h and hr.
  have hw : w.length ≤ 8 := Nat.le_trans h hr
  -- Get encodeWord = some (sw, data); sw is active.
  obtain ⟨sw, data, _hcount, henc, hlen, hactive, _, _⟩ :=
    encodeWord_eval_correspondence w hw
  -- shapeEndpointInfOfWord w = (eval sw).canon.
  rw [shapeEndpointInfOfWord_eq henc]
  -- sw is active.  σ := rtlPerm sw is a bijection on Fin 8.
  have hm8 : activeRank k ≤ 8 := Nat.min_le_right k 8
  -- mapLabel σ sw is in canonicalShapeWordsUpToOfLength (activeRank k) sw.length.
  have hmem_canon : ShapeWord.mapLabel (rtlPerm sw) sw
      ∈ canonicalShapeWordsUpToOfLength (activeRank k) sw.length :=
    mapLabel_rtlPerm_mem_canonical hactive hm8
  -- Hence in canonicalShapeWordsUpTo (activeRank k) r (since sw.length = w.length ≤ r).
  have hmem_upto : ShapeWord.mapLabel (rtlPerm sw) sw
      ∈ canonicalShapeWordsUpTo (activeRank k) r := by
    have hmem_upto_swlen : ShapeWord.mapLabel (rtlPerm sw) sw
        ∈ canonicalShapeWordsUpTo (activeRank k) sw.length :=
      mem_canonicalShapeWordsUpTo_of_mem_length _ _ hmem_canon
    rw [hlen] at hmem_upto_swlen
    exact canonicalShapeWordsUpTo_mono _ h hmem_upto_swlen
  -- Hence its canon-eval is in shapeEndpointsUpTo (activeRank k) r.
  unfold shapeEndpointsUpTo
  rw [List.mem_map]
  refine ⟨ShapeWord.mapLabel (rtlPerm sw) sw, hmem_upto, ?_⟩
  -- canon of eval mapLabel = canon of eval sw.
  exact ShapeWord.eval_mapLabel_canon (rtlPerm_injective sw) (rtlPerm_surjective sw) sw

/-- **Mod membership**: for a word with length ≤ r ≤ 8, its `shapeEndpointModOfWord`
lies in `shapeEndpointsUpToMod (activeRank k) n r`. -/
theorem shapeEndpointMod_mem_endpoints {k n : Nat} [NeZero k] [NeZero n] {w : Word k}
    {r : Nat} (h : w.length ≤ r) (hr : r ≤ 8) :
    shapeEndpointModOfWord n w ∈ shapeEndpointsUpToMod (activeRank k) n r := by
  have hw : w.length ≤ 8 := Nat.le_trans h hr
  obtain ⟨sw, data, _hcount, henc, hlen, hactive, _, _⟩ :=
    encodeWord_eval_correspondence w hw
  rw [shapeEndpointModOfWord_eq henc]
  have hm8 : activeRank k ≤ 8 := Nat.min_le_right k 8
  have hmem_canon : ShapeWord.mapLabel (rtlPerm sw) sw
      ∈ canonicalShapeWordsUpToOfLength (activeRank k) sw.length :=
    mapLabel_rtlPerm_mem_canonical hactive hm8
  have hmem_upto : ShapeWord.mapLabel (rtlPerm sw) sw
      ∈ canonicalShapeWordsUpTo (activeRank k) r := by
    have hmem_upto_swlen : ShapeWord.mapLabel (rtlPerm sw) sw
        ∈ canonicalShapeWordsUpTo (activeRank k) sw.length :=
      mem_canonicalShapeWordsUpTo_of_mem_length _ _ hmem_canon
    rw [hlen] at hmem_upto_swlen
    exact canonicalShapeWordsUpTo_mono _ h hmem_upto_swlen
  -- shapeEndpointsUpToMod m n r = (shapeEndpointsUpTo m r).map (fun x => (x.reduceMod n).canon).
  unfold shapeEndpointsUpToMod
  unfold shapeEndpointsUpTo
  rw [List.map_map, List.mem_map]
  refine ⟨ShapeWord.mapLabel (rtlPerm sw) sw, hmem_upto, ?_⟩
  -- Goal: ((eval (mapLabel σ sw)).canon.reduceMod n).canon = ((eval sw).reduceMod n).canon
  show ((ShapeWord.eval (ShapeWord.mapLabel (rtlPerm sw) sw)).canon.reduceMod n).canon
      = ((ShapeWord.eval sw).reduceMod n).canon
  -- Use canon_reduceMod_canon to remove the outer canon-reduceMod-canon.
  rw [canon_reduceMod_canon]
  -- Goal: ((eval (mapLabel σ sw)).reduceMod n).canon = ((eval sw).reduceMod n).canon.
  exact ShapeWord.eval_mapLabel_reduceMod_canon
    (rtlPerm_injective sw) (rtlPerm_surjective sw) n sw

/-! ### Unconditional transfer lemmas -/

/-- **Unconditional transfer (mod variant)**: from `distLe k n 1 r q`, conclude
`shapeDistLeMod = true` on the shape endpoint of `wq`. -/
theorem actual_distLe_to_shapeDistLe_mod {k n : Nat} [NeZero k] [NeZero n]
    {wq : Word k} {r : Nat} {q : X k n}
    (hr : r ≤ 8) (hwq : wq.length ≤ 8) (hq : q = evalWord k n wq)
    (hd : distLe k n (1 : X k n) r q) :
    shapeDistLeMod (activeRank k) n r (shapeEndpointModOfWord n wq) = true := by
  obtain ⟨wv, hlenv, hqv⟩ := hd
  rw [one_mul_X] at hqv
  have hev : evalWord k n wv = evalWord k n wq := hqv.symm.trans hq
  have hwv8 : wv.length ≤ 8 := Nat.le_trans hlenv hr
  have hmod_eq : shapeEndpointModOfWord n wv = shapeEndpointModOfWord n wq :=
    shapeEndpointMod_eq_of_evalWord_eq hwv8 hwq hev
  have hmem_wv : shapeEndpointModOfWord n wv ∈ shapeEndpointsUpToMod (activeRank k) n r :=
    shapeEndpointMod_mem_endpoints hlenv hr
  have hmem_wq : shapeEndpointModOfWord n wq ∈ shapeEndpointsUpToMod (activeRank k) n r :=
    hmod_eq ▸ hmem_wv
  show shapeDistLeModIn (shapeEndpointsUpToMod (activeRank k) n r) n
        (shapeEndpointModOfWord n wq) = true
  unfold shapeDistLeModIn
  rw [List.any_eq_true]
  refine ⟨shapeEndpointModOfWord n wq, hmem_wq, ?_⟩
  apply ShapeNF.beq_of_eq
  obtain ⟨sw_wq, data_wq, _hcount, henc_wq, _hlen, _hactive, _hinterpWord, _hinterpNF⟩ :=
    encodeWord_eval_correspondence wq hwq
  rw [shapeEndpointModOfWord_eq henc_wq]
  rw [canon_reduceMod_canon]
  rw [ShapeNF.reduceMod_idempotent (Nat.pos_of_ne_zero (NeZero.ne n))]

/-- **Unconditional transfer (inf variant, large `n`)**: from `distLe k n 1 r q`,
conclude `shapeDistLeInf = true` on the shape endpoint of `wq`. -/
theorem actual_distLe_to_shapeDistLe_inf_large {k n : Nat} [NeZero k] [NeZero n]
    (hn : 17 ≤ n)
    {wq : Word k} {r : Nat} {q : X k n}
    (hbudget : r + wq.length ≤ 8)
    (hq : q = evalWord k n wq)
    (hd : distLe k n (1 : X k n) r q) :
    shapeDistLeInf (activeRank k) r (shapeEndpointInfOfWord wq) = true := by
  obtain ⟨wv, hlenv, hqv⟩ := hd
  rw [one_mul_X] at hqv
  have hev : evalWord k n wv = evalWord k n wq := hqv.symm.trans hq
  have hcomb : wv.length + wq.length ≤ 8 := by
    have : wv.length ≤ r := hlenv
    omega
  have hinf_eq : shapeEndpointInfOfWord wv = shapeEndpointInfOfWord wq :=
    shapeEndpointInf_eq_of_evalWord_eq_large hn hcomb hev
  have hr : r ≤ 8 := by omega
  have hmem_wv : shapeEndpointInfOfWord wv ∈ shapeEndpointsUpTo (activeRank k) r :=
    shapeEndpointInf_mem_endpoints hlenv hr
  have hmem_wq : shapeEndpointInfOfWord wq ∈ shapeEndpointsUpTo (activeRank k) r :=
    hinf_eq ▸ hmem_wv
  show shapeDistLeInfIn (shapeEndpointsUpTo (activeRank k) r) (shapeEndpointInfOfWord wq) = true
  unfold shapeDistLeInfIn
  rw [List.any_eq_true]
  refine ⟨shapeEndpointInfOfWord wq, hmem_wq, ?_⟩
  apply ShapeNF.beq_of_eq
  have hwq8 : wq.length ≤ 8 := by omega
  obtain ⟨sw_wq, data_wq, _hcount, henc_wq, _hlen, _hactive, _, _⟩ :=
    encodeWord_eval_correspondence wq hwq8
  rw [shapeEndpointInfOfWord_eq henc_wq]
  exact (ShapeNF.canon_canon _).symm

/-! ### Packet 7c5c-3a: label-sort by pair, canon-relabel construction

`pairKey y l = (y.a l, y.c l)` is the lex-comparable "key" of a label under `y`.
`sortLabelsByPair y` sorts a list of labels by this key, in lockstep with
`sortPairs` on the pair-list image (`map_sortLabelsByPair`).  This lets us
construct, for a given `y`, a Fin-8 permutation that takes `y` to `y.canon`
(`relabel_yCanonPerm_eq_canon`), which together with `y.canon = x` produces
the σ asked for in target A.

The construction also tracks active vs inactive label structure: for
`y.activeSupport m` (and `m ≤ 8`), the permutation maps active slots to
active labels and inactive to inactive (so `mapLabel` of an Active word stays
Active in target B). -/

/-- The lex-comparable "key" of a label under `y`: the `(a, c)` pair. -/
def pairKey (y : ShapeNF) (l : ShapeLabel) : Int × Int := (y.a l, y.c l)

/-- Insertion of label `l` into a (presumed sorted) list of labels, sorting by
`pairKey y _`. -/
def insertLabelByPair (y : ShapeNF) (l : ShapeLabel) :
    List ShapeLabel → List ShapeLabel
  | [] => [l]
  | l' :: ls' =>
    if pairLe (pairKey y l) (pairKey y l') then l :: l' :: ls'
    else l' :: insertLabelByPair y l ls'

/-- Insertion sort of a list of labels under `pairKey y _`. -/
def sortLabelsByPair (y : ShapeNF) : List ShapeLabel → List ShapeLabel
  | [] => []
  | l :: ls => insertLabelByPair y l (sortLabelsByPair y ls)

theorem insertLabelByPair_length (y : ShapeNF) (l : ShapeLabel) :
    ∀ ls : List ShapeLabel, (insertLabelByPair y l ls).length = ls.length + 1
  | [] => rfl
  | l' :: ls' => by
    unfold insertLabelByPair
    by_cases h : pairLe (pairKey y l) (pairKey y l') = true
    · rw [if_pos h]
      show (l :: l' :: ls').length = (l' :: ls').length + 1
      rw [List.length_cons]
    · rw [if_neg h]
      show (l' :: insertLabelByPair y l ls').length = (l' :: ls').length + 1
      rw [List.length_cons, List.length_cons, insertLabelByPair_length y l ls']

theorem sortLabelsByPair_length (y : ShapeNF) :
    ∀ ls : List ShapeLabel, (sortLabelsByPair y ls).length = ls.length
  | [] => rfl
  | l :: ls => by
    show (insertLabelByPair y l (sortLabelsByPair y ls)).length = (l :: ls).length
    rw [insertLabelByPair_length, sortLabelsByPair_length y ls, List.length_cons]

theorem mem_insertLabelByPair (y : ShapeNF) (l : ShapeLabel) :
    ∀ {ls : List ShapeLabel} {l' : ShapeLabel},
      l' ∈ insertLabelByPair y l ls ↔ l' = l ∨ l' ∈ ls
  | [], l' => by
    show l' ∈ ([l] : List ShapeLabel) ↔ l' = l ∨ l' ∈ ([] : List ShapeLabel)
    rw [List.mem_singleton]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | h)
      · exact h
      · cases h
  | l₀ :: ls', l' => by
    unfold insertLabelByPair
    by_cases hcmp : pairLe (pairKey y l) (pairKey y l₀) = true
    · rw [if_pos hcmp]
      constructor
      · intro h
        rcases List.mem_cons.mp h with hh | hh
        · exact Or.inl hh
        · exact Or.inr hh
      · rintro (hh | hh)
        · subst hh; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hh
    · rw [if_neg hcmp]
      constructor
      · intro h
        rcases List.mem_cons.mp h with hh | hh
        · subst hh
          exact Or.inr List.mem_cons_self
        · rcases (mem_insertLabelByPair y l).mp hh with hl | hls
          · exact Or.inl hl
          · exact Or.inr (List.mem_cons_of_mem _ hls)
      · rintro (hh | hh)
        · -- hh : l' = l
          exact List.mem_cons_of_mem _ ((mem_insertLabelByPair y l).mpr (Or.inl hh))
        · rcases List.mem_cons.mp hh with hhh | hhh
          · subst hhh; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((mem_insertLabelByPair y l).mpr (Or.inr hhh))

theorem mem_sortLabelsByPair (y : ShapeNF) :
    ∀ {ls : List ShapeLabel} {l' : ShapeLabel},
      l' ∈ sortLabelsByPair y ls ↔ l' ∈ ls
  | [], l' => by
    show l' ∈ ([] : List ShapeLabel) ↔ l' ∈ ([] : List ShapeLabel)
    exact Iff.rfl
  | l :: ls, l' => by
    show l' ∈ insertLabelByPair y l (sortLabelsByPair y ls) ↔ l' ∈ l :: ls
    rw [mem_insertLabelByPair, mem_sortLabelsByPair]
    constructor
    · rintro (h | h)
      · subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    · intro h
      rcases List.mem_cons.mp h with hh | hh
      · exact Or.inl hh
      · exact Or.inr hh

theorem insertLabelByPair_nodup (y : ShapeNF) (l : ShapeLabel)
    {ls : List ShapeLabel} (hl : l ∉ ls) (hnodup : ls.Nodup) :
    (insertLabelByPair y l ls).Nodup := by
  induction ls with
  | nil =>
    show ([l] : List ShapeLabel).Nodup
    exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | cons l₀ ls' ih =>
    unfold insertLabelByPair
    have hl_not_l₀ : l ≠ l₀ := fun heq => hl (heq ▸ List.mem_cons_self)
    have hl_not_ls' : l ∉ ls' := fun hh => hl (List.mem_cons_of_mem _ hh)
    have hnodup' : ls'.Nodup := (List.nodup_cons.mp hnodup).2
    have hl₀_not_ls' : l₀ ∉ ls' := (List.nodup_cons.mp hnodup).1
    by_cases hcmp : pairLe (pairKey y l) (pairKey y l₀) = true
    · rw [if_pos hcmp]
      rw [List.nodup_cons]
      refine ⟨?_, hnodup⟩
      intro h
      rcases List.mem_cons.mp h with hh | hh
      · exact hl_not_l₀ hh
      · exact hl_not_ls' hh
    · rw [if_neg hcmp]
      have ihres := ih hl_not_ls' hnodup'
      rw [List.nodup_cons]
      refine ⟨?_, ihres⟩
      intro h
      rw [mem_insertLabelByPair] at h
      rcases h with hh | hh
      · exact hl_not_l₀ hh.symm
      · exact hl₀_not_ls' hh

theorem sortLabelsByPair_nodup (y : ShapeNF) :
    ∀ {ls : List ShapeLabel}, ls.Nodup → (sortLabelsByPair y ls).Nodup
  | [], _ => List.nodup_nil
  | l :: ls, hnodup => by
    have hl_not_ls : l ∉ ls := (List.nodup_cons.mp hnodup).1
    have hnodup' : ls.Nodup := (List.nodup_cons.mp hnodup).2
    have ihres := sortLabelsByPair_nodup y hnodup'
    have hl_not_sorted : l ∉ sortLabelsByPair y ls :=
      fun h => hl_not_ls ((mem_sortLabelsByPair y).mp h)
    show (insertLabelByPair y l (sortLabelsByPair y ls)).Nodup
    exact insertLabelByPair_nodup y l hl_not_sorted ihres

theorem map_insertLabelByPair (y : ShapeNF) (l : ShapeLabel) :
    ∀ ls : List ShapeLabel,
      (insertLabelByPair y l ls).map (pairKey y)
        = insertPair (pairKey y l) (ls.map (pairKey y))
  | [] => by
    show ([l] : List ShapeLabel).map (pairKey y)
        = insertPair (pairKey y l) (([] : List ShapeLabel).map (pairKey y))
    show [pairKey y l] = insertPair (pairKey y l) []
    rfl
  | l' :: ls' => by
    unfold insertLabelByPair
    by_cases hcmp : pairLe (pairKey y l) (pairKey y l') = true
    · rw [if_pos hcmp]
      show (l :: l' :: ls').map (pairKey y)
          = insertPair (pairKey y l) ((l' :: ls').map (pairKey y))
      show pairKey y l :: pairKey y l' :: (ls'.map (pairKey y))
          = insertPair (pairKey y l) (pairKey y l' :: (ls'.map (pairKey y)))
      unfold insertPair
      rw [if_pos hcmp]
    · rw [if_neg hcmp]
      show (l' :: insertLabelByPair y l ls').map (pairKey y)
          = insertPair (pairKey y l) ((l' :: ls').map (pairKey y))
      show pairKey y l' :: (insertLabelByPair y l ls').map (pairKey y)
          = insertPair (pairKey y l) (pairKey y l' :: (ls'.map (pairKey y)))
      rw [map_insertLabelByPair y l ls']
      show pairKey y l' :: insertPair (pairKey y l) (ls'.map (pairKey y))
          = insertPair (pairKey y l) (pairKey y l' :: (ls'.map (pairKey y)))
      -- RHS = (if pairLe ... then ... else pairKey y l' :: insertPair ...) = (else branch).
      show pairKey y l' :: insertPair (pairKey y l) (ls'.map (pairKey y))
          = (if pairLe (pairKey y l) (pairKey y l') then
              pairKey y l :: pairKey y l' :: (ls'.map (pairKey y))
            else pairKey y l' :: insertPair (pairKey y l) (ls'.map (pairKey y)))
      rw [if_neg hcmp]

theorem map_sortLabelsByPair (y : ShapeNF) :
    ∀ ls : List ShapeLabel,
      (sortLabelsByPair y ls).map (pairKey y)
        = sortPairs (ls.map (pairKey y))
  | [] => rfl
  | l :: ls => by
    show (insertLabelByPair y l (sortLabelsByPair y ls)).map (pairKey y)
        = sortPairs ((l :: ls).map (pairKey y))
    rw [map_insertLabelByPair, map_sortLabelsByPair y ls]
    show insertPair (pairKey y l) (sortPairs (ls.map (pairKey y)))
        = sortPairs (pairKey y l :: ls.map (pairKey y))
    rfl

/-! #### Active-nonzero / active-zero / inactive label partition -/

/-- Active labels (in `Fin 8`) where `y` has a nonzero pair. -/
def activeNzLabels (y : ShapeNF) (m : Nat) : List ShapeLabel :=
  (activeFin8 m).filter (fun l => decide ((y.a l, y.c l) ≠ (0, 0)))

/-- Active labels (in `Fin 8`) where `y` has a zero pair. -/
def activeZLabels (y : ShapeNF) (m : Nat) : List ShapeLabel :=
  (activeFin8 m).filter (fun l => decide ((y.a l, y.c l) = (0, 0)))

/-- Inactive labels (in `Fin 8`): `l.val ≥ m`. -/
def inactiveLabels (m : Nat) : List ShapeLabel :=
  (List.finRange 8).filter (fun l => decide (m ≤ l.val))

theorem mem_activeNzLabels {y : ShapeNF} {m : Nat} {l : ShapeLabel} :
    l ∈ activeNzLabels y m ↔ l.val < m ∧ (y.a l, y.c l) ≠ (0, 0) := by
  unfold activeNzLabels
  rw [List.mem_filter]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨activeFin8_mem h1, of_decide_eq_true h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨mem_activeFin8.mpr h1, decide_eq_true h2⟩

theorem mem_activeZLabels {y : ShapeNF} {m : Nat} {l : ShapeLabel} :
    l ∈ activeZLabels y m ↔ l.val < m ∧ (y.a l, y.c l) = (0, 0) := by
  unfold activeZLabels
  rw [List.mem_filter]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨activeFin8_mem h1, of_decide_eq_true h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨mem_activeFin8.mpr h1, decide_eq_true h2⟩

theorem mem_inactiveLabels {m : Nat} {l : ShapeLabel} :
    l ∈ inactiveLabels m ↔ m ≤ l.val := by
  unfold inactiveLabels
  rw [List.mem_filter]
  constructor
  · intro ⟨_, h⟩; exact of_decide_eq_true h
  · intro h; exact ⟨List.mem_finRange _, decide_eq_true h⟩

theorem activeNzLabels_nodup (y : ShapeNF) (m : Nat) : (activeNzLabels y m).Nodup :=
  List.Nodup.filter' _ (activeFin8_nodup m)

theorem activeZLabels_nodup (y : ShapeNF) (m : Nat) : (activeZLabels y m).Nodup :=
  List.Nodup.filter' _ (activeFin8_nodup m)

theorem inactiveLabels_nodup (m : Nat) : (inactiveLabels m).Nodup :=
  List.Nodup.filter' _ (List.nodup_finRange 8)

/-- `activeNzLabels` and `activeZLabels` are disjoint. -/
theorem activeNzLabels_disjoint_activeZLabels (y : ShapeNF) (m : Nat) :
    ∀ a ∈ activeNzLabels y m, ∀ b ∈ activeZLabels y m, a ≠ b := by
  intro a ha b hb heq
  rw [mem_activeNzLabels] at ha
  rw [mem_activeZLabels] at hb
  subst heq
  exact ha.2 hb.2

/-- `activeNzLabels` and `inactiveLabels` are disjoint. -/
theorem activeNzLabels_disjoint_inactiveLabels (y : ShapeNF) (m : Nat) :
    ∀ a ∈ activeNzLabels y m, ∀ b ∈ inactiveLabels m, a ≠ b := by
  intro a ha b hb heq
  rw [mem_activeNzLabels] at ha
  rw [mem_inactiveLabels] at hb
  subst heq
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ha.1 hb)

/-- `activeZLabels` and `inactiveLabels` are disjoint. -/
theorem activeZLabels_disjoint_inactiveLabels (y : ShapeNF) (m : Nat) :
    ∀ a ∈ activeZLabels y m, ∀ b ∈ inactiveLabels m, a ≠ b := by
  intro a ha b hb heq
  rw [mem_activeZLabels] at ha
  rw [mem_inactiveLabels] at hb
  subst heq
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ha.1 hb)

/-! #### `activeNzLabels`, `activeZLabels`, `inactiveLabels` lengths and perms -/

/-- The activeFin8 m label list is the disjoint union of nonzero-pair and zero-pair
sublists. -/
theorem activeNzLabels_append_activeZLabels_perm (y : ShapeNF) (m : Nat) :
    (activeNzLabels y m ++ activeZLabels y m).Perm (activeFin8 m) := by
  -- These are filter on opposite predicates; use filter_append_perm.
  unfold activeNzLabels activeZLabels
  -- Note: activeZLabels y m = (activeFin8 m).filter (fun l => decide ((y.a l, y.c l) = (0, 0))).
  --       This is NOT (!decide (≠ (0,0))), but they have the same truth value.
  have hpred_eq : (fun l : ShapeLabel => decide ((y.a l, y.c l) = (0, 0)))
      = (fun l : ShapeLabel => !decide ((y.a l, y.c l) ≠ (0, 0))) := by
    funext l
    by_cases h : (y.a l, y.c l) = (0, 0)
    · rw [decide_eq_true h]
      have : ¬ ((y.a l, y.c l) ≠ (0, 0)) := fun hne => hne h
      rw [decide_eq_false this]; rfl
    · rw [decide_eq_false h]
      rw [decide_eq_true h]; rfl
  rw [hpred_eq]
  exact List.filter_append_perm _ _

/-- `activeFin8 m` perm-equivalent to `activeFin8 m` (already known via filter_append_perm).
But we want the LENGTH version: |activeNz| + |activeZ| = |activeFin8|. -/
theorem activeNzLabels_length_add_activeZLabels_length (y : ShapeNF) (m : Nat) :
    (activeNzLabels y m).length + (activeZLabels y m).length = (activeFin8 m).length := by
  have hperm := activeNzLabels_append_activeZLabels_perm y m
  have hlen := hperm.length_eq
  rw [List.length_append] at hlen
  exact hlen

/-- `activeFin8 m ++ inactiveLabels m` is a perm of `List.finRange 8`. -/
theorem activeFin8_append_inactiveLabels_perm (m : Nat) :
    (activeFin8 m ++ inactiveLabels m).Perm (List.finRange 8) := by
  unfold activeFin8 inactiveLabels
  have hpred_eq : (fun l : ShapeLabel => decide (m ≤ l.val))
      = (fun l : ShapeLabel => !decide (l.val < m)) := by
    funext l
    by_cases h : l.val < m
    · rw [decide_eq_true h]
      have hnot : ¬ (m ≤ l.val) := fun hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hm)
      rw [decide_eq_false hnot]; rfl
    · have hge : m ≤ l.val := Nat.le_of_not_lt h
      rw [decide_eq_true hge]
      rw [decide_eq_false h]; rfl
  rw [hpred_eq]
  exact List.filter_append_perm _ _

/-- `(activeFin8 m).length + (inactiveLabels m).length = 8`. -/
theorem activeFin8_length_add_inactiveLabels_length (m : Nat) :
    (activeFin8 m).length + (inactiveLabels m).length = 8 := by
  have hperm := activeFin8_append_inactiveLabels_perm m
  have hlen := hperm.length_eq
  rw [List.length_append, List.length_finRange] at hlen
  exact hlen

/-- `|activeNzLabels| + |activeZLabels| + |inactiveLabels| = 8`. -/
theorem orderedLabels_length_eq_8 (y : ShapeNF) (m : Nat) :
    (activeNzLabels y m).length + (activeZLabels y m).length + (inactiveLabels m).length = 8 := by
  rw [activeNzLabels_length_add_activeZLabels_length]
  exact activeFin8_length_add_inactiveLabels_length m

/-! #### `pairKey y` on filtered label sublists -/

/-- For y with activeSupport m, pairKey vanishes on inactive labels. -/
theorem pairKey_inactive_eq_zero {y : ShapeNF} {m : Nat} (hy : y.activeSupport m)
    {l : ShapeLabel} (hl : m ≤ l.val) : pairKey y l = (0, 0) := by
  have h := hy l hl
  unfold pairKey
  rw [h.1, h.2]

/-- Mapping pairKey over `inactiveLabels m` gives a list of `(0, 0)` (under activeSupport y). -/
theorem map_pairKey_inactiveLabels {y : ShapeNF} {m : Nat} (hy : y.activeSupport m) :
    (inactiveLabels m).map (pairKey y) =
      List.replicate (inactiveLabels m).length ((0 : Int), (0 : Int)) := by
  apply List.eq_replicate_iff.mpr
  refine ⟨?_, ?_⟩
  · rw [List.length_map]
  · intro p hp
    rw [List.mem_map] at hp
    obtain ⟨l, hl_mem, hl_eq⟩ := hp
    rw [mem_inactiveLabels] at hl_mem
    rw [← hl_eq]
    exact pairKey_inactive_eq_zero hy hl_mem

/-- Mapping pairKey over `activeZLabels y m` gives a list of `(0, 0)`. -/
theorem map_pairKey_activeZLabels (y : ShapeNF) (m : Nat) :
    (activeZLabels y m).map (pairKey y) =
      List.replicate (activeZLabels y m).length ((0 : Int), (0 : Int)) := by
  apply List.eq_replicate_iff.mpr
  refine ⟨?_, ?_⟩
  · rw [List.length_map]
  · intro p hp
    rw [List.mem_map] at hp
    obtain ⟨l, hl_mem, hl_eq⟩ := hp
    rw [mem_activeZLabels] at hl_mem
    rw [← hl_eq]
    exact hl_mem.2

/-! #### Equivalence of (activeNzLabels y m).map (pairKey y) and the nonzero pair list of y. -/

/-- The pair list of y. -/
theorem pairList_y_eq (y : ShapeNF) :
    (List.finRange 8).map (pairKey y)
      = (List.finRange 8).map (fun l => (y.a l, y.c l)) := by
  unfold pairKey; rfl

/-- For y with activeSupport m, the nonzero pair list of y equals
the map of pairKey y over the activeNzLabels y m. -/
theorem nz_pair_list_y_eq {y : ShapeNF} {m : Nat} (hy : y.activeSupport m) :
    ((List.finRange 8).map (fun l => (y.a l, y.c l))).filter (fun p => decide (p ≠ (0, 0)))
      = (activeNzLabels y m).map (pairKey y) := by
  -- Step 1: rewrite LHS using filter_map.
  rw [List.filter_map]
  -- Goal: (finRange 8).filter (...) .map ... = (activeNzLabels y m).map (pairKey y)
  unfold activeNzLabels
  unfold pairKey
  -- After unfold, RHS = ((activeFin8 m).filter ...) .map (fun l => (y.a l, y.c l)).
  congr 1
  unfold activeFin8
  rw [List.filter_filter]
  -- Goal: (finRange 8).filter ((predNz) ∘ pairKey y) = (finRange 8).filter (predNz && active).
  apply List.filter_congr
  intro l _
  -- LHS: ((fun p => decide(p ≠ (0,0))) ∘ (fun l => (y.a l, y.c l))) l = decide ((y.a l, y.c l) ≠ (0,0)).
  -- RHS: decide((y.a l, y.c l) ≠ (0,0)) && decide(l.val < m).
  show decide ((y.a l, y.c l) ≠ (0, 0))
      = (decide ((y.a l, y.c l) ≠ (0, 0)) && decide (l.val < m))
  by_cases hl : l.val < m
  · rw [decide_eq_true hl]
    rw [Bool.and_true]
  · have hge : m ≤ l.val := Nat.le_of_not_lt hl
    have hzero : (y.a l, y.c l) = (0, 0) := by
      have := hy l hge
      rw [this.1, this.2]
    rw [decide_eq_false hl]
    have hne : ¬ ((y.a l, y.c l) ≠ (0, 0)) := fun hn => hn hzero
    rw [decide_eq_false hne]
    rw [Bool.and_false]

/-! #### The yCanonOrderedLabels and yCanonPerm constructions -/

/-- The 8-label list obtained by sorting `y`'s active nonzero labels by pair, then
appending the active zero labels and the inactive labels.  This is a perm of
`List.finRange 8` (when `y.activeSupport m`), and its `pairKey y` image equals the
pair list of `y.canon`. -/
def yCanonOrderedLabels (y : ShapeNF) (m : Nat) : List ShapeLabel :=
  sortLabelsByPair y (activeNzLabels y m) ++ activeZLabels y m ++ inactiveLabels m

/-- Length of `yCanonOrderedLabels` = 8. -/
theorem yCanonOrderedLabels_length (y : ShapeNF) (m : Nat) :
    (yCanonOrderedLabels y m).length = 8 := by
  unfold yCanonOrderedLabels
  rw [List.length_append, List.length_append]
  rw [sortLabelsByPair_length]
  exact orderedLabels_length_eq_8 y m

/-- `yCanonOrderedLabels` is a perm of `List.finRange 8`. -/
theorem yCanonOrderedLabels_perm_finRange (y : ShapeNF) (m : Nat) :
    (yCanonOrderedLabels y m).Perm (List.finRange 8) := by
  unfold yCanonOrderedLabels
  -- sortLabelsByPair y (activeNzLabels y m) ~ activeNzLabels y m
  -- (via map invariance + length, but we need an explicit Perm lemma).
  -- Easier: use perm_iff_count.
  -- Step 1: orderedLabels ~ activeNzLabels ++ activeZLabels ++ inactiveLabels.
  -- Step 2: activeNzLabels ++ activeZLabels ~ activeFin8.
  -- Step 3: activeFin8 ++ inactiveLabels ~ finRange 8.
  -- For step 1, we need: sortLabelsByPair y L ~ L.
  -- This is provable as: maps of (pairKey y) of both sides are perm (via sortPairs_perm).
  -- But the perm is on the (pair) image, not on the labels themselves.
  -- Easier: prove sortLabelsByPair y L ~ L by structural induction directly.
  have hsort_perm : ∀ ls : List ShapeLabel,
      (sortLabelsByPair y ls).Perm ls := by
    intro ls
    induction ls with
    | nil => exact List.Perm.refl _
    | cons l ls ih =>
      show (insertLabelByPair y l (sortLabelsByPair y ls)).Perm (l :: ls)
      -- insertLabelByPair y l L ~ l :: L.
      have hins : (insertLabelByPair y l (sortLabelsByPair y ls)).Perm
          (l :: sortLabelsByPair y ls) := by
        induction (sortLabelsByPair y ls) with
        | nil => exact List.Perm.refl _
        | cons l₀ ls₀ ih₀ =>
          unfold insertLabelByPair
          by_cases hcmp : pairLe (pairKey y l) (pairKey y l₀) = true
          · rw [if_pos hcmp]
          · rw [if_neg hcmp]
            show (l₀ :: insertLabelByPair y l ls₀).Perm (l :: l₀ :: ls₀)
            exact (ih₀.cons l₀).trans (List.Perm.swap l l₀ ls₀)
      exact hins.trans (ih.cons l)
  have hperm1 : (sortLabelsByPair y (activeNzLabels y m) ++ activeZLabels y m).Perm
      (activeNzLabels y m ++ activeZLabels y m) :=
    (hsort_perm (activeNzLabels y m)).append_right _
  have hperm2 := activeNzLabels_append_activeZLabels_perm y m
  have hperm12 := hperm1.trans hperm2
  -- Now: (sorted ++ activeZ) ++ inactive ~ activeFin8 ++ inactive.
  have hperm3 : (sortLabelsByPair y (activeNzLabels y m) ++ activeZLabels y m
      ++ inactiveLabels m).Perm (activeFin8 m ++ inactiveLabels m) :=
    hperm12.append_right _
  exact hperm3.trans (activeFin8_append_inactiveLabels_perm m)

theorem yCanonOrderedLabels_nodup (y : ShapeNF) (m : Nat) :
    (yCanonOrderedLabels y m).Nodup := by
  have hperm := yCanonOrderedLabels_perm_finRange y m
  exact hperm.symm.nodup (List.nodup_finRange 8)

/-- `pairKey y` mapped over `yCanonOrderedLabels y m` equals the pair list of `y.canon`,
assuming `y.activeSupport m`. -/
theorem map_pairKey_yCanonOrderedLabels {y : ShapeNF} {m : Nat} (hy : y.activeSupport m) :
    (yCanonOrderedLabels y m).map (pairKey y)
      = (List.finRange 8).map (fun l => (y.canon.a l, y.canon.c l)) := by
  unfold yCanonOrderedLabels
  rw [List.map_append, List.map_append]
  rw [map_sortLabelsByPair]
  rw [map_pairKey_activeZLabels]
  rw [map_pairKey_inactiveLabels hy]
  rw [← nz_pair_list_y_eq hy]
  -- Now LHS = sortPairs(filter nz (pairList y)) ++ replicate len₁ (0,0) ++ replicate len₂ (0,0)
  -- where len₁ = (activeZLabels y m).length, len₂ = (inactiveLabels m).length.
  -- RHS = pair_list_canon y = sortPairs(nz) ++ replicate (8 - |nz|) (0,0).
  -- Need: len₁ + len₂ = 8 - |nz|.
  rw [pair_list_canon y]
  -- Goal: sortPairs(nz y) ++ replicate len₁ (0,0) ++ replicate len₂ (0,0)
  --     = sortPairs(nz y) ++ replicate (8 - |sortPairs(nz y)|) (0,0).
  rw [List.append_assoc]
  -- Now: sortPairs(nz y) ++ (replicate len₁ (0,0) ++ replicate len₂ (0,0))
  --   = sortPairs(nz y) ++ replicate (8 - |sortPairs(nz y)|) (0,0).
  congr 1
  -- Goal: replicate len₁ ++ replicate len₂ = replicate (8 - |sortPairs(nz y)|).
  rw [List.replicate_append_replicate]
  -- replicate (len₁ + len₂) (0,0) = replicate (8 - sortPairs.length) (0,0).
  congr 1
  -- Length manipulation: |activeZ| + |inactive| = 8 - |sortPairs(nz y)|.
  -- |sortPairs(nz y)| = |nz y| = |activeNz y m|.
  -- |activeNz| + |activeZ| + |inactive| = 8 (by orderedLabels_length_eq_8).
  have hsort_len : (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
        (fun p => decide (p ≠ (0, 0))))).length
      = (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
        (fun p => decide (p ≠ (0, 0)))).length :=
    (sortPairs_perm _).length_eq
  rw [hsort_len]
  rw [nz_pair_list_y_eq hy]
  rw [List.length_map]
  have hlen8 := orderedLabels_length_eq_8 y m
  omega

/-! #### The yCanonPerm: Fin 8 → Fin 8 indexing into orderedLabels -/

/-- The canon-producing permutation for `y` with `activeSupport m`: `σ l` is the
`l.val`-th entry of `yCanonOrderedLabels y m`. -/
def yCanonPerm (y : ShapeNF) (m : Nat) (l : ShapeLabel) : ShapeLabel :=
  (yCanonOrderedLabels y m)[l.val]'(by rw [yCanonOrderedLabels_length]; exact l.isLt)

/-- `yCanonPerm` is injective. -/
theorem yCanonPerm_injective (y : ShapeNF) (m : Nat) :
    Function.Injective (yCanonPerm y m) := by
  intro l₁ l₂ heq
  unfold yCanonPerm at heq
  -- (orderedLabels)[l₁.val] = (orderedLabels)[l₂.val].  By Nodup, indices match.
  have hnodup := yCanonOrderedLabels_nodup y m
  have hlt1 : l₁.val < (yCanonOrderedLabels y m).length := by
    rw [yCanonOrderedLabels_length]; exact l₁.isLt
  have hlt2 : l₂.val < (yCanonOrderedLabels y m).length := by
    rw [yCanonOrderedLabels_length]; exact l₂.isLt
  -- Use labelIdx_getElem: labelIdx xs (xs[k]) = k.  Then heq + labelIdx makes l₁.val = l₂.val.
  have hidx_eq_1 : labelIdx (yCanonOrderedLabels y m) ((yCanonOrderedLabels y m)[l₁.val]'hlt1)
      = l₁.val := labelIdx_getElem hnodup hlt1
  have hidx_eq_2 : labelIdx (yCanonOrderedLabels y m) ((yCanonOrderedLabels y m)[l₂.val]'hlt2)
      = l₂.val := labelIdx_getElem hnodup hlt2
  have hval : l₁.val = l₂.val := by
    rw [← hidx_eq_1, heq, hidx_eq_2]
  exact Fin.ext hval

/-- `yCanonPerm` is surjective. -/
theorem yCanonPerm_surjective (y : ShapeNF) (m : Nat) :
    Function.Surjective (yCanonPerm y m) := by
  intro l
  -- l ∈ yCanonOrderedLabels y m (since it's a perm of finRange 8).
  have hperm := yCanonOrderedLabels_perm_finRange y m
  have hl_mem : l ∈ yCanonOrderedLabels y m :=
    hperm.symm.mem_iff.mp (List.mem_finRange l)
  -- Find the index.
  obtain ⟨n, hn_lt, hn_eq⟩ := List.getElem_of_mem hl_mem
  -- n < length = 8.
  have hn8 : n < 8 := by rw [yCanonOrderedLabels_length] at hn_lt; exact hn_lt
  refine ⟨⟨n, hn8⟩, ?_⟩
  unfold yCanonPerm
  exact hn_eq

/-- `yCanonPerm` is bijective. -/
theorem yCanonPerm_bijective (y : ShapeNF) (m : Nat) :
    Function.Injective (yCanonPerm y m) ∧ Function.Surjective (yCanonPerm y m) :=
  ⟨yCanonPerm_injective y m, yCanonPerm_surjective y m⟩

/-! #### relabel via yCanonPerm produces y.canon. -/

/-- For y with `y.activeSupport m`, `(yCanonPerm y m) l`'s pairKey is `(y.canon.a l, y.canon.c l)`.
-/
theorem pairKey_yCanonPerm_eq {y : ShapeNF} {m : Nat} (hy : y.activeSupport m) (l : ShapeLabel) :
    pairKey y (yCanonPerm y m l) = (y.canon.a l, y.canon.c l) := by
  -- Reduce to: ((orderedLabels y m).map (pairKey y))[l.val] = ((finRange 8).map (...))[l.val].
  have hmap := map_pairKey_yCanonOrderedLabels hy
  have hlt : l.val < (yCanonOrderedLabels y m).length := by
    rw [yCanonOrderedLabels_length]; exact l.isLt
  have hlt_map_lhs : l.val < ((yCanonOrderedLabels y m).map (pairKey y)).length := by
    rw [List.length_map]; exact hlt
  have hlt_map_rhs : l.val < ((List.finRange 8).map (fun l => (y.canon.a l, y.canon.c l))).length := by
    rw [List.length_map, List.length_finRange]; exact l.isLt
  have h_rewrite_lhs :
      ((yCanonOrderedLabels y m).map (pairKey y))[l.val]'hlt_map_lhs
        = pairKey y ((yCanonOrderedLabels y m)[l.val]'hlt) := by
    rw [List.getElem_map]
  have h_rewrite_rhs :
      ((List.finRange 8).map (fun l => (y.canon.a l, y.canon.c l)))[l.val]'hlt_map_rhs
        = (y.canon.a l, y.canon.c l) := by
    rw [List.getElem_map]
    rw [List.getElem_finRange]
    -- Goal: (y.canon.a (Fin.cast _ ⟨l.val, _⟩), y.canon.c (Fin.cast _ ⟨l.val, _⟩)) = (y.canon.a l, y.canon.c l).
    -- The Fin.cast is between Fin 8 and Fin 8, so it's the identity.
    have hcast : (Fin.cast (List.length_finRange (n := 8)) ⟨l.val, _⟩ : Fin 8) = l := Fin.ext rfl
    rw [hcast]
  -- Both LHS = pairKey y (yCanonPerm y m l) (by def of yCanonPerm) and RHS = (y.canon.a l, y.canon.c l).
  -- From hmap, both list expressions are equal, so their l.val-th entries are equal.
  -- Use a congruence-by-list-equality argument.
  have hget_eq :
      ((yCanonOrderedLabels y m).map (pairKey y))[l.val]'hlt_map_lhs
        = ((List.finRange 8).map (fun l => (y.canon.a l, y.canon.c l)))[l.val]'hlt_map_rhs := by
    -- Use the fact that the two lists are equal (hmap).
    -- For equal lists, getElem at same idx are equal.
    have hcoll : (yCanonOrderedLabels y m).map (pairKey y)
        = (List.finRange 8).map (fun l => (y.canon.a l, y.canon.c l)) := hmap
    -- Use `eq.mpr` style or direct rewrite.
    -- The standard lemma is `List.getElem_congr_coll` or we can just rewrite.
    -- Simplest: split on hcoll using `subst` or `rw`.
    -- `rw [hcoll]` would rewrite LHS → RHS but the proof terms change.
    -- Use `simp only [hcoll]` or rewriting via congrArg.
    exact getElem_congr_coll hcoll
  unfold yCanonPerm
  rw [← h_rewrite_lhs]
  rw [hget_eq]
  rw [h_rewrite_rhs]

/-- For `y.activeSupport m`: relabelling `y` by `yCanonPerm y m` produces `y.canon`. -/
theorem relabel_yCanonPerm_eq_canon {y : ShapeNF} {m : Nat} (hy : y.activeSupport m) :
    ShapeNF.relabel (yCanonPerm y m) y = y.canon := by
  apply ShapeNF.ext
  · intro l
    show y.a (yCanonPerm y m l) = y.canon.a l
    have h := pairKey_yCanonPerm_eq hy l
    unfold pairKey at h
    -- h : (y.a (yCanonPerm y m l), y.c (yCanonPerm y m l)) = (y.canon.a l, y.canon.c l)
    exact (Prod.mk.inj h).1
  · intro l
    show y.c (yCanonPerm y m l) = y.canon.c l
    have h := pairKey_yCanonPerm_eq hy l
    unfold pairKey at h
    exact (Prod.mk.inj h).2
  · -- z preserved by relabel; canon also preserves z.
    show y.z = y.canon.z
    rfl

/-! #### Active-preservation of yCanonPerm -/

/-- For `y.activeSupport m` and `m ≤ 8`, `yCanonPerm y m` is active-preserving:
maps active labels (`< m`) to active labels. -/
theorem yCanonPerm_active_preserving {y : ShapeNF} {m : Nat}
    (_hy : y.activeSupport m) (hm : m ≤ 8) :
    ∀ i : ShapeLabel, i.val < m → (yCanonPerm y m i).val < m := by
  intro i hi
  -- yCanonPerm y m i = orderedLabels[i.val] where i.val < m.
  -- orderedLabels = sortLabelsByPair y (activeNzLabels y m) ++ activeZLabels y m ++ inactiveLabels m.
  -- The first two pieces sum to (activeFin8 m).length.  Below we want (activeFin8 m).length ≥ m,
  -- so that the i.val < m position lands in the first two pieces (active labels).
  -- Actually:
  -- |sortLabelsByPair y (activeNzLabels y m)| + |activeZLabels y m| = |activeNzLabels y m| + |activeZLabels y m|
  --                                                                 = |activeFin8 m|.
  -- We need: i.val < m ≤ |activeFin8 m|.  But |activeFin8 m| ≤ 8, and for m ≤ 8, what is it?
  -- Show: |activeFin8 m| ≥ m when m ≤ 8.  Actually equality holds.
  -- We have hm : m ≤ 8.  Then activeFin8 m has exactly m labels (0, 1, ..., m-1).
  -- For m ≤ 8: |activeFin8 m| = m.
  --   Proof: it's the filter of finRange 8 by val < m, with all labels in 0..7.
  --   So filtering keeps exactly labels with val < m, which are labels 0, 1, ..., m-1: m labels.
  -- TODO prove this length lemma if not already.
  -- Alternative: use mem_inactiveLabels to argue.
  -- yCanonPerm y m i = some entry in orderedLabels.  Show entry's val < m by showing entry
  -- is in (activeNzLabels y m) ∪ (activeZLabels y m).
  -- Approach: split on whether yCanonPerm y m i ∈ inactiveLabels m.
  -- If so, then yCanonPerm y m i.val ≥ m.  Use Nodup + position arg.
  -- Cleaner: directly determine the value.
  -- yCanonPerm y m i = orderedLabels[i.val].  i.val < m.
  -- If we can show i.val < (sortLabelsByPair y (activeNzLabels y m)).length
  --                + (activeZLabels y m).length, then the entry lies in the first two parts,
  -- hence in activeNzLabels ∪ activeZLabels ⊆ activeFin8.
  -- Length of first two parts = |activeNz y m| + |activeZ y m| = |activeFin8 m|.
  -- We need: i.val < |activeFin8 m|.
  -- Claim: |activeFin8 m| = min m 8 = m (since m ≤ 8).
  -- Prove the claim by countP.
  have hcountP : (List.finRange 8).countP (fun l : ShapeLabel => decide (l.val < m)) = m := by
    -- m ≤ 8.  Case split on each value of m.
    match m, hm with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | 8, _ => rfl
  have hactiveFin8_len : (activeFin8 m).length = m := by
    unfold activeFin8
    rw [← List.countP_eq_length_filter]
    exact hcountP
  have hsum_first_two : (sortLabelsByPair y (activeNzLabels y m) ++ activeZLabels y m).length = m := by
    rw [List.length_append, sortLabelsByPair_length]
    have := activeNzLabels_length_add_activeZLabels_length y m
    rw [hactiveFin8_len] at this
    exact this
  -- i.val < m = length of first two parts.
  have hlt_first_two : i.val < (sortLabelsByPair y (activeNzLabels y m) ++ activeZLabels y m).length := by
    rw [hsum_first_two]; exact hi
  -- yCanonPerm y m i lies in (sortLabelsByPair y (activeNzLabels y m) ++ activeZLabels y m).
  have hmem : yCanonPerm y m i ∈ sortLabelsByPair y (activeNzLabels y m) ++ activeZLabels y m := by
    -- yCanonPerm y m i = orderedLabels[i.val].
    -- orderedLabels = (first two) ++ inactive.
    -- Since i.val < |first two|, getElem at i.val on (first two ++ inactive) = getElem on first two.
    -- That element is in (first two).
    -- Direct argument: yCanonPerm y m i = (first two ++ inactive)[i.val]; getElem_append_left
    -- since i.val < |first two|.
    -- We expose the orderedLabels indexing as (first two ++ inactive)[i.val].
    have hlen8 : (sortLabelsByPair y (activeNzLabels y m) ++ activeZLabels y m
        ++ inactiveLabels m).length = 8 := by
      have h := yCanonOrderedLabels_length y m
      unfold yCanonOrderedLabels at h
      exact h
    have hlt8 : i.val < (sortLabelsByPair y (activeNzLabels y m) ++ activeZLabels y m
        ++ inactiveLabels m).length := by rw [hlen8]; exact i.isLt
    -- yCanonPerm y m i = (orderedLabels)[i.val] = (first two ++ inactive)[i.val].
    have hyc :
        yCanonPerm y m i
          = (sortLabelsByPair y (activeNzLabels y m) ++ activeZLabels y m
              ++ inactiveLabels m)[i.val]'hlt8 := rfl
    rw [hyc]
    -- Now reduce via getElem_append_left.
    rw [List.getElem_append_left]
    exact List.getElem_mem hlt_first_two
  rcases List.mem_append.mp hmem with h_in_nz | h_in_z
  · -- yCanonPerm y m i ∈ sortLabelsByPair y (activeNzLabels y m).
    have h_in_nz' : yCanonPerm y m i ∈ activeNzLabels y m :=
      (mem_sortLabelsByPair y (ls := activeNzLabels y m)).mp h_in_nz
    rw [mem_activeNzLabels] at h_in_nz'
    exact h_in_nz'.1
  · -- yCanonPerm y m i ∈ activeZLabels y m.
    rw [mem_activeZLabels] at h_in_z
    exact h_in_z.1

/-! ### Packet 7c5c-3a TARGET A: exists_relabel_eq_of_canon_eq -/

/-- **TARGET A** (active-supported group-level lemma).  For `y` with `activeSupport m`,
if `y.canon = x` and `x.canon = x`, then there exists a bijection σ on `Fin 8`
(active-preserving for `m ≤ 8`) such that `relabel σ y = x`. -/
theorem ShapeNF.exists_relabel_eq_of_canon_eq
    {m : Nat} {y x : ShapeNF} (hy : y.activeSupport m) (hm : m ≤ 8)
    (_hx : x.canon = x) (h : y.canon = x) :
    ∃ σ : ShapeLabel → ShapeLabel,
      Function.Injective σ ∧ Function.Surjective σ ∧
      (∀ i : ShapeLabel, i.val < m → (σ i).val < m) ∧
      ShapeNF.relabel σ y = x := by
  refine ⟨yCanonPerm y m, yCanonPerm_injective y m, yCanonPerm_surjective y m,
    yCanonPerm_active_preserving hy hm, ?_⟩
  rw [relabel_yCanonPerm_eq_canon hy, h]

/-! ### Helper: Nodup + subset + length-equality ⇒ Perm -/

/-- For Nodup ShapeLabel-lists `l₁ ⊆ l₂` (mem-wise) with equal lengths, `l₁ ~ l₂`. -/
theorem perm_of_nodup_subset_length_eq
    {l₁ l₂ : List ShapeLabel} (hnodup₁ : l₁.Nodup) (hnodup₂ : l₂.Nodup)
    (hsub : ∀ a ∈ l₁, a ∈ l₂) (hlen : l₁.length = l₂.length) :
    l₁.Perm l₂ := by
  rw [List.perm_iff_count]
  intro a
  rw [hnodup₁.count, hnodup₂.count]
  by_cases h1 : a ∈ l₁
  · rw [if_pos h1, if_pos (hsub a h1)]
  · rw [if_neg h1]
    by_cases h2 : a ∈ l₂
    · -- a ∉ l₁, a ∈ l₂: derive contradiction from length-equal.
      exfalso
      have hlen_le : ∀ {L M : List ShapeLabel}, L.Nodup → (∀ b ∈ L, b ∈ M) → L.length ≤ M.length := by
        intro L M hLnod hLsub
        induction L generalizing M with
        | nil => exact Nat.zero_le _
        | cons x xs ih =>
          rw [List.nodup_cons] at hLnod
          obtain ⟨hxni, hxsnodup⟩ := hLnod
          have hx_in_M : x ∈ M := hLsub x List.mem_cons_self
          have hxs_sub_M : ∀ b ∈ xs, b ∈ M := fun b hb => hLsub b (List.mem_cons_of_mem _ hb)
          have hxs_sub : ∀ b ∈ xs, b ∈ M.erase x := by
            intro b hb
            rw [List.mem_erase_of_ne]
            · exact hxs_sub_M b hb
            · intro heq; subst heq; exact hxni hb
          have hxs_len := ih hxsnodup hxs_sub
          have h_M_len : M.length = (M.erase x).length + 1 := by
            rw [List.length_erase_of_mem hx_in_M]
            have : M.length ≥ 1 := List.length_pos_of_mem hx_in_M
            omega
          rw [List.length_cons]
          omega
      have hcon_nodup : (a :: l₁).Nodup := List.nodup_cons.mpr ⟨h1, hnodup₁⟩
      have hcon_sub : ∀ b ∈ a :: l₁, b ∈ l₂ := by
        intro b hb
        rcases List.mem_cons.mp hb with heq | hin
        · subst heq; exact h2
        · exact hsub b hin
      have hcon_len := hlen_le hcon_nodup hcon_sub
      rw [List.length_cons] at hcon_len
      omega
    · rw [if_neg h2]

/-- For an active-preserving bijective σ on Fin 8 with `m ≤ 8`,
the inverse `invShapeLabel σ` is also active-preserving. -/
theorem invShapeLabel_active_preserving {σ : ShapeLabel → ShapeLabel}
    (hinj : Function.Injective σ) (_hsurj : Function.Surjective σ)
    {m : Nat} (_hm : m ≤ 8)
    (hact : ∀ i : ShapeLabel, i.val < m → (σ i).val < m) :
    ∀ i : ShapeLabel, i.val < m → (invShapeLabel σ i).val < m := by
  intro i hi
  -- (activeFin8 m).map σ is Nodup (σ injective + activeFin8 nodup), length m, ⊆ activeFin8 m.
  -- So (activeFin8 m).map σ ~ activeFin8 m by perm helper.
  -- Then i ∈ activeFin8 m gives ∃ k ∈ activeFin8 m, σ k = i.
  -- invShapeLabel σ i = k (by injectivity).  So (invShapeLabel σ i).val < m.
  have hmap_nodup : ((activeFin8 m).map σ).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp (activeFin8_nodup m)).imp ?_
    intro a b h heq
    exact h (hinj heq)
  have hmap_sub : ∀ b ∈ (activeFin8 m).map σ, b ∈ activeFin8 m := by
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨l, hl, hb_eq⟩ := hb
    rw [mem_activeFin8] at hl ⊢
    subst hb_eq
    exact hact l hl
  have hlen_eq : ((activeFin8 m).map σ).length = (activeFin8 m).length := List.length_map _
  have hperm := perm_of_nodup_subset_length_eq hmap_nodup (activeFin8_nodup m) hmap_sub hlen_eq
  have hi_active : i ∈ activeFin8 m := mem_activeFin8.mpr hi
  have hi_map : i ∈ (activeFin8 m).map σ := hperm.symm.mem_iff.mp hi_active
  rw [List.mem_map] at hi_map
  obtain ⟨k, hk_active, hk_eq⟩ := hi_map
  have hk_active_val : k.val < m := activeFin8_mem hk_active
  have hinv_eq : invShapeLabel σ i = k := by
    rw [← hk_eq]
    exact invShapeLabel_left hinj k
  rw [hinv_eq]
  exact hk_active_val

/-! ### Double-inverse of invShapeLabel for bijective σ -/

/-- `invShapeLabel (invShapeLabel σ) i = σ i` when σ is bijective. -/
theorem invShapeLabel_invShapeLabel {σ : ShapeLabel → ShapeLabel}
    (hinj : Function.Injective σ) (hsurj : Function.Surjective σ) (i : ShapeLabel) :
    invShapeLabel (invShapeLabel σ) i = σ i := by
  -- Let τ = invShapeLabel σ.  τ is bijective; σ is its inverse.
  -- invShapeLabel τ i = unique j with τ j = i.  We have τ (σ i) = i (invShapeLabel_left σ).
  -- So invShapeLabel τ (τ (σ i)) = σ i; combined with τ (σ i) = i: invShapeLabel τ i = σ i.
  have hτ_inj : Function.Injective (invShapeLabel σ) :=
    invShapeLabel_injective hinj hsurj
  have hτ_right : invShapeLabel σ (σ i) = i := invShapeLabel_left hinj i
  have := invShapeLabel_left hτ_inj (σ i)
  rw [hτ_right] at this
  exact this

/-! ### Packet 7c5c-3a TARGET B: exists_relabelled_shapeWord_eval_eq -/

/-- **TARGET B** (word-level lift).  For `sw` Active and `(eval sw).canon = x.canon`
with `x.canon = x`, there exists a bijection σ on `Fin 8` (active-preserving)
such that `mapLabel σ sw` has same length, is Active, and `eval (mapLabel σ sw) = x`. -/
theorem exists_relabelled_shapeWord_eval_eq
    {m : Nat} {sw : ShapeWord} {x : ShapeNF}
    (hactive : ShapeWord.Active m sw) (hm : m ≤ 8)
    (hcanon : (ShapeWord.eval sw).canon = x.canon)
    (hx : x.canon = x) :
    ∃ σ : ShapeLabel → ShapeLabel,
      Function.Injective σ ∧ Function.Surjective σ ∧
      (ShapeWord.mapLabel σ sw).length = sw.length ∧
      ShapeWord.Active m (ShapeWord.mapLabel σ sw) ∧
      ShapeWord.eval (ShapeWord.mapLabel σ sw) = x := by
  -- Apply A with y := ShapeWord.eval sw.
  have hy_active : (ShapeWord.eval sw).activeSupport m := ShapeWord.eval_activeSupport hactive
  have h_eval_canon : (ShapeWord.eval sw).canon = x := by rw [hcanon]; exact hx
  obtain ⟨σ_A, hσ_inj, hσ_surj, hσ_act, hσ_eq⟩ :=
    ShapeNF.exists_relabel_eq_of_canon_eq hy_active hm hx h_eval_canon
  -- σ' = invShapeLabel σ_A.
  refine ⟨invShapeLabel σ_A, ?_, ?_, ?_, ?_, ?_⟩
  · exact invShapeLabel_injective hσ_inj hσ_surj
  · exact invShapeLabel_surjective hσ_inj
  · exact ShapeWord.length_mapLabel _ _
  · exact ShapeWord.Active.mapLabel
      (invShapeLabel_active_preserving hσ_inj hσ_surj hm hσ_act) hactive
  · rw [ShapeWord.eval_mapLabel (invShapeLabel_injective hσ_inj hσ_surj)
      (invShapeLabel_surjective hσ_inj)]
    have hτ_eq : invShapeLabel (invShapeLabel σ_A) = σ_A := by
      funext i
      exact invShapeLabel_invShapeLabel hσ_inj hσ_surj i
    rw [hτ_eq]
    exact hσ_eq

/-! ## Packet 7c5c-3b: reverse direction shape → actual

The reverse of 7c5c-2: from `shapeDistLe{Inf,Mod} = true` on `shapeEndpoint{Inf,Mod}OfWord wq`,
conclude `distLe k n 1 r q`.

ITEM 1: Unpacking the boolean `shapeDistLe{Inf,Mod}` predicates as existence statements.
ITEM 2: `ShapeNF.reduceMod_relabel` — `reduceMod` commutes with `relabel`.
ITEM 3: `shapeDistLe_to_actual_distLe_inf` — INF reverse transfer.
ITEM 4: `shapeDistLe_to_actual_distLe_mod` — MOD reverse transfer.
-/

/-! ### ITEM 1: unpacking lemmas for the boolean shapeDistLe predicates -/

/-- `ShapeNF.beq x y = true → x = y`: reverse direction of `ShapeNF.beq_of_eq`. -/
theorem ShapeNF.eq_of_beq {x y : ShapeNF} (h : ShapeNF.beq x y = true) : x = y := by
  unfold ShapeNF.beq at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hac, hz⟩ := h
  rw [List.all_eq_true] at hac
  refine ShapeNF.ext ?_ ?_ ?_
  · intro i
    have hi : i ∈ List.finRange 8 := List.mem_finRange i
    have hpair := hac i hi
    rw [Bool.and_eq_true] at hpair
    exact of_decide_eq_true hpair.1
  · intro i
    have hi : i ∈ List.finRange 8 := List.mem_finRange i
    have hpair := hac i hi
    rw [Bool.and_eq_true] at hpair
    exact of_decide_eq_true hpair.2
  · exact of_decide_eq_true hz

/-- Every word `w ∈ canonicalShapeWordsUpToOfLength m r` has length exactly `r`. -/
theorem length_eq_of_mem_canonicalShapeWordsUpToOfLength (m : Nat) :
    ∀ {r : Nat} {w : ShapeWord}, w ∈ canonicalShapeWordsUpToOfLength m r → w.length = r
  | 0, w, hw => by
    show w.length = 0
    have : w ∈ ([[]] : List ShapeWord) := hw
    rw [List.mem_singleton] at this
    rw [this]; rfl
  | r + 1, w, hw => by
    show w.length = r + 1
    -- Unfold: w ∈ (canonicalShapeWordsUpToOfLength m r).flatMap …
    have hw' : w ∈ (canonicalShapeWordsUpToOfLength m r).flatMap (fun w' =>
        (canonicalLabelsUpTo m (shapeUsedCount w')).flatMap (fun i =>
          (shapeStepsAt i).map (fun s => s :: w'))) := hw
    rw [List.mem_flatMap] at hw'
    obtain ⟨w₀, hw₀_mem, hw_in⟩ := hw'
    rw [List.mem_flatMap] at hw_in
    obtain ⟨i, _hi_mem, hw_step⟩ := hw_in
    rw [List.mem_map] at hw_step
    obtain ⟨s, _hs_mem, hs_cons⟩ := hw_step
    subst hs_cons
    have ihn : w₀.length = r := length_eq_of_mem_canonicalShapeWordsUpToOfLength m hw₀_mem
    show (s :: w₀).length = r + 1
    rw [List.length_cons, ihn]

/-- Every word `w ∈ canonicalShapeWordsUpToOfLength m r` (with `m ≤ 8`) is Active under `m`. -/
theorem active_of_mem_canonicalShapeWordsUpToOfLength {m : Nat} (hm : m ≤ 8) :
    ∀ {r : Nat} {w : ShapeWord},
      w ∈ canonicalShapeWordsUpToOfLength m r → ShapeWord.Active m w
  | 0, w, hw => by
    have hw' : w ∈ ([[]] : List ShapeWord) := hw
    rw [List.mem_singleton] at hw'
    rw [hw']
    intro s hs
    exact absurd hs List.not_mem_nil
  | r + 1, w, hw => by
    have hw' : w ∈ (canonicalShapeWordsUpToOfLength m r).flatMap (fun w' =>
        (canonicalLabelsUpTo m (shapeUsedCount w')).flatMap (fun i =>
          (shapeStepsAt i).map (fun s => s :: w'))) := hw
    rw [List.mem_flatMap] at hw'
    obtain ⟨w₀, hw₀_mem, hw_in⟩ := hw'
    rw [List.mem_flatMap] at hw_in
    obtain ⟨i, hi_mem, hw_step⟩ := hw_in
    -- i ∈ canonicalLabelsUpTo m (shapeUsedCount w₀) means i.val < min(_+1, min m 8) ≤ m.
    unfold canonicalLabelsUpTo at hi_mem
    rw [List.mem_filter] at hi_mem
    have hi_lt_m : i.val < m := by
      have hdec : decide (i.val < Nat.min (shapeUsedCount w₀ + 1) (Nat.min m 8)) = true := hi_mem.2
      have h_lt_min : i.val < Nat.min (shapeUsedCount w₀ + 1) (Nat.min m 8) :=
        of_decide_eq_true hdec
      have h_lt_min_m8 : i.val < Nat.min m 8 := Nat.lt_of_lt_of_le h_lt_min (Nat.min_le_right _ _)
      have h_lt_m : i.val < m := Nat.lt_of_lt_of_le h_lt_min_m8 (Nat.min_le_left _ _)
      exact h_lt_m
    -- w = s :: w₀ where s ∈ shapeStepsAt i.
    rw [List.mem_map] at hw_step
    obtain ⟨s, hs_mem, hs_cons⟩ := hw_step
    subst hs_cons
    -- Recursion: w₀ is Active.
    have hact₀ : ShapeWord.Active m w₀ :=
      active_of_mem_canonicalShapeWordsUpToOfLength hm hw₀_mem
    -- s ∈ [Ap i, Am i, Cp i, Cm i]: s's label is i, so Active m s holds via hi_lt_m.
    have hact_s : ShapeStep.Active m s := by
      unfold shapeStepsAt at hs_mem
      rcases List.mem_cons.mp hs_mem with hh | hh
      · subst hh; exact hi_lt_m
      rcases List.mem_cons.mp hh with hh | hh
      · subst hh; exact hi_lt_m
      rcases List.mem_cons.mp hh with hh | hh
      · subst hh; exact hi_lt_m
      rw [List.mem_singleton] at hh
      subst hh; exact hi_lt_m
    intro t ht
    rcases List.mem_cons.mp ht with hh | hh
    · subst hh; exact hact_s
    · exact hact₀ t hh

/-- **Unpacking shapeDistLeInf.** `shapeDistLeInf m r x = true ↔` there exists
a Shape word `sw` of length ≤ r with `Active m sw` and `(eval sw).canon = x.canon`. -/
theorem shapeDistLeInf_true_iff_exists (m : Nat) (hm : m ≤ 8) (r : Nat) (x : ShapeNF) :
    shapeDistLeInf m r x = true ↔
      ∃ sw : ShapeWord, sw.length ≤ r ∧ ShapeWord.Active m sw
        ∧ (ShapeWord.eval sw).canon = x.canon := by
  unfold shapeDistLeInf shapeDistLeInfIn
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he_mem, he_eq⟩
    unfold shapeEndpointsUpTo at he_mem
    rw [List.mem_map] at he_mem
    obtain ⟨sw, hsw_mem, hsw_eq⟩ := he_mem
    -- sw ∈ canonicalShapeWordsUpTo m r.
    unfold canonicalShapeWordsUpTo at hsw_mem
    rw [List.mem_flatMap] at hsw_mem
    obtain ⟨r', hr'_mem, hsw_r'⟩ := hsw_mem
    rw [List.mem_range] at hr'_mem
    have hr'_le : r' ≤ r := Nat.le_of_lt_succ hr'_mem
    -- Active m sw.
    have hactive : ShapeWord.Active m sw :=
      active_of_mem_canonicalShapeWordsUpToOfLength hm hsw_r'
    -- sw.length = r' ≤ r.
    have hlen : sw.length = r' :=
      length_eq_of_mem_canonicalShapeWordsUpToOfLength m hsw_r'
    refine ⟨sw, hlen ▸ hr'_le, hactive, ?_⟩
    -- ShapeNF.beq e x.canon = true → e = x.canon.
    have he_eq' : e = x.canon := ShapeNF.eq_of_beq he_eq
    -- e = (eval sw).canon by hsw_eq.
    rw [← hsw_eq] at he_eq'
    exact he_eq'
  · rintro ⟨sw, hlen, hactive, hcanon⟩
    -- Build endpoint candidate: e := (eval sw).canon.
    -- sw is the witness; we need sw ∈ canonicalShapeWordsUpTo m r.
    -- Approach: use mapLabel rtlPerm sw ∈ canonicalShapeWordsUpToOfLength m sw.length,
    -- then ⊆ canonicalShapeWordsUpTo m r.
    -- e' := (eval (mapLabel rtlPerm sw)).canon. By eval_mapLabel_canon, e' = (eval sw).canon.
    -- Then e' = x.canon by hcanon.
    have hmem_canon_len : ShapeWord.mapLabel (rtlPerm sw) sw
        ∈ canonicalShapeWordsUpToOfLength m sw.length :=
      mapLabel_rtlPerm_mem_canonical hactive hm
    have hmem_canon_r : ShapeWord.mapLabel (rtlPerm sw) sw
        ∈ canonicalShapeWordsUpTo m r := by
      have hmem_upto_swlen : ShapeWord.mapLabel (rtlPerm sw) sw
          ∈ canonicalShapeWordsUpTo m sw.length :=
        mem_canonicalShapeWordsUpTo_of_mem_length _ _ hmem_canon_len
      exact canonicalShapeWordsUpTo_mono _ hlen hmem_upto_swlen
    have he_eq_canon : (ShapeWord.eval (ShapeWord.mapLabel (rtlPerm sw) sw)).canon
        = (ShapeWord.eval sw).canon :=
      ShapeWord.eval_mapLabel_canon (rtlPerm_injective sw) (rtlPerm_surjective sw) sw
    refine ⟨(ShapeWord.eval (ShapeWord.mapLabel (rtlPerm sw) sw)).canon, ?_, ?_⟩
    · -- ∈ shapeEndpointsUpTo m r.
      unfold shapeEndpointsUpTo
      rw [List.mem_map]
      exact ⟨_, hmem_canon_r, rfl⟩
    · -- ShapeNF.beq (...) x.canon = true.
      apply ShapeNF.beq_of_eq
      rw [he_eq_canon]
      exact hcanon

/-- **Unpacking shapeDistLeMod.** `shapeDistLeMod m n r x = true ↔` there exists
a Shape word `sw` of length ≤ r with `Active m sw` and
`((eval sw).reduceMod n).canon = (x.reduceMod n).canon`. -/
theorem shapeDistLeMod_true_iff_exists (m : Nat) (hm : m ≤ 8) (n r : Nat) (x : ShapeNF) :
    shapeDistLeMod m n r x = true ↔
      ∃ sw : ShapeWord, sw.length ≤ r ∧ ShapeWord.Active m sw
        ∧ ((ShapeWord.eval sw).reduceMod n).canon = (x.reduceMod n).canon := by
  unfold shapeDistLeMod shapeDistLeModIn
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he_mem, he_eq⟩
    unfold shapeEndpointsUpToMod at he_mem
    rw [List.mem_map] at he_mem
    obtain ⟨y, hy_mem, hy_eq⟩ := he_mem
    -- y = (eval sw).canon for sw ∈ canonicalShapeWordsUpTo m r.
    unfold shapeEndpointsUpTo at hy_mem
    rw [List.mem_map] at hy_mem
    obtain ⟨sw, hsw_mem, hsw_eq⟩ := hy_mem
    unfold canonicalShapeWordsUpTo at hsw_mem
    rw [List.mem_flatMap] at hsw_mem
    obtain ⟨r', hr'_mem, hsw_r'⟩ := hsw_mem
    rw [List.mem_range] at hr'_mem
    have hr'_le : r' ≤ r := Nat.le_of_lt_succ hr'_mem
    have hactive : ShapeWord.Active m sw :=
      active_of_mem_canonicalShapeWordsUpToOfLength hm hsw_r'
    have hlen : sw.length = r' :=
      length_eq_of_mem_canonicalShapeWordsUpToOfLength m hsw_r'
    refine ⟨sw, hlen ▸ hr'_le, hactive, ?_⟩
    -- ShapeNF.beq e (x.reduceMod n).canon = true → e = (x.reduceMod n).canon.
    have he_eq' : e = (x.reduceMod n).canon := ShapeNF.eq_of_beq he_eq
    -- e = (((eval sw).canon).reduceMod n).canon = ((eval sw).reduceMod n).canon
    --   by hy_eq : (y.reduceMod n).canon = e with y = (eval sw).canon.
    rw [← hy_eq, ← hsw_eq] at he_eq'
    -- he_eq' : (((eval sw).canon).reduceMod n).canon = (x.reduceMod n).canon
    -- Use canon_reduceMod_canon.
    rw [canon_reduceMod_canon] at he_eq'
    exact he_eq'
  · rintro ⟨sw, hlen, hactive, hcanon⟩
    -- Build endpoint candidate: e := ((eval (mapLabel rtlPerm sw)).reduceMod n).canon.
    have hmem_canon_len : ShapeWord.mapLabel (rtlPerm sw) sw
        ∈ canonicalShapeWordsUpToOfLength m sw.length :=
      mapLabel_rtlPerm_mem_canonical hactive hm
    have hmem_canon_r : ShapeWord.mapLabel (rtlPerm sw) sw
        ∈ canonicalShapeWordsUpTo m r := by
      have hmem_upto_swlen : ShapeWord.mapLabel (rtlPerm sw) sw
          ∈ canonicalShapeWordsUpTo m sw.length :=
        mem_canonicalShapeWordsUpTo_of_mem_length _ _ hmem_canon_len
      exact canonicalShapeWordsUpTo_mono _ hlen hmem_upto_swlen
    have he_eq_canon : ((ShapeWord.eval (ShapeWord.mapLabel (rtlPerm sw) sw)).reduceMod n).canon
        = ((ShapeWord.eval sw).reduceMod n).canon :=
      ShapeWord.eval_mapLabel_reduceMod_canon
        (rtlPerm_injective sw) (rtlPerm_surjective sw) n sw
    refine ⟨((((ShapeWord.eval (ShapeWord.mapLabel (rtlPerm sw) sw))).canon).reduceMod n).canon,
      ?_, ?_⟩
    · -- ∈ shapeEndpointsUpToMod m n r = (shapeEndpointsUpTo m r).map (.reduceMod n |>.canon).
      unfold shapeEndpointsUpToMod
      rw [List.mem_map]
      refine ⟨(ShapeWord.eval (ShapeWord.mapLabel (rtlPerm sw) sw)).canon, ?_, rfl⟩
      unfold shapeEndpointsUpTo
      rw [List.mem_map]
      exact ⟨_, hmem_canon_r, rfl⟩
    · apply ShapeNF.beq_of_eq
      rw [canon_reduceMod_canon, he_eq_canon]
      exact hcanon

/-! ### ITEM 2: `reduceMod` commutes with `relabel` -/

/-- `reduceMod n` commutes with `relabel` (for σ bijective on `Fin 8`).  The `a`/`c`
components are pointwise, hence relabel and reduceMod commute structurally; the
`z` component involves a sum over labels which is permutation-invariant. -/
theorem ShapeNF.reduceMod_relabel (n : Nat) {σ : ShapeLabel → ShapeLabel}
    (hinj : Function.Injective σ) (hsurj : Function.Surjective σ) (x : ShapeNF) :
    (ShapeNF.relabel σ x).reduceMod n = ShapeNF.relabel σ (x.reduceMod n) := by
  apply ShapeNF.ext
  · intro l; rfl
  · intro l; rfl
  · -- The z components agree by permutation invariance of the carry sums.
    show Int.emod (x.z
          + (List.finRange 8).foldr
              (fun i acc => Int.ediv (x.a (σ i)) n + acc) 0
          - (List.finRange 8).foldr
              (fun i acc => Int.ediv (x.c (σ i)) n + acc) 0) n
        = Int.emod (x.z
          + (List.finRange 8).foldr
              (fun i acc => Int.ediv (x.a i) n + acc) 0
          - (List.finRange 8).foldr
              (fun i acc => Int.ediv (x.c i) n + acc) 0) n
    have hperm : ((List.finRange 8).map σ).Perm (List.finRange 8) :=
      finRange_map_perm_of_injSurj σ hinj hsurj
    have ha_eq : (List.finRange 8).foldr
          (fun i acc => Int.ediv (x.a (σ i)) n + acc) 0
        = (List.finRange 8).foldr
          (fun i acc => Int.ediv (x.a i) n + acc) 0 := by
      have hmap_eq : (List.finRange 8).map
            (fun i => Int.ediv (x.a (σ i)) n)
          = ((List.finRange 8).map σ).map
            (fun l => Int.ediv (x.a l) n) := by
        rw [List.map_map]; rfl
      have hperm_int : ((List.finRange 8).map
            (fun i => Int.ediv (x.a (σ i)) n)).Perm
          ((List.finRange 8).map (fun l => Int.ediv (x.a l) n)) := by
        rw [hmap_eq]
        exact hperm.map _
      have hL : ((List.finRange 8).map
            (fun i => Int.ediv (x.a (σ i)) n)).foldr (· + ·) 0
          = ((List.finRange 8).map
            (fun l => Int.ediv (x.a l) n)).foldr (· + ·) 0 :=
        perm_foldr_add _ _ hperm_int
      have hLrw : ((List.finRange 8).map
            (fun i => Int.ediv (x.a (σ i)) n)).foldr (· + ·) 0
          = (List.finRange 8).foldr
            (fun i acc => Int.ediv (x.a (σ i)) n + acc) 0 := by
        induction (List.finRange 8) with
        | nil => rfl
        | cons h t ih =>
          show Int.ediv (x.a (σ h)) n + (t.map _).foldr _ 0
              = Int.ediv (x.a (σ h)) n
                + t.foldr (fun i acc => Int.ediv (x.a (σ i)) n + acc) 0
          rw [ih]
      have hRrw : ((List.finRange 8).map
            (fun l => Int.ediv (x.a l) n)).foldr (· + ·) 0
          = (List.finRange 8).foldr
            (fun i acc => Int.ediv (x.a i) n + acc) 0 := by
        induction (List.finRange 8) with
        | nil => rfl
        | cons h t ih =>
          show Int.ediv (x.a h) n + (t.map _).foldr _ 0
              = Int.ediv (x.a h) n
                + t.foldr (fun i acc => Int.ediv (x.a i) n + acc) 0
          rw [ih]
      rw [← hLrw, ← hRrw]; exact hL
    have hc_eq : (List.finRange 8).foldr
          (fun i acc => Int.ediv (x.c (σ i)) n + acc) 0
        = (List.finRange 8).foldr
          (fun i acc => Int.ediv (x.c i) n + acc) 0 := by
      have hmap_eq : (List.finRange 8).map
            (fun i => Int.ediv (x.c (σ i)) n)
          = ((List.finRange 8).map σ).map
            (fun l => Int.ediv (x.c l) n) := by
        rw [List.map_map]; rfl
      have hperm_int : ((List.finRange 8).map
            (fun i => Int.ediv (x.c (σ i)) n)).Perm
          ((List.finRange 8).map (fun l => Int.ediv (x.c l) n)) := by
        rw [hmap_eq]
        exact hperm.map _
      have hL : ((List.finRange 8).map
            (fun i => Int.ediv (x.c (σ i)) n)).foldr (· + ·) 0
          = ((List.finRange 8).map
            (fun l => Int.ediv (x.c l) n)).foldr (· + ·) 0 :=
        perm_foldr_add _ _ hperm_int
      have hLrw : ((List.finRange 8).map
            (fun i => Int.ediv (x.c (σ i)) n)).foldr (· + ·) 0
          = (List.finRange 8).foldr
            (fun i acc => Int.ediv (x.c (σ i)) n + acc) 0 := by
        induction (List.finRange 8) with
        | nil => rfl
        | cons h t ih =>
          show Int.ediv (x.c (σ h)) n + (t.map _).foldr _ 0
              = Int.ediv (x.c (σ h)) n
                + t.foldr (fun i acc => Int.ediv (x.c (σ i)) n + acc) 0
          rw [ih]
      have hRrw : ((List.finRange 8).map
            (fun l => Int.ediv (x.c l) n)).foldr (· + ·) 0
          = (List.finRange 8).foldr
            (fun i acc => Int.ediv (x.c i) n + acc) 0 := by
        induction (List.finRange 8) with
        | nil => rfl
        | cons h t ih =>
          show Int.ediv (x.c h) n + (t.map _).foldr _ 0
              = Int.ediv (x.c h) n
                + t.foldr (fun i acc => Int.ediv (x.c i) n + acc) 0
          rw [ih]
      rw [← hLrw, ← hRrw]; exact hL
    rw [ha_eq, hc_eq]

/-! ### Composition lemma for `relabel` -/

/-- `relabel σ ∘ relabel τ = relabel (τ ∘ σ)`. -/
theorem ShapeNF.relabel_relabel (σ τ : ShapeLabel → ShapeLabel) (x : ShapeNF) :
    ShapeNF.relabel σ (ShapeNF.relabel τ x) = ShapeNF.relabel (fun l => τ (σ l)) x := by
  apply ShapeNF.ext
  · intro l; rfl
  · intro l; rfl
  · rfl

/-- Inverse for bijective σ: `relabel (invShapeLabel σ) ∘ relabel σ = id`. -/
theorem ShapeNF.relabel_invShapeLabel_relabel {σ : ShapeLabel → ShapeLabel}
    (_hinj : Function.Injective σ) (hsurj : Function.Surjective σ) (x : ShapeNF) :
    ShapeNF.relabel (invShapeLabel σ) (ShapeNF.relabel σ x) = x := by
  rw [ShapeNF.relabel_relabel]
  -- Goal: relabel (fun l => σ (invShapeLabel σ l)) x = x.
  -- σ (invShapeLabel σ l) = l by invShapeLabel_right.
  have h : (fun l : ShapeLabel => σ (invShapeLabel σ l)) = id := by
    funext l
    exact invShapeLabel_right hsurj l
  rw [h]
  apply ShapeNF.ext
  · intro l; rfl
  · intro l; rfl
  · rfl

/-! ### Helper: composition of active-preserving bijections -/

/-- Composition of two active-preserving permutations is active-preserving. -/
theorem comp_active_preserving {σ τ : ShapeLabel → ShapeLabel}
    {m : Nat} (hσ : ∀ i : ShapeLabel, i.val < m → (σ i).val < m)
    (hτ : ∀ i : ShapeLabel, i.val < m → (τ i).val < m) :
    ∀ i : ShapeLabel, i.val < m → (σ (τ i)).val < m := by
  intro i hi
  exact hσ (τ i) (hτ i hi)

/-! ### ITEM 3: shape distLe → actual distLe (INF variant) -/

/-- **REVERSE INF transfer.** From `shapeDistLeInf = true` on the inf shape endpoint
of `wq`, conclude `distLe k n 1 r q` for `q = evalWord k n wq`. -/
theorem shapeDistLe_to_actual_distLe_inf
    {k n : Nat} [NeZero k] [NeZero n]
    {wq : Word k} {r : Nat} {q : X k n}
    (hr  : r ≤ 8) (hwq : wq.length ≤ 8) (hq : q = evalWord k n wq)
    (h   : shapeDistLeInf (activeRank k) r (shapeEndpointInfOfWord wq) = true) :
    distLe k n 1 r q := by
  -- a) Unpack the shape predicate via ITEM 1.
  have hak_le_8 : activeRank k ≤ 8 := Nat.min_le_right _ _
  obtain ⟨sw, hsw_len, hsw_active, hsw_canon⟩ :=
    (shapeDistLeInf_true_iff_exists (activeRank k) hak_le_8 r
      (shapeEndpointInfOfWord wq)).mp h
  -- Get the encoding data for wq.
  obtain ⟨sw_wq, data_wq, hcount_wq, henc_wq, hlen_wq, hactive_wq, hinterpWord_wq, hinterpNF_wq⟩ :=
    encodeWord_eval_correspondence wq hwq
  let env_wq : ShapeEnv k (activeRank k) := data_wq.toShapeEnv hcount_wq
  -- (eval sw).canon = (eval sw_wq).canon: use hsw_canon and rewrite shapeEndpointInfOfWord wq.
  rw [shapeEndpointInfOfWord_eq henc_wq] at hsw_canon
  -- Now hsw_canon : (eval sw).canon = ((eval sw_wq).canon).canon = (eval sw_wq).canon.
  rw [ShapeNF.canon_canon] at hsw_canon
  -- b) Apply A (exists_relabel_eq_of_canon_eq) twice.
  -- (i) y := eval sw, x := (eval sw_wq).canon → σ₁ with relabel σ₁ (eval sw) = (eval sw_wq).canon.
  have hy_active_sw : (ShapeWord.eval sw).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hsw_active
  have hx_canon : ((ShapeWord.eval sw_wq).canon).canon = (ShapeWord.eval sw_wq).canon :=
    ShapeNF.canon_canon _
  have hy_canon_sw : (ShapeWord.eval sw).canon = (ShapeWord.eval sw_wq).canon := hsw_canon
  obtain ⟨σ₁, hσ₁_inj, hσ₁_surj, hσ₁_act, hσ₁_eq⟩ :=
    ShapeNF.exists_relabel_eq_of_canon_eq hy_active_sw hak_le_8 hx_canon hy_canon_sw
  -- (ii) y := eval sw_wq, x := (eval sw_wq).canon → σ₂ with relabel σ₂ (eval sw_wq) = (eval sw_wq).canon.
  have hy_active_swwq : (ShapeWord.eval sw_wq).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive_wq
  have hy_canon_swwq : (ShapeWord.eval sw_wq).canon = (ShapeWord.eval sw_wq).canon := rfl
  obtain ⟨σ₂, hσ₂_inj, hσ₂_surj, hσ₂_act, hσ₂_eq⟩ :=
    ShapeNF.exists_relabel_eq_of_canon_eq hy_active_swwq hak_le_8 hx_canon hy_canon_swwq
  -- Combine: relabel σ₁ (eval sw) = relabel σ₂ (eval sw_wq).
  have hcombine : ShapeNF.relabel σ₁ (ShapeWord.eval sw)
      = ShapeNF.relabel σ₂ (ShapeWord.eval sw_wq) := by
    rw [hσ₁_eq, hσ₂_eq]
  -- Apply relabel (invShapeLabel σ₂) to both sides: simplifies RHS to eval sw_wq.
  have hcombine2 : ShapeNF.relabel (invShapeLabel σ₂) (ShapeNF.relabel σ₁ (ShapeWord.eval sw))
      = ShapeWord.eval sw_wq := by
    rw [hcombine]
    exact ShapeNF.relabel_invShapeLabel_relabel hσ₂_inj hσ₂_surj _
  -- Pack the composed relabel: σ := σ₁ ∘ invShapeLabel σ₂, then relabel σ (eval sw) = eval sw_wq.
  have hcombine3 : ShapeNF.relabel (fun l => σ₁ (invShapeLabel σ₂ l)) (ShapeWord.eval sw)
      = ShapeWord.eval sw_wq := by
    rw [← ShapeNF.relabel_relabel]
    exact hcombine2
  -- σ := σ₁ ∘ invShapeLabel σ₂; this is active-preserving (σ₁ and invShapeLabel σ₂ are).
  have hσ₂_inv_act : ∀ i : ShapeLabel, i.val < activeRank k → (invShapeLabel σ₂ i).val < activeRank k :=
    invShapeLabel_active_preserving hσ₂_inj hσ₂_surj hak_le_8 hσ₂_act
  have hσ_act : ∀ i : ShapeLabel, i.val < activeRank k → (σ₁ (invShapeLabel σ₂ i)).val < activeRank k :=
    comp_active_preserving hσ₁_act hσ₂_inv_act
  -- σ is bijective.
  have hσ_inj : Function.Injective (fun l : ShapeLabel => σ₁ (invShapeLabel σ₂ l)) := by
    intro a b hab
    have h_eq : invShapeLabel σ₂ a = invShapeLabel σ₂ b := hσ₁_inj hab
    exact (invShapeLabel_injective hσ₂_inj hσ₂_surj) h_eq
  have hσ_surj : Function.Surjective (fun l : ShapeLabel => σ₁ (invShapeLabel σ₂ l)) := by
    intro y
    -- Find b with σ₁ b = y (σ₁ surj). Find a with invShapeLabel σ₂ a = b. invShapeLabel σ₂ is surj.
    obtain ⟨b, hb⟩ := hσ₁_surj y
    obtain ⟨a, ha⟩ := invShapeLabel_surjective hσ₂_inj b
    refine ⟨a, ?_⟩
    show σ₁ (invShapeLabel σ₂ a) = y
    rw [ha, hb]
  -- τ := invShapeLabel σ; eval (mapLabel τ sw) = relabel (invShapeLabel τ) (eval sw) = relabel σ (eval sw).
  let σ : ShapeLabel → ShapeLabel := fun l => σ₁ (invShapeLabel σ₂ l)
  let τ : ShapeLabel → ShapeLabel := invShapeLabel σ
  have hτ_inj : Function.Injective τ := invShapeLabel_injective hσ_inj hσ_surj
  have hτ_surj : Function.Surjective τ := invShapeLabel_surjective hσ_inj
  have hτ_act : ∀ i : ShapeLabel, i.val < activeRank k → (τ i).val < activeRank k :=
    invShapeLabel_active_preserving hσ_inj hσ_surj hak_le_8 hσ_act
  have heval_mapLabel : ShapeWord.eval (ShapeWord.mapLabel τ sw) = ShapeWord.eval sw_wq := by
    rw [ShapeWord.eval_mapLabel hτ_inj hτ_surj]
    -- Goal: relabel (invShapeLabel τ) (eval sw) = eval sw_wq.
    -- invShapeLabel τ = invShapeLabel (invShapeLabel σ) = σ by invShapeLabel_invShapeLabel.
    have hinv_inv : invShapeLabel τ = σ := by
      funext l
      exact invShapeLabel_invShapeLabel hσ_inj hσ_surj l
    rw [hinv_inv]
    exact hcombine3
  -- mapLabel τ sw is Active under activeRank k.
  have hmap_active : ShapeWord.Active (activeRank k) (ShapeWord.mapLabel τ sw) :=
    ShapeWord.Active.mapLabel hτ_act hsw_active
  -- Length: (mapLabel τ sw).length = sw.length ≤ r.
  have hmap_len : (ShapeWord.mapLabel τ sw).length = sw.length :=
    ShapeWord.length_mapLabel τ sw
  -- c) Interpret mapLabel τ sw through env_wq to get wsw'.
  obtain ⟨wsw', hwsw'_eq, hwsw'_len⟩ :=
    env_wq.interpWord_some_of_active hmap_active
  -- length wsw' = (mapLabel τ sw).length = sw.length ≤ r.
  have hwsw'_le_r : wsw'.length ≤ r := by
    rw [hwsw'_len, hmap_len]; exact hsw_len
  -- d) Correspondence: env_wq.interpNF (eval (mapLabel τ sw)) = H.evalWord wsw'.
  have hcorr : env_wq.interpNF (ShapeWord.eval (ShapeWord.mapLabel τ sw)) = H.evalWord wsw' :=
    env_wq.interpWord_evalCorrespondence hmap_active hwsw'_eq
  -- LHS rewrites to env_wq.interpNF (eval sw_wq) = H.evalWord wq.
  rw [heval_mapLabel] at hcorr
  -- hcorr : env_wq.interpNF (eval sw_wq) = H.evalWord wsw'.
  -- hinterpNF_wq : env_wq.interpNF (eval sw_wq) = H.evalWord wq.
  have hHwq : H.evalWord wq = H.evalWord wsw' := by
    rw [← hinterpNF_wq]; exact hcorr
  -- Reduce to X k n: evalWord k n wsw' = evalWord k n wq = q.
  have hreduce : evalWord k n wsw' = evalWord k n wq := by
    rw [← reduce_evalWord, ← reduce_evalWord, ← hHwq]
  -- e) Package as distLe k n 1 r q.
  refine ⟨wsw', hwsw'_le_r, ?_⟩
  rw [one_mul_X]
  rw [hq]
  exact hreduce.symm

/-! ### ITEM 4: shape distLe → actual distLe (MOD variant) -/

/-- **REVERSE MOD transfer.** From `shapeDistLeMod = true` on the mod shape endpoint
of `wq`, conclude `distLe k n 1 r q` for `q = evalWord k n wq`. -/
theorem shapeDistLe_to_actual_distLe_mod
    {k n : Nat} [NeZero k] [NeZero n]
    {wq : Word k} {r : Nat} {q : X k n}
    (hr  : r ≤ 8) (hwq : wq.length ≤ 8) (hq : q = evalWord k n wq)
    (h   : shapeDistLeMod (activeRank k) n r (shapeEndpointModOfWord n wq) = true) :
    distLe k n 1 r q := by
  -- a) Unpack via ITEM 1.
  have hak_le_8 : activeRank k ≤ 8 := Nat.min_le_right _ _
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨sw, hsw_len, hsw_active, hsw_canon⟩ :=
    (shapeDistLeMod_true_iff_exists (activeRank k) hak_le_8 n r
      (shapeEndpointModOfWord n wq)).mp h
  -- Get the encoding data for wq.
  obtain ⟨sw_wq, data_wq, hcount_wq, henc_wq, hlen_wq, hactive_wq, hinterpWord_wq, hinterpNF_wq⟩ :=
    encodeWord_eval_correspondence wq hwq
  let env_wq : ShapeEnv k (activeRank k) := data_wq.toShapeEnv hcount_wq
  -- Rewrite shapeEndpointModOfWord wq in hsw_canon.
  rw [shapeEndpointModOfWord_eq henc_wq] at hsw_canon
  -- hsw_canon : ((eval sw).reduceMod n).canon
  --           = ((((eval sw_wq).reduceMod n).canon).reduceMod n).canon.
  -- Simplify RHS: canon_reduceMod_canon + reduceMod_idempotent.
  rw [canon_reduceMod_canon] at hsw_canon
  -- Now hsw_canon : ((eval sw).reduceMod n).canon
  --             = (((eval sw_wq).reduceMod n).reduceMod n).canon.
  rw [ShapeNF.reduceMod_idempotent hn_pos] at hsw_canon
  -- Now hsw_canon : ((eval sw).reduceMod n).canon = ((eval sw_wq).reduceMod n).canon.
  -- b) Apply A twice with y₁ = (eval sw).reduceMod n, y₂ = (eval sw_wq).reduceMod n.
  -- activeSupport carries through reduceMod.
  have hy_active_sw_rmod : ((ShapeWord.eval sw).reduceMod n).activeSupport (activeRank k) :=
    ShapeNF.activeSupport_reduceMod (ShapeWord.eval_activeSupport hsw_active)
  have hy_active_swwq_rmod : ((ShapeWord.eval sw_wq).reduceMod n).activeSupport (activeRank k) :=
    ShapeNF.activeSupport_reduceMod (ShapeWord.eval_activeSupport hactive_wq)
  have hx_canon : (((ShapeWord.eval sw_wq).reduceMod n).canon).canon
      = ((ShapeWord.eval sw_wq).reduceMod n).canon :=
    ShapeNF.canon_canon _
  -- σ₁ with relabel σ₁ ((eval sw).reduceMod n) = ((eval sw_wq).reduceMod n).canon.
  obtain ⟨σ₁, hσ₁_inj, hσ₁_surj, hσ₁_act, hσ₁_eq⟩ :=
    ShapeNF.exists_relabel_eq_of_canon_eq hy_active_sw_rmod hak_le_8 hx_canon hsw_canon
  -- σ₂ with relabel σ₂ ((eval sw_wq).reduceMod n) = ((eval sw_wq).reduceMod n).canon.
  have hy_canon_swwq : (((ShapeWord.eval sw_wq).reduceMod n)).canon
      = ((ShapeWord.eval sw_wq).reduceMod n).canon := rfl
  obtain ⟨σ₂, hσ₂_inj, hσ₂_surj, hσ₂_act, hσ₂_eq⟩ :=
    ShapeNF.exists_relabel_eq_of_canon_eq hy_active_swwq_rmod hak_le_8 hx_canon hy_canon_swwq
  -- Combine: relabel σ₁ y₁ = relabel σ₂ y₂.
  have hcombine : ShapeNF.relabel σ₁ ((ShapeWord.eval sw).reduceMod n)
      = ShapeNF.relabel σ₂ ((ShapeWord.eval sw_wq).reduceMod n) := by
    rw [hσ₁_eq, hσ₂_eq]
  -- Apply relabel (invShapeLabel σ₂): RHS → (eval sw_wq).reduceMod n.
  have hcombine2 : ShapeNF.relabel (invShapeLabel σ₂) (ShapeNF.relabel σ₁ ((ShapeWord.eval sw).reduceMod n))
      = ((ShapeWord.eval sw_wq).reduceMod n) := by
    rw [hcombine]
    exact ShapeNF.relabel_invShapeLabel_relabel hσ₂_inj hσ₂_surj _
  -- Pack composed relabel.
  have hcombine3 : ShapeNF.relabel (fun l => σ₁ (invShapeLabel σ₂ l)) ((ShapeWord.eval sw).reduceMod n)
      = ((ShapeWord.eval sw_wq).reduceMod n) := by
    rw [← ShapeNF.relabel_relabel]
    exact hcombine2
  -- σ := σ₁ ∘ invShapeLabel σ₂; active-preserving and bijective.
  have hσ₂_inv_act : ∀ i : ShapeLabel, i.val < activeRank k → (invShapeLabel σ₂ i).val < activeRank k :=
    invShapeLabel_active_preserving hσ₂_inj hσ₂_surj hak_le_8 hσ₂_act
  have hσ_act : ∀ i : ShapeLabel, i.val < activeRank k → (σ₁ (invShapeLabel σ₂ i)).val < activeRank k :=
    comp_active_preserving hσ₁_act hσ₂_inv_act
  have hσ_inj : Function.Injective (fun l : ShapeLabel => σ₁ (invShapeLabel σ₂ l)) := by
    intro a b hab
    have h_eq : invShapeLabel σ₂ a = invShapeLabel σ₂ b := hσ₁_inj hab
    exact (invShapeLabel_injective hσ₂_inj hσ₂_surj) h_eq
  have hσ_surj : Function.Surjective (fun l : ShapeLabel => σ₁ (invShapeLabel σ₂ l)) := by
    intro y
    obtain ⟨b, hb⟩ := hσ₁_surj y
    obtain ⟨a, ha⟩ := invShapeLabel_surjective hσ₂_inj b
    refine ⟨a, ?_⟩
    show σ₁ (invShapeLabel σ₂ a) = y
    rw [ha, hb]
  -- d) Use reduceMod_relabel (ITEM 2) to move reduceMod outside the relabel.
  -- hcombine3 says relabel σ ((eval sw).reduceMod n) = (eval sw_wq).reduceMod n.
  -- By reduceMod_relabel: relabel σ ((eval sw).reduceMod n) = (relabel σ (eval sw)).reduceMod n.
  have hreduceMod_rel : (ShapeNF.relabel (fun l => σ₁ (invShapeLabel σ₂ l)) (ShapeWord.eval sw)).reduceMod n
      = ((ShapeWord.eval sw_wq).reduceMod n) := by
    rw [ShapeNF.reduceMod_relabel n hσ_inj hσ_surj]
    exact hcombine3
  -- τ := invShapeLabel σ; eval (mapLabel τ sw) = relabel σ (eval sw).
  let σ : ShapeLabel → ShapeLabel := fun l => σ₁ (invShapeLabel σ₂ l)
  let τ : ShapeLabel → ShapeLabel := invShapeLabel σ
  have hτ_inj : Function.Injective τ := invShapeLabel_injective hσ_inj hσ_surj
  have hτ_surj : Function.Surjective τ := invShapeLabel_surjective hσ_inj
  have hτ_act : ∀ i : ShapeLabel, i.val < activeRank k → (τ i).val < activeRank k :=
    invShapeLabel_active_preserving hσ_inj hσ_surj hak_le_8 hσ_act
  have heval_mapLabel : ShapeWord.eval (ShapeWord.mapLabel τ sw)
      = ShapeNF.relabel σ (ShapeWord.eval sw) := by
    rw [ShapeWord.eval_mapLabel hτ_inj hτ_surj]
    -- invShapeLabel τ = σ.
    have hinv_inv : invShapeLabel τ = σ := by
      funext l
      exact invShapeLabel_invShapeLabel hσ_inj hσ_surj l
    rw [hinv_inv]
  -- So (eval (mapLabel τ sw)).reduceMod n = (eval sw_wq).reduceMod n.
  have heval_reduceMod : (ShapeWord.eval (ShapeWord.mapLabel τ sw)).reduceMod n
      = (ShapeWord.eval sw_wq).reduceMod n := by
    rw [heval_mapLabel]
    exact hreduceMod_rel
  -- mapLabel τ sw is Active and same length.
  have hmap_active : ShapeWord.Active (activeRank k) (ShapeWord.mapLabel τ sw) :=
    ShapeWord.Active.mapLabel hτ_act hsw_active
  have hmap_len : (ShapeWord.mapLabel τ sw).length = sw.length :=
    ShapeWord.length_mapLabel τ sw
  -- e) Interpret mapLabel τ sw through env_wq to get wsw'.
  obtain ⟨wsw', hwsw'_eq, hwsw'_len⟩ :=
    env_wq.interpWord_some_of_active hmap_active
  have hwsw'_le_r : wsw'.length ≤ r := by
    rw [hwsw'_len, hmap_len]; exact hsw_len
  -- Correspondence: env_wq.interpNF (eval (mapLabel τ sw)) = H.evalWord wsw'.
  have hcorr : env_wq.interpNF (ShapeWord.eval (ShapeWord.mapLabel τ sw)) = H.evalWord wsw' :=
    env_wq.interpWord_evalCorrespondence hmap_active hwsw'_eq
  -- Need (lift ∘ reduce) trick: lift_reduce_interpNF_eq_interpNF_reduceMod.
  -- Apply lift_reduce to env_wq.interpNF (eval mapLabel τ sw) and env_wq.interpNF (eval sw_wq).
  have hmap_eval_active : (ShapeWord.eval (ShapeWord.mapLabel τ sw)).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hmap_active
  have hwq_eval_active : (ShapeWord.eval sw_wq).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive_wq
  -- lift (reduce (env_wq.interpNF (eval mapLabel τ sw))) = env_wq.interpNF ((eval mapLabel τ sw).reduceMod n).
  have hlift_map : lift (reduce k n (env_wq.interpNF (ShapeWord.eval (ShapeWord.mapLabel τ sw))))
      = env_wq.interpNF ((ShapeWord.eval (ShapeWord.mapLabel τ sw)).reduceMod n) :=
    lift_reduce_interpNF_eq_interpNF_reduceMod env_wq hmap_eval_active
  have hlift_wq : lift (reduce k n (env_wq.interpNF (ShapeWord.eval sw_wq)))
      = env_wq.interpNF ((ShapeWord.eval sw_wq).reduceMod n) :=
    lift_reduce_interpNF_eq_interpNF_reduceMod env_wq hwq_eval_active
  -- Since the two reduceMod NFs agree, the lifts agree.
  have hlift_eq : lift (reduce k n (env_wq.interpNF (ShapeWord.eval (ShapeWord.mapLabel τ sw))))
      = lift (reduce k n (env_wq.interpNF (ShapeWord.eval sw_wq))) := by
    rw [hlift_map, hlift_wq, heval_reduceMod]
  -- Apply reduce ∘ lift = id (reduce_lift).
  have hred_eq : reduce k n (env_wq.interpNF (ShapeWord.eval (ShapeWord.mapLabel τ sw)))
      = reduce k n (env_wq.interpNF (ShapeWord.eval sw_wq)) := by
    have h1 := congrArg (reduce k n) hlift_eq
    rw [reduce_lift, reduce_lift] at h1
    exact h1
  -- Now use hcorr and hinterpNF_wq to rewrite.
  rw [hcorr, hinterpNF_wq] at hred_eq
  -- hred_eq : reduce k n (H.evalWord wsw') = reduce k n (H.evalWord wq).
  rw [reduce_evalWord, reduce_evalWord] at hred_eq
  -- hred_eq : evalWord k n wsw' = evalWord k n wq.
  -- f) Package as distLe.
  refine ⟨wsw', hwsw'_le_r, ?_⟩
  rw [one_mul_X]
  rw [hq]
  exact hred_eq.symm

/-! ### Packet 7c5d-1: distEq transfer (both directions) and append-step endpoint

GROUP A: distEq transfer between actual and shape, in both directions, in both
the mod and inf variants.  GROUP B: how shape endpoints behave under appending a
single (encoded) shape step to the candidate word.

The distEq pieces combine the two `distLe` transfers (forward and reverse) that
landed in 7c5c-2 / 7c5c-3.  `distEq r ≡ distLe r ∧ ¬ distLe (r-1)`, so
"forward distEq" needs forward distLe plus reverse distLe (the latter to
contradict the shape `¬distLe(r-1)`), and "reverse distEq" needs reverse distLe
plus forward distLe.  The inf variants carry the same `n ≥ 17` / budget
hypotheses as the underlying forward inf distLe transfer.

The append-step endpoint identity (`shape{Inf,Mod}_append_active_step`) reflects
how `encodeWord` factors over `wq ++ [s]`: encoding the head `wq` yields data
`d`, then encoding `s` against `d` yields a fresh shape step `t`, so the encoded
word is `sw_wq ++ [t]`.  Combined with the `ShapeWord.eval` cons-rule, the
endpoint of `wq ++ [s]` is canonically the product of `ShapeWord.eval sw_wq`
and `ShapeStep.eval t`.  This is the structural bridge for the neighbour step
in the red soundness chain.
-/

/-! ### GROUP A: distEq transfer

The mod variants are unconditional (only `r ≤ 8`, `wq.length ≤ 8`); the inf
variants carry the same `17 ≤ n` and `r + wq.length ≤ 8` budget as the forward
inf distLe transfer they invoke. -/

/-- **Reverse MOD distEq transfer.** From `shapeDistEqMod = true` on the
mod shape endpoint of `wq`, conclude `distEq k n 1 r q` for
`q = evalWord k n wq`. -/
theorem shapeDistEq_to_actual_distEq_mod
    {k n : Nat} [NeZero k] [NeZero n]
    {wq : Word k} {r : Nat} {q : X k n}
    (hr : r ≤ 8) (hwq : wq.length ≤ 8) (hq : q = evalWord k n wq)
    (h : shapeDistEqMod (activeRank k) n r (shapeEndpointModOfWord n wq) = true) :
    distEq k n 1 r q := by
  -- Unpack the boolean conjunction.
  unfold shapeDistEqMod at h
  -- h : shapeDistLeMod ... r ... && ! shapeDistLeMod ... (r-1) ... = true.
  -- Case-split on the two factors.
  have hLe : shapeDistLeMod (activeRank k) n r (shapeEndpointModOfWord n wq) = true := by
    cases hLe_b : shapeDistLeMod (activeRank k) n r (shapeEndpointModOfWord n wq)
    · rw [hLe_b] at h; simp at h
    · rfl
  have hNotLt : shapeDistLeMod (activeRank k) n (r - 1) (shapeEndpointModOfWord n wq) = false := by
    cases hNotLt_b : shapeDistLeMod (activeRank k) n (r - 1) (shapeEndpointModOfWord n wq)
    · rfl
    · rw [hNotLt_b] at h; rw [hLe] at h; simp at h
  refine ⟨?_, ?_⟩
  · -- Positive side: distLe r via reverse mod transfer.
    exact shapeDistLe_to_actual_distLe_mod hr hwq hq hLe
  · -- Negative side: suppose distLe (r-1); apply forward mod to get
    -- shapeDistLeMod (r-1), contradicting hNotLt.
    intro hd
    have hr_minus : r - 1 ≤ 8 := Nat.le_trans (Nat.sub_le _ _) hr
    have : shapeDistLeMod (activeRank k) n (r - 1) (shapeEndpointModOfWord n wq) = true :=
      actual_distLe_to_shapeDistLe_mod hr_minus hwq hq hd
    rw [this] at hNotLt
    exact Bool.noConfusion hNotLt

/-- **Reverse INF distEq transfer.** From `shapeDistEqInf = true` on the
inf shape endpoint of `wq`, conclude `distEq k n 1 r q` for `q = evalWord k n wq`.
Uses forward inf distLe (which needs `17 ≤ n`) to negate the lower-radius shape
case; needs the budget `r + wq.length ≤ 8`. -/
theorem shapeDistEq_to_actual_distEq_inf
    {k n : Nat} [NeZero k] [NeZero n] (hn : 17 ≤ n)
    {wq : Word k} {r : Nat} {q : X k n}
    (hbudget : r + wq.length ≤ 8)
    (hq : q = evalWord k n wq)
    (h : shapeDistEqInf (activeRank k) r (shapeEndpointInfOfWord wq) = true) :
    distEq k n 1 r q := by
  -- Bookkeeping: r ≤ 8 and wq.length ≤ 8 from the budget.
  have hr : r ≤ 8 := by omega
  have hwq : wq.length ≤ 8 := by omega
  -- Unpack the boolean conjunction.
  unfold shapeDistEqInf at h
  have hLe : shapeDistLeInf (activeRank k) r (shapeEndpointInfOfWord wq) = true := by
    cases hLe_b : shapeDistLeInf (activeRank k) r (shapeEndpointInfOfWord wq)
    · rw [hLe_b] at h; simp at h
    · rfl
  have hNotLt : shapeDistLeInf (activeRank k) (r - 1) (shapeEndpointInfOfWord wq) = false := by
    cases hNotLt_b : shapeDistLeInf (activeRank k) (r - 1) (shapeEndpointInfOfWord wq)
    · rfl
    · rw [hNotLt_b] at h; rw [hLe] at h; simp at h
  refine ⟨?_, ?_⟩
  · -- Positive side: distLe r via reverse inf transfer.
    exact shapeDistLe_to_actual_distLe_inf hr hwq hq hLe
  · -- Negative side: suppose distLe (r-1); apply forward inf to get
    -- shapeDistLeInf (r-1), contradicting hNotLt.
    intro hd
    have hbudget_minus : (r - 1) + wq.length ≤ 8 := by omega
    have : shapeDistLeInf (activeRank k) (r - 1) (shapeEndpointInfOfWord wq) = true :=
      actual_distLe_to_shapeDistLe_inf_large hn hbudget_minus hq hd
    rw [this] at hNotLt
    exact Bool.noConfusion hNotLt

/-- **Forward MOD distEq transfer.** From `distEq k n 1 r q`, conclude
`shapeDistEqMod = true` on the mod shape endpoint of `wq`. -/
theorem actual_distEq_to_shapeDistEq_mod
    {k n : Nat} [NeZero k] [NeZero n]
    {wq : Word k} {r : Nat} {q : X k n}
    (hr : r ≤ 8) (hwq : wq.length ≤ 8) (hq : q = evalWord k n wq)
    (hd : distEq k n 1 r q) :
    shapeDistEqMod (activeRank k) n r (shapeEndpointModOfWord n wq) = true := by
  obtain ⟨hLe_actual, hNotLt_actual⟩ := hd
  -- Forward mod: actual distLe r ⇒ shape distLe r.
  have hShapeLe : shapeDistLeMod (activeRank k) n r (shapeEndpointModOfWord n wq) = true :=
    actual_distLe_to_shapeDistLe_mod hr hwq hq hLe_actual
  -- ¬ shape distLe (r-1): by contradiction.
  have hShapeNotLt : shapeDistLeMod (activeRank k) n (r - 1) (shapeEndpointModOfWord n wq) = false := by
    cases hbool : shapeDistLeMod (activeRank k) n (r - 1) (shapeEndpointModOfWord n wq) with
    | false => rfl
    | true =>
      -- Apply reverse mod transfer at radius r - 1.
      have hr_minus : r - 1 ≤ 8 := Nat.le_trans (Nat.sub_le _ _) hr
      exact absurd (shapeDistLe_to_actual_distLe_mod hr_minus hwq hq hbool) hNotLt_actual
  -- Package as boolean conjunction.
  unfold shapeDistEqMod
  rw [hShapeLe, hShapeNotLt]
  rfl

/-- **Forward INF distEq transfer (large `n`).** From `distEq k n 1 r q`,
conclude `shapeDistEqInf = true` on the inf shape endpoint of `wq`.  Needs
the same `17 ≤ n` and budget `r + wq.length ≤ 8` as the underlying forward inf
distLe transfer. -/
theorem actual_distEq_to_shapeDistEq_inf_large
    {k n : Nat} [NeZero k] [NeZero n] (hn : 17 ≤ n)
    {wq : Word k} {r : Nat} {q : X k n}
    (hbudget : r + wq.length ≤ 8)
    (hq : q = evalWord k n wq)
    (hd : distEq k n 1 r q) :
    shapeDistEqInf (activeRank k) r (shapeEndpointInfOfWord wq) = true := by
  obtain ⟨hLe_actual, hNotLt_actual⟩ := hd
  have hr : r ≤ 8 := by omega
  have hwq : wq.length ≤ 8 := by omega
  -- Forward inf: actual distLe r ⇒ shape distLe r.
  have hShapeLe : shapeDistLeInf (activeRank k) r (shapeEndpointInfOfWord wq) = true :=
    actual_distLe_to_shapeDistLe_inf_large hn hbudget hq hLe_actual
  -- ¬ shape distLe (r-1): by contradiction.
  have hShapeNotLt : shapeDistLeInf (activeRank k) (r - 1) (shapeEndpointInfOfWord wq) = false := by
    cases hbool : shapeDistLeInf (activeRank k) (r - 1) (shapeEndpointInfOfWord wq) with
    | false => rfl
    | true =>
      -- Apply reverse inf transfer at radius r - 1.
      have hr_minus : r - 1 ≤ 8 := Nat.le_trans (Nat.sub_le _ _) hr
      exact absurd (shapeDistLe_to_actual_distLe_inf hr_minus hwq hq hbool) hNotLt_actual
  unfold shapeDistEqInf
  rw [hShapeLe, hShapeNotLt]
  rfl

/-! ### GROUP B: append-step endpoint compatibility

Structural lemmas that express how `encodeWord` and `shapeEndpoint{Inf,Mod}OfWord`
factor over appending a single step.

Pipeline:
* `encodeWordAux_append_step`: encoding `wq ++ [s]` from state `data` produces
  the result of encoding `wq` from `data` followed by encoding `s` from the
  resulting state — when both subencodings succeed.
* `encodeWord_append_step`: the same, specialised to the start-state
  `EnvData.empty k`.
* `ShapeWord.eval_append`: shape-word evaluation is multiplicative over `++`.
* `ShapeNF.mul_one`: identity on the right.
* `shapeEndpointInf_append_active_step` / `shapeEndpointMod_append_active_step`:
  the endpoint identity, with `RHS = (ShapeNF.mul (ShapeWord.eval sw_wq)
  (ShapeStep.eval t)).canon` (resp. `((...).reduceMod n).canon`).  The user-
  facing canon on the LHS is exactly `(ShapeWord.eval (sw_wq ++ [t])).canon`,
  which reduces to the RHS via `ShapeWord.eval_append` and `ShapeNF.mul_one`. -/

/-- Bridge between the `(List.finRange 8).foldr` form in `ShapeNF.mul.z` and
`sumFinInt 8`. -/
theorem ShapeNF.foldr_eq_sumFinInt (f : ShapeLabel → Int) :
    (List.finRange 8).foldr (fun i acc => f i + acc) 0 = sumFinInt 8 f := by
  unfold sumFinInt
  -- (L.map f).foldr (· + ·) 0 = L.foldr (fun i acc => f i + acc) 0.
  generalize hL : List.finRange 8 = L
  clear hL
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    show f hd + tl.foldr (fun i acc => f i + acc) 0
          = f hd + (tl.map f).foldr (· + ·) 0
    rw [ih]

/-- The `z`-component of `ShapeNF.mul`, expressed via `sumFinInt`. -/
theorem ShapeNF.mul_z_eq (x y : ShapeNF) :
    (ShapeNF.mul x y).z = x.z + y.z + sumFinInt 8 (fun i => x.a i * y.c i) := by
  show x.z + y.z + (List.finRange 8).foldr (fun i acc => x.a i * y.c i + acc) 0
        = x.z + y.z + sumFinInt 8 (fun i => x.a i * y.c i)
  rw [ShapeNF.foldr_eq_sumFinInt]

/-- `ShapeNF.mul ShapeNF.one y = y`.  Left identity for the cover product. -/
theorem ShapeNF.one_mul (y : ShapeNF) : ShapeNF.mul ShapeNF.one y = y := by
  apply ShapeNF.ext
  · intro i
    show (0 : Int) + y.a i = y.a i
    exact Int.zero_add _
  · intro i
    show (0 : Int) + y.c i = y.c i
    exact Int.zero_add _
  · rw [ShapeNF.mul_z_eq]
    have hsum : sumFinInt 8 (fun i => (0 : Int) * y.c i) = 0 :=
      sumFinInt_eq_zero (fun _ => Int.zero_mul _)
    show (0 : Int) + y.z + sumFinInt 8 (fun i => (ShapeNF.one).a i * y.c i) = y.z
    show (0 : Int) + y.z + sumFinInt 8 (fun i => (0 : Int) * y.c i) = y.z
    rw [hsum, Int.add_zero, Int.zero_add]

/-- `ShapeNF.mul x ShapeNF.one = x`.  Right identity for the cover product. -/
theorem ShapeNF.mul_one (x : ShapeNF) : ShapeNF.mul x ShapeNF.one = x := by
  apply ShapeNF.ext
  · intro i
    show x.a i + (0 : Int) = x.a i
    exact Int.add_zero _
  · intro i
    show x.c i + (0 : Int) = x.c i
    exact Int.add_zero _
  · rw [ShapeNF.mul_z_eq]
    have hsum : sumFinInt 8 (fun i => x.a i * (0 : Int)) = 0 :=
      sumFinInt_eq_zero (fun _ => Int.mul_zero _)
    show x.z + (0 : Int) + sumFinInt 8 (fun i => x.a i * (ShapeNF.one).c i) = x.z
    show x.z + (0 : Int) + sumFinInt 8 (fun i => x.a i * (0 : Int)) = x.z
    rw [hsum, Int.add_zero, Int.add_zero]

/-- Associativity for the cover product. -/
theorem ShapeNF.mul_assoc (x y w : ShapeNF) :
    ShapeNF.mul (ShapeNF.mul x y) w = ShapeNF.mul x (ShapeNF.mul y w) := by
  apply ShapeNF.ext
  · intro i
    show (x.a i + y.a i) + w.a i = x.a i + (y.a i + w.a i)
    exact Int.add_assoc _ _ _
  · intro i
    show (x.c i + y.c i) + w.c i = x.c i + (y.c i + w.c i)
    exact Int.add_assoc _ _ _
  · rw [ShapeNF.mul_z_eq, ShapeNF.mul_z_eq, ShapeNF.mul_z_eq, ShapeNF.mul_z_eq]
    -- LHS: ((x.z + y.z + Σ x.a·y.c) + w.z) + Σ (x.a+y.a)·w.c.
    -- RHS: x.z + (y.z + w.z + Σ y.a·w.c) + Σ x.a·(y.c+w.c).
    show (x.z + y.z + sumFinInt 8 (fun i => x.a i * y.c i)) + w.z
          + sumFinInt 8 (fun i => (ShapeNF.mul x y).a i * w.c i)
        = x.z + (y.z + w.z + sumFinInt 8 (fun i => y.a i * w.c i))
          + sumFinInt 8 (fun i => x.a i * (ShapeNF.mul y w).c i)
    -- (mul x y).a i = x.a i + y.a i.  (mul y w).c i = y.c i + w.c i.
    have hL : sumFinInt 8 (fun i => (ShapeNF.mul x y).a i * w.c i)
        = sumFinInt 8 (fun i => x.a i * w.c i) + sumFinInt 8 (fun i => y.a i * w.c i) := by
      rw [← sumFinInt_add 8 (fun i => x.a i * w.c i) (fun i => y.a i * w.c i)]
      apply sumFinInt_congr; intro i
      show (x.a i + y.a i) * w.c i = x.a i * w.c i + y.a i * w.c i
      exact Int.add_mul _ _ _
    have hR : sumFinInt 8 (fun i => x.a i * (ShapeNF.mul y w).c i)
        = sumFinInt 8 (fun i => x.a i * y.c i) + sumFinInt 8 (fun i => x.a i * w.c i) := by
      rw [← sumFinInt_add 8 (fun i => x.a i * y.c i) (fun i => x.a i * w.c i)]
      apply sumFinInt_congr; intro i
      show x.a i * (y.c i + w.c i) = x.a i * y.c i + x.a i * w.c i
      exact Int.mul_add _ _ _
    rw [hL, hR]
    generalize sumFinInt 8 (fun i => x.a i * y.c i) = S1
    generalize sumFinInt 8 (fun i => x.a i * w.c i) = S2
    generalize sumFinInt 8 (fun i => y.a i * w.c i) = S3
    omega

/-- `ShapeWord.eval` is multiplicative under list concatenation:
`eval (w1 ++ w2) = mul (eval w1) (eval w2)`. -/
theorem ShapeWord.eval_append (w1 w2 : ShapeWord) :
    ShapeWord.eval (w1 ++ w2) = ShapeNF.mul (ShapeWord.eval w1) (ShapeWord.eval w2) := by
  induction w1 with
  | nil =>
    show ShapeWord.eval w2 = ShapeNF.mul ShapeNF.one (ShapeWord.eval w2)
    rw [ShapeNF.one_mul]
  | cons s ss ih =>
    show ShapeNF.mul s.eval (ShapeWord.eval (ss ++ w2))
          = ShapeNF.mul (ShapeNF.mul s.eval (ShapeWord.eval ss)) (ShapeWord.eval w2)
    rw [ih]
    exact (ShapeNF.mul_assoc _ _ _).symm

/-- `encodeWordAux` factors over appending a single step: when
`encodeWordAux w data = some (sw, d')` and `encodeStep d' s = some (t, d'')`,
encoding `w ++ [s]` from `data` yields `sw ++ [t]` with final state `d''`. -/
theorem encodeWordAux_append_step {k : Nat} (w : Word k) (data : EnvData k)
    {sw : ShapeWord} {d' : EnvData k} (hw : encodeWordAux w data = some (sw, d'))
    (s : Step k) {t : ShapeStep} {d'' : EnvData k}
    (hs : encodeStep d' s = some (t, d'')) :
    encodeWordAux (w ++ [s]) data = some (sw ++ [t], d'') := by
  induction w generalizing data sw d' with
  | nil =>
    -- encodeWordAux [] data = some ([], data), so sw = [], d' = data.
    have hbody : encodeWordAux ([] : Word k) data = some ([], data) := rfl
    rw [hbody] at hw
    have hp : ([], data) = (sw, d') := Option.some.inj hw
    have hsw : sw = [] := (Prod.mk.inj hp).1.symm
    have hd' : d' = data := (Prod.mk.inj hp).2.symm
    subst hsw
    -- d' = data; we want d' to disappear so encodeStep d' s = encodeStep data s.
    subst hd'
    -- After subst hd' (d' = data), `data` got replaced by `d'`.
    -- Goal now: encodeWordAux ([] ++ [s]) d' = some ([] ++ [t], d'').
    -- [] ++ [s] = [s], [] ++ [t] = [t].
    show encodeWordAux [s] d' = some ([t], d'')
    -- encodeWordAux [s] d' unfolds to: match encodeStep d' s with ...
    show (match encodeStep d' s with
          | none => none
          | some (sw_h, d_h) =>
            match encodeWordAux ([] : Word k) d_h with
            | none => none
            | some (rest, d_t) => some (sw_h :: rest, d_t))
        = some ([t], d'')
    rw [hs]
    show (match encodeWordAux ([] : Word k) d'' with
          | none => none
          | some (rest, d_t) => some (t :: rest, d_t)) = some ([t], d'')
    have hempty : encodeWordAux ([] : Word k) d'' = some ([], d'') := rfl
    rw [hempty]
  | cons s₀ ss ih =>
    -- encodeWordAux (s₀ :: ss) data = match encodeStep data s₀ with ...
    have hbody : encodeWordAux (s₀ :: ss) data
        = (match encodeStep data s₀ with
            | none => none
            | some (sw_h, d_h) =>
              match encodeWordAux ss d_h with
              | none => none
              | some (rest, d_t) => some (sw_h :: rest, d_t)) := rfl
    rw [hbody] at hw
    match hstep : encodeStep data s₀ with
    | none => rw [hstep] at hw; cases hw
    | some (sw_h, d_h) =>
      rw [hstep] at hw
      have hred : (match (some (sw_h, d_h) : Option (ShapeStep × EnvData k)) with
                    | none => none
                    | some (sw_h, d_h) =>
                      match encodeWordAux ss d_h with
                      | none => none
                      | some (rest, d_t) => some (sw_h :: rest, d_t))
                = (match encodeWordAux ss d_h with
                    | none => none
                    | some (rest, d_t) => some (sw_h :: rest, d_t)) := rfl
      rw [hred] at hw
      match hauxtail : encodeWordAux ss d_h with
      | none => rw [hauxtail] at hw; cases hw
      | some (sw_t, d_t) =>
        rw [hauxtail] at hw
        have hred2 : (match (some (sw_t, d_t) : Option (ShapeWord × EnvData k)) with
                      | none => none
                      | some (rest, d_t) => some (sw_h :: rest, d_t))
                  = some (sw_h :: sw_t, d_t) := rfl
        rw [hred2] at hw
        have hp : (sw_h :: sw_t, d_t) = (sw, d') := Option.some.inj hw
        have hsw_eq : sw = sw_h :: sw_t := (Prod.mk.inj hp).1.symm
        have hd'_eq : d' = d_t := (Prod.mk.inj hp).2.symm
        subst hsw_eq; subst hd'_eq
        -- Now apply ih to the tail (ss, d_h, sw_t, d').
        -- ih : ∀ data sw d', encodeWordAux ss data = some (sw, d') →
        --   encodeStep d' s = some (t, d'') →
        --   encodeWordAux (ss ++ [s]) data = some (sw ++ [t], d'').
        have hih : encodeWordAux (ss ++ [s]) d_h = some (sw_t ++ [t], d'') :=
          ih d_h hauxtail hs
        -- Goal: encodeWordAux ((s₀ :: ss) ++ [s]) data = some ((sw_h :: sw_t) ++ [t], d'').
        show encodeWordAux ((s₀ :: ss) ++ [s]) data
              = some ((sw_h :: sw_t) ++ [t], d'')
        have hcons_append : (s₀ :: ss) ++ [s] = s₀ :: (ss ++ [s]) := by
          rfl
        rw [hcons_append]
        show (match encodeStep data s₀ with
              | none => none
              | some (sw_h', d_h') =>
                match encodeWordAux (ss ++ [s]) d_h' with
                | none => none
                | some (rest, d_t') => some (sw_h' :: rest, d_t')) = _
        rw [hstep]
        show (match encodeWordAux (ss ++ [s]) d_h with
              | none => none
              | some (rest, d_t') => some (sw_h :: rest, d_t')) = _
        rw [hih]
        show some (sw_h :: (sw_t ++ [t]), d'') = some ((sw_h :: sw_t) ++ [t], d'')
        have hlist : sw_h :: (sw_t ++ [t]) = (sw_h :: sw_t) ++ [t] := by rfl
        rw [hlist]

/-- `encodeWord` (start state = empty) factors over appending a single step. -/
theorem encodeWord_append_step {k : Nat} {w : Word k}
    {sw : ShapeWord} {data : EnvData k}
    (hw : encodeWord w = some (sw, data))
    {s : Step k} {t : ShapeStep} {data' : EnvData k}
    (hs : encodeStep data s = some (t, data')) :
    encodeWord (w ++ [s]) = some (sw ++ [t], data') := by
  unfold encodeWord at hw ⊢
  exact encodeWordAux_append_step w (EnvData.empty k) hw s hs

/-- **Inf append-step endpoint compatibility (encoded form).**  When `wq`
encodes successfully with shape word `sw_wq` and final state `data`, and the
appended step `s` encodes against `data` to shape step `t`, the inf shape
endpoint of `wq ++ [s]` is the canon of the cover product
`ShapeNF.mul (ShapeWord.eval sw_wq) (ShapeStep.eval t)`. -/
theorem shapeEndpointInf_append_active_step {k : Nat} [NeZero k]
    {wq : Word k} {sw_wq : ShapeWord} {data : EnvData k}
    (henc : encodeWord wq = some (sw_wq, data))
    {s : Step k} {t : ShapeStep} {data' : EnvData k}
    (hencs : encodeStep data s = some (t, data')) :
    shapeEndpointInfOfWord (wq ++ [s])
      = (ShapeNF.mul (ShapeWord.eval sw_wq) (ShapeStep.eval t)).canon := by
  -- LHS: shapeEndpointInfOfWord (wq ++ [s]) = (eval (sw_wq ++ [t])).canon
  --       via encodeWord_append_step.
  have hencApp : encodeWord (wq ++ [s]) = some (sw_wq ++ [t], data') :=
    encodeWord_append_step henc hencs
  rw [shapeEndpointInfOfWord_eq hencApp]
  -- Goal: (eval (sw_wq ++ [t])).canon = (mul (eval sw_wq) (eval t)).canon.
  -- Unfold eval (sw_wq ++ [t]) via eval_append + eval [t] = mul t.eval one = t.eval.
  rw [ShapeWord.eval_append]
  -- Goal: (mul (eval sw_wq) (eval [t])).canon = (mul (eval sw_wq) (eval t)).canon.
  -- eval [t] = mul t.eval one (definition of eval on cons).
  show (ShapeNF.mul (ShapeWord.eval sw_wq) (ShapeNF.mul t.eval ShapeNF.one)).canon
        = (ShapeNF.mul (ShapeWord.eval sw_wq) t.eval).canon
  rw [ShapeNF.mul_one]

/-- **Mod append-step endpoint compatibility (encoded form).**  When `wq`
encodes successfully with shape word `sw_wq` and final state `data`, and the
appended step `s` encodes against `data` to shape step `t`, the mod shape
endpoint of `wq ++ [s]` is `((mul (eval sw_wq) (eval t)).reduceMod n).canon`. -/
theorem shapeEndpointMod_append_active_step {k : Nat} [NeZero k] (n : Nat)
    {wq : Word k} {sw_wq : ShapeWord} {data : EnvData k}
    (henc : encodeWord wq = some (sw_wq, data))
    {s : Step k} {t : ShapeStep} {data' : EnvData k}
    (hencs : encodeStep data s = some (t, data')) :
    shapeEndpointModOfWord n (wq ++ [s])
      = ((ShapeNF.mul (ShapeWord.eval sw_wq) (ShapeStep.eval t)).reduceMod n).canon := by
  have hencApp : encodeWord (wq ++ [s]) = some (sw_wq ++ [t], data') :=
    encodeWord_append_step henc hencs
  rw [shapeEndpointModOfWord_eq hencApp]
  rw [ShapeWord.eval_append]
  show (((ShapeNF.mul (ShapeWord.eval sw_wq) (ShapeNF.mul t.eval ShapeNF.one)).reduceMod n)).canon
        = (((ShapeNF.mul (ShapeWord.eval sw_wq) t.eval)).reduceMod n).canon
  rw [ShapeNF.mul_one]

/-! ## Packet 7c5d-2: actual `redPred` ⇒ shape red candidate membership

We assemble the forward direction of red soundness.

**Target landed:**
* `actual_redPred_to_shapeRed_inf_large` (`17 ≤ n`, inf variant).

**Target deferred** (mod variant): `actual_redPred_to_shapeRed_mod`.
Blocker: the mod neighbour identity
`((mul x u.eval).reduceMod n).canon = ((mul (eval sw_wq) t.eval).reduceMod n).canon`
needs a right-multiplicativity lemma `env.interpNF (mul A (step.eval)) = env.interpNF A
* env.interpNF (step.eval)` (analogous to the existing left-multiplicativity
`interpNF_mul_step_active`).  With that lemma in hand, `canon_reduceMod_eq_of_reduce_interpNF_eq`
closes the loop the same way `canon_eq_of_interpNF_eq` does for the inf variant.

Strategy for the landed (inf) target:
* **Root**: forward distEq transfer (7c5d-1) on `hred.1 : distEq 4 q`.
* **Neighbour**: for each active shape step `u`, build `t := u.mapLabel σ`
  (σ from 7c5c-3a's realisation `relabel σ (eval sw_wq) = shapeEndpointInfOfWord wq`),
  interpret `t` under the env from `data_wq` to obtain an actual step `s_actual`,
  apply `hred.2 s_actual`, and forward-transfer at `wq ++ [s_actual]` to land
  `shapeDistEqInf 3 (shapeEndpointInfOfWord (wq ++ [s_actual])) = true`.
  Bridge the shape NF via `canon_eq_of_interpNF_eq`:
  `(mul (eval sw_wq) t.eval)` and `(eval sw_app)` interpret (under their own
  encoders) to `H.evalWord (wq ++ [s_actual])`, so their canons agree.
  σ-relabel + `canon_relabel` then gives
  `(mul (eval sw_wq) t.eval).canon = (mul x u.eval).canon`.

Candidate-list `.contains` uses `BEq ShapeNF := ⟨ShapeNF.beq⟩`. -/

/-! ### BEq instance + contains characterisation -/

instance : BEq ShapeNF := ⟨ShapeNF.beq⟩

theorem ShapeNF.contains_eq_true_iff_mem
    {xs : List ShapeNF} {x : ShapeNF} :
    xs.contains x = true ↔ x ∈ xs := by
  constructor
  · intro h
    rw [List.contains_iff_exists_mem_beq] at h
    obtain ⟨e, he_mem, he_beq⟩ := h
    -- he_beq : (x == e) = true.  Under our BEq instance, this is ShapeNF.beq x e = true.
    have hbeq : ShapeNF.beq x e = true := he_beq
    have he_eq : x = e := ShapeNF.eq_of_beq hbeq
    rw [he_eq]; exact he_mem
  · intro hx
    rw [List.contains_iff_exists_mem_beq]
    refine ⟨x, hx, ?_⟩
    -- Goal: (x == x) = true.  Under our BEq, this is ShapeNF.beq x x = true.
    show ShapeNF.beq x x = true
    exact ShapeNF.beq_refl x

/-! ### Active step characterisations -/

/-- Every active step `u : ShapeStep` lies in `activeSteps m`. -/
theorem mem_activeSteps_of_active {m : Nat} {u : ShapeStep}
    (hu : ShapeStep.Active m u) : u ∈ activeSteps m := by
  cases u with
  | Ap i =>
    -- ShapeStep.Active m (.Ap i) is i.val < m.  i ∈ activeLabels m, and .Ap i ∈ shapeStepsAt i.
    have hi_lt_m : i.val < m := hu
    have hi_lt_8 : i.val < 8 := i.isLt
    unfold activeSteps
    rw [List.mem_flatMap]
    refine ⟨i, ?_, ?_⟩
    · unfold activeLabels
      rw [List.mem_filterMap]
      refine ⟨i.val, List.mem_range.mpr hi_lt_m, ?_⟩
      show (if h : i.val < 8 then some (⟨i.val, h⟩ : Fin 8) else none) = some i
      rw [dif_pos hi_lt_8]
    · show ShapeStep.Ap i ∈ [ShapeStep.Ap i, ShapeStep.Am i, ShapeStep.Cp i, ShapeStep.Cm i]
      exact List.mem_cons_self
  | Am i =>
    have hi_lt_m : i.val < m := hu
    have hi_lt_8 : i.val < 8 := i.isLt
    unfold activeSteps
    rw [List.mem_flatMap]
    refine ⟨i, ?_, ?_⟩
    · unfold activeLabels
      rw [List.mem_filterMap]
      refine ⟨i.val, List.mem_range.mpr hi_lt_m, ?_⟩
      show (if h : i.val < 8 then some (⟨i.val, h⟩ : Fin 8) else none) = some i
      rw [dif_pos hi_lt_8]
    · show ShapeStep.Am i ∈ [ShapeStep.Ap i, ShapeStep.Am i, ShapeStep.Cp i, ShapeStep.Cm i]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  | Cp i =>
    have hi_lt_m : i.val < m := hu
    have hi_lt_8 : i.val < 8 := i.isLt
    unfold activeSteps
    rw [List.mem_flatMap]
    refine ⟨i, ?_, ?_⟩
    · unfold activeLabels
      rw [List.mem_filterMap]
      refine ⟨i.val, List.mem_range.mpr hi_lt_m, ?_⟩
      show (if h : i.val < 8 then some (⟨i.val, h⟩ : Fin 8) else none) = some i
      rw [dif_pos hi_lt_8]
    · show ShapeStep.Cp i ∈ [ShapeStep.Ap i, ShapeStep.Am i, ShapeStep.Cp i, ShapeStep.Cm i]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | Cm i =>
    have hi_lt_m : i.val < m := hu
    have hi_lt_8 : i.val < 8 := i.isLt
    unfold activeSteps
    rw [List.mem_flatMap]
    refine ⟨i, ?_, ?_⟩
    · unfold activeLabels
      rw [List.mem_filterMap]
      refine ⟨i.val, List.mem_range.mpr hi_lt_m, ?_⟩
      show (if h : i.val < 8 then some (⟨i.val, h⟩ : Fin 8) else none) = some i
      rw [dif_pos hi_lt_8]
    · show ShapeStep.Cm i ∈ [ShapeStep.Ap i, ShapeStep.Am i, ShapeStep.Cp i, ShapeStep.Cm i]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))

theorem active_of_mem_activeSteps {m : Nat} {u : ShapeStep}
    (hu : u ∈ activeSteps m) : ShapeStep.Active m u := by
  unfold activeSteps at hu
  rw [List.mem_flatMap] at hu
  obtain ⟨i, hi_mem, hu_mem⟩ := hu
  unfold activeLabels at hi_mem
  rw [List.mem_filterMap] at hi_mem
  obtain ⟨n, hn_mem, hn_eq⟩ := hi_mem
  by_cases hn_lt : n < 8
  · rw [dif_pos hn_lt] at hn_eq
    have hi_eq : i = ⟨n, hn_lt⟩ := (Option.some.inj hn_eq).symm
    subst hi_eq
    have hn_lt_m : n < m := List.mem_range.mp hn_mem
    rcases List.mem_cons.mp hu_mem with hh | hh
    · subst hh; exact hn_lt_m
    rcases List.mem_cons.mp hh with hh | hh
    · subst hh; exact hn_lt_m
    rcases List.mem_cons.mp hh with hh | hh
    · subst hh; exact hn_lt_m
    rw [List.mem_singleton] at hh
    subst hh; exact hn_lt_m
  · rw [dif_neg hn_lt] at hn_eq
    exact absurd hn_eq (by simp)

/-- Single-step `mapLabel`-Active preservation. -/
theorem ShapeStep.Active.mapLabel {m : Nat} {σ : ShapeLabel → ShapeLabel}
    (hσ : ∀ i : ShapeLabel, i.val < m → (σ i).val < m)
    {u : ShapeStep} (hu : ShapeStep.Active m u) :
    ShapeStep.Active m (u.mapLabel σ) := by
  cases u with
  | Ap i => exact hσ i hu
  | Am i => exact hσ i hu
  | Cp i => exact hσ i hu
  | Cm i => exact hσ i hu

/-! ### relabel σ on `(u.mapLabel σ).eval` collapses to `u.eval` -/

theorem ShapeStep.relabel_mapLabel_eval {σ : ShapeLabel → ShapeLabel}
    (hinj : Function.Injective σ) (hsurj : Function.Surjective σ) (u : ShapeStep) :
    ShapeNF.relabel σ ((u.mapLabel σ).eval) = u.eval := by
  rw [ShapeStep.eval_mapLabel hinj hsurj]
  -- Goal: relabel σ (relabel (invShapeLabel σ) u.eval) = u.eval
  rw [ShapeNF.relabel_relabel]
  -- Goal: relabel (fun l => invShapeLabel σ (σ l)) u.eval = u.eval
  have hid : (fun l : ShapeLabel => invShapeLabel σ (σ l)) = id := by
    funext l; exact invShapeLabel_left hinj l
  rw [hid]
  -- relabel id u.eval = u.eval by ShapeNF.ext (a, c, z all identical).
  apply ShapeNF.ext
  · intro l; rfl
  · intro l; rfl
  · rfl

/-! ### `evalWord` over `wq ++ [s]` factors -/

theorem evalWord_append_singleton (k n : Nat) [NeZero n] (wq : Word k) (s : Step k) :
    evalWord k n (wq ++ [s]) = evalWord k n wq * evalStep s := by
  rw [evalWord_append]
  show evalWord k n wq * evalWord k n [s] = evalWord k n wq * evalStep s
  show evalWord k n wq * (evalStep s * evalWord k n []) = evalWord k n wq * evalStep s
  rw [evalWord_nil, mul_one_X]

/-! ### `interpWord` over `++ [t]` -/

theorem ShapeEnv.interpWord_append_singleton
    {k m : Nat} [NeZero k] (env : ShapeEnv k m)
    {sw1 : ShapeWord} {w1 : Word k} (hw1 : env.interpWord sw1 = some w1)
    {t : ShapeStep} {s : Step k} (ht : env.interpStep t = some s) :
    env.interpWord (sw1 ++ [t]) = some (w1 ++ [s]) := by
  induction sw1 generalizing w1 with
  | nil =>
    have hw1' : w1 = [] := by
      have hi : env.interpWord ([] : ShapeWord) = some [] := rfl
      rw [hi] at hw1
      exact (Option.some.inj hw1).symm
    subst hw1'
    show env.interpWord ([] ++ [t]) = some ([] ++ [s])
    show env.interpWord [t] = some [s]
    show (match env.interpStep t with
            | none => none
            | some t' => (env.interpWord ([] : ShapeWord)).map (fun rest => t' :: rest))
        = some [s]
    rw [ht]
    show (some ([] : Word k)).map (fun rest => s :: rest) = some [s]
    rfl
  | cons s0 ss ih =>
    -- Extract t0 and w1' from hw1 via a manual `Option` case-split.
    -- We use `Option.isSome_iff_exists` to pin down the some-case.
    have hbase : env.interpWord (s0 :: ss)
        = (match env.interpStep s0 with
            | none => none
            | some t' => (env.interpWord ss).map (fun rest => t' :: rest)) := rfl
    rw [hbase] at hw1
    -- For interpStep s0 to be none would make hw1 = (none = some w1), contradiction.
    have hs0_some : (env.interpStep s0).isSome := by
      cases h_s0 : env.interpStep s0 with
      | none =>
        exfalso
        rw [h_s0] at hw1
        exact (nomatch hw1)
      | some _ => exact rfl
    let t0 : Step k := (env.interpStep s0).get hs0_some
    have ht0 : env.interpStep s0 = some t0 := (Option.some_get hs0_some).symm
    rw [ht0] at hw1
    -- For interpWord ss to be none would make hw1 = (none = some w1), contradiction.
    have hss_some : (env.interpWord ss).isSome := by
      cases h_ss : env.interpWord ss with
      | none =>
        exfalso
        rw [h_ss] at hw1
        exact (nomatch hw1)
      | some _ => exact rfl
    let w1' : Word k := (env.interpWord ss).get hss_some
    have hss_w1' : env.interpWord ss = some w1' := (Option.some_get hss_some).symm
    rw [hss_w1'] at hw1
    -- hw1 : (some w1').map (fun rest => t0 :: rest) = some w1, so w1 = t0 :: w1'.
    have hw1_some : some (t0 :: w1') = some w1 := hw1
    have hw1_eq : w1 = t0 :: w1' := (Option.some.inj hw1_some).symm
    subst hw1_eq
    have hihres : env.interpWord (ss ++ [t]) = some (w1' ++ [s]) := ih hss_w1'
    show env.interpWord ((s0 :: ss) ++ [t]) = some ((t0 :: w1') ++ [s])
    show env.interpWord (s0 :: (ss ++ [t])) = some (t0 :: (w1' ++ [s]))
    show (match env.interpStep s0 with
            | none => none
            | some t' => (env.interpWord (ss ++ [t])).map (fun rest => t' :: rest))
        = some (t0 :: (w1' ++ [s]))
    rw [ht0, hihres]
    rfl

/-! ### Root case wrappers -/

theorem actual_distEq_4_to_shapeDistEqMod_root
    {k n : Nat} [NeZero k] [NeZero n]
    {wq : Word k} {q : X k n}
    (hwq : wq.length ≤ 4) (hq : q = evalWord k n wq)
    (hd : distEq k n 1 4 q) :
    shapeDistEqMod (activeRank k) n 4 (shapeEndpointModOfWord n wq) = true := by
  have hr : 4 ≤ 8 := by omega
  have hwq8 : wq.length ≤ 8 := Nat.le_trans hwq (by omega)
  exact actual_distEq_to_shapeDistEq_mod hr hwq8 hq hd

theorem actual_distEq_4_to_shapeDistEqInf_root_large
    {k n : Nat} [NeZero k] [NeZero n] (hn : 17 ≤ n)
    {wq : Word k} {q : X k n}
    (hwq : wq.length ≤ 4) (hq : q = evalWord k n wq)
    (hd : distEq k n 1 4 q) :
    shapeDistEqInf (activeRank k) 4 (shapeEndpointInfOfWord wq) = true := by
  have hbudget : 4 + wq.length ≤ 8 := by omega
  exact actual_distEq_to_shapeDistEq_inf_large hn hbudget hq hd

/-! ### Canon-invariance of shapeDist predicates -/

theorem shapeDistLeInfIn_canon_invariant
    {E : List ShapeNF} {x y : ShapeNF} (h : x.canon = y.canon) :
    shapeDistLeInfIn E x = shapeDistLeInfIn E y := by
  unfold shapeDistLeInfIn
  rw [h]

theorem shapeDistLeInf_canon_invariant
    {m r : Nat} {x y : ShapeNF} (h : x.canon = y.canon) :
    shapeDistLeInf m r x = shapeDistLeInf m r y := by
  unfold shapeDistLeInf
  exact shapeDistLeInfIn_canon_invariant h

theorem shapeDistEqInf_canon_invariant
    {m r : Nat} {x y : ShapeNF} (h : x.canon = y.canon) :
    shapeDistEqInf m r x = shapeDistEqInf m r y := by
  unfold shapeDistEqInf
  rw [shapeDistLeInf_canon_invariant (m := m) (r := r) h,
      shapeDistLeInf_canon_invariant (m := m) (r := r - 1) h]

theorem shapeDistLeModIn_reduceMod_canon_invariant
    {E : List ShapeNF} {n : Nat} {x y : ShapeNF}
    (h : (x.reduceMod n).canon = (y.reduceMod n).canon) :
    shapeDistLeModIn E n x = shapeDistLeModIn E n y := by
  unfold shapeDistLeModIn
  rw [h]

theorem shapeDistLeMod_reduceMod_canon_invariant
    {m n r : Nat} {x y : ShapeNF}
    (h : (x.reduceMod n).canon = (y.reduceMod n).canon) :
    shapeDistLeMod m n r x = shapeDistLeMod m n r y := by
  unfold shapeDistLeMod
  exact shapeDistLeModIn_reduceMod_canon_invariant h

theorem shapeDistEqMod_reduceMod_canon_invariant
    {m n r : Nat} {x y : ShapeNF}
    (h : (x.reduceMod n).canon = (y.reduceMod n).canon) :
    shapeDistEqMod m n r x = shapeDistEqMod m n r y := by
  unfold shapeDistEqMod
  rw [shapeDistLeMod_reduceMod_canon_invariant (m := m) (r := r) h,
      shapeDistLeMod_reduceMod_canon_invariant (m := m) (r := r - 1) h]

/-! ### Neighbour-step helper: shape-NF identity for `(mul x u.eval).canon`

Given the encoding data of `wq` and a realising σ, the appended step `s_actual`
produces a shape endpoint whose canon equals `(mul x u.eval).canon`. -/

/-- For an active-preserving σ realising `relabel σ (eval sw_wq) = x` (where
`x = shapeEndpointInfOfWord wq = (eval sw_wq).canon`) and an active step `u`,
`shapeEndpointInfOfWord (wq ++ [s_actual])` has canon equal to `(mul x u.eval).canon`,
where `s_actual = env_wq.interpStep (u.mapLabel σ) `. -/
theorem shapeEndpointInf_append_canon_eq_mul_x_u
    {k : Nat} [NeZero k]
    {wq : Word k} (hwq : wq.length ≤ 4)
    {sw_wq : ShapeWord} {data_wq : EnvData k}
    (hcount_wq : data_wq.count ≤ activeRank k)
    (henc_wq : encodeWord wq = some (sw_wq, data_wq))
    (hactive_wq : ShapeWord.Active (activeRank k) sw_wq)
    {σ : ShapeLabel → ShapeLabel}
    (hσ_inj : Function.Injective σ) (hσ_surj : Function.Surjective σ)
    (hσ_act : ∀ i : ShapeLabel, i.val < activeRank k → (σ i).val < activeRank k)
    (hσ_eq : ShapeNF.relabel σ (ShapeWord.eval sw_wq) = shapeEndpointInfOfWord wq)
    {u : ShapeStep} (hu : ShapeStep.Active (activeRank k) u) :
    ∃ s_actual : Step k,
      (shapeEndpointInfOfWord (wq ++ [s_actual])).canon
        = (ShapeNF.mul (shapeEndpointInfOfWord wq) u.eval).canon := by
  -- Setup.
  let env_wq : ShapeEnv k (activeRank k) := data_wq.toShapeEnv hcount_wq
  let t : ShapeStep := u.mapLabel σ
  have ht_active : ShapeStep.Active (activeRank k) t :=
    ShapeStep.Active.mapLabel hσ_act hu
  -- env_wq.interpStep t = some s_actual.
  obtain ⟨s_actual, hs_actual⟩ := env_wq.interpStep_some_of_active ht_active
  refine ⟨s_actual, ?_⟩
  -- We'll compute via canon_eq_of_interpNF_eq.  Both x₁ := mul (eval sw_wq) t.eval
  -- and y₁ := eval sw_app interpret (under appropriate envs) to
  -- H.evalWord (wq ++ [s_actual]).
  -- Then x.canon = (relabel σ (eval sw_wq)).canon = (eval sw_wq).canon,
  -- and we link (mul x u.eval).canon = (mul (eval sw_wq) t.eval).canon via relabel-σ.
  -- ENCODE wq ++ [s_actual].
  have hwq_app_len : (wq ++ [s_actual]).length ≤ 8 := by
    rw [List.length_append, List.length_singleton]; omega
  obtain ⟨sw_app, data_app, hcount_app, henc_app, _hlen_app, hactive_app,
          _hinterpWord_app, hinterpNF_app⟩ :=
    encodeWord_eval_correspondence (wq ++ [s_actual]) hwq_app_len
  let env_app : ShapeEnv k (activeRank k) := data_app.toShapeEnv hcount_app
  -- shapeEndpointInfOfWord (wq ++ [s_actual]) = (eval sw_app).canon.
  rw [shapeEndpointInfOfWord_eq henc_app]
  -- (mul x u.eval).canon = (mul (eval sw_wq) t.eval).canon via relabel-σ.
  have hraw_t_eq : ShapeNF.mul (shapeEndpointInfOfWord wq) u.eval
      = ShapeNF.mul (ShapeNF.relabel σ (ShapeWord.eval sw_wq)) u.eval := by
    rw [hσ_eq]
  -- u.eval = relabel σ t.eval.
  have hu_eval_eq : u.eval = ShapeNF.relabel σ t.eval :=
    (ShapeStep.relabel_mapLabel_eval hσ_inj hσ_surj u).symm
  -- mul (relabel σ raw) u.eval = mul (relabel σ raw) (relabel σ t.eval) = relabel σ (mul raw t.eval).
  have hraw_t_eq2 : ShapeNF.mul (ShapeNF.relabel σ (ShapeWord.eval sw_wq)) u.eval
      = ShapeNF.relabel σ (ShapeNF.mul (ShapeWord.eval sw_wq) t.eval) := by
    rw [hu_eval_eq]
    exact (ShapeNF.relabel_mul hσ_inj hσ_surj (ShapeWord.eval sw_wq) t.eval).symm
  -- canon of relabel = canon: (relabel σ (mul raw t.eval)).canon = (mul raw t.eval).canon.
  have hcanon_x_eq : (ShapeNF.mul (shapeEndpointInfOfWord wq) u.eval).canon
      = (ShapeNF.mul (ShapeWord.eval sw_wq) t.eval).canon := by
    rw [hraw_t_eq, hraw_t_eq2]
    exact ShapeNF.canon_relabel σ hσ_inj hσ_surj _
  -- Now show (eval sw_app).canon = (mul (eval sw_wq) t.eval).canon.
  -- Both have the same interpNF under their respective envs.
  -- LHS: env_app.interpNF (eval sw_app) = H.evalWord (wq ++ [s_actual]) via hinterpNF_app.
  -- RHS: env_wq.interpNF (mul (eval sw_wq) t.eval) = H.evalWord (wq ++ [s_actual]).
  -- We bridge via interpWord_evalCorrespondence on sw_wq ++ [t].
  have hsw_t_active : ShapeWord.Active (activeRank k) (sw_wq ++ [t]) := by
    intro s' hs'
    rcases List.mem_append.mp hs' with hh | hh
    · exact hactive_wq s' hh
    · rw [List.mem_singleton] at hh
      subst hh
      exact ht_active
  have hinterpWord_wq : env_wq.interpWord sw_wq = some wq :=
    interpWord_encodeWord henc_wq hcount_wq
  have hinterpWord_app_sw_t : env_wq.interpWord (sw_wq ++ [t]) = some (wq ++ [s_actual]) :=
    env_wq.interpWord_append_singleton hinterpWord_wq hs_actual
  have hinterpNF_sw_t : env_wq.interpNF (ShapeWord.eval (sw_wq ++ [t]))
      = H.evalWord (wq ++ [s_actual]) :=
    env_wq.interpWord_evalCorrespondence hsw_t_active hinterpWord_app_sw_t
  -- eval (sw_wq ++ [t]) = mul (eval sw_wq) t.eval (after mul_one).
  have heval_sw_t : ShapeWord.eval (sw_wq ++ [t])
      = ShapeNF.mul (ShapeWord.eval sw_wq) t.eval := by
    rw [ShapeWord.eval_append]
    show ShapeNF.mul (ShapeWord.eval sw_wq)
            (ShapeNF.mul t.eval ShapeNF.one)
          = ShapeNF.mul (ShapeWord.eval sw_wq) t.eval
    rw [ShapeNF.mul_one]
  -- env_wq.interpNF (mul raw t.eval) = H.evalWord (wq ++ [s_actual]).
  have hinterpNF_mul : env_wq.interpNF (ShapeNF.mul (ShapeWord.eval sw_wq) t.eval)
      = H.evalWord (wq ++ [s_actual]) := by
    rw [← heval_sw_t]; exact hinterpNF_sw_t
  -- Active-support of both NFs.
  have hactive_eval_sw_wq : (ShapeWord.eval sw_wq).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive_wq
  have hactive_t_eval : t.eval.activeSupport (activeRank k) :=
    ShapeStep.eval_activeSupport ht_active
  have hactive_mul : (ShapeNF.mul (ShapeWord.eval sw_wq) t.eval).activeSupport (activeRank k) :=
    ShapeNF.activeSupport_mul hactive_eval_sw_wq hactive_t_eval
  have hactive_eval_sw_app : (ShapeWord.eval sw_app).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive_app
  -- Apply canon_eq_of_interpNF_eq with x := eval sw_app, y := mul ..., h := same interpNF.
  have heq : env_app.interpNF (ShapeWord.eval sw_app)
      = env_wq.interpNF (ShapeNF.mul (ShapeWord.eval sw_wq) t.eval) := by
    rw [hinterpNF_app, hinterpNF_mul]
  have hcanon_app_eq : (ShapeWord.eval sw_app).canon
      = (ShapeNF.mul (ShapeWord.eval sw_wq) t.eval).canon :=
    ShapeNF.canon_eq_of_interpNF_eq env_app env_wq hactive_eval_sw_app hactive_mul heq
  -- Combine: (eval sw_app).canon.canon = (mul raw t.eval).canon.canon
  --        = (mul raw t.eval).canon = (mul x u.eval).canon.
  rw [ShapeNF.canon_canon, hcanon_app_eq]
  exact hcanon_x_eq.symm

/-! ### Neighbour-step shape distance: actual ⇒ shape (inf, large `n`) -/

/-- **Neighbour-step (inf, large `n`).**  For every active shape step `u`,
`shapeDistEqInf (activeRank k) 3 (mul x u.eval) = true`, where
`x := shapeEndpointInfOfWord wq`.  Derived by manufacturing the actual step
`s_actual = env_wq.interpStep (u.mapLabel σ)`, then applying `hred.2 s_actual`
and the forward inf distEq transfer at `wq ++ [s_actual]`. -/
theorem actual_redPred_to_shapeDistEqInf_neighbour_large
    {k n : Nat} [NeZero k] [NeZero n] (hn : 17 ≤ n)
    {wq : Word k} {q : X k n}
    (hwq : wq.length ≤ 4) (hq : q = evalWord k n wq)
    (hred : redPred k n 1 q)
    {u : ShapeStep} (hu : ShapeStep.Active (activeRank k) u) :
    shapeDistEqInf (activeRank k) 3
        (ShapeNF.mul (shapeEndpointInfOfWord wq) u.eval) = true := by
  -- Setup: encoding data for wq.
  have hwq8 : wq.length ≤ 8 := by omega
  obtain ⟨sw_wq, data_wq, hcount_wq, henc_wq, _hlen_wq, hactive_wq,
          _hinterpWord_wq, _hinterpNF_wq⟩ :=
    encodeWord_eval_correspondence wq hwq8
  -- Get σ realising relabel σ (eval sw_wq) = shapeEndpointInfOfWord wq.
  have hak_le_8 : activeRank k ≤ 8 := Nat.min_le_right _ _
  have hactive_eval_sw_wq : (ShapeWord.eval sw_wq).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive_wq
  -- shapeEndpointInfOfWord wq = (eval sw_wq).canon.
  have hsep_wq : shapeEndpointInfOfWord wq = (ShapeWord.eval sw_wq).canon :=
    shapeEndpointInfOfWord_eq henc_wq
  -- (eval sw_wq).canon = (shapeEndpointInfOfWord wq) and the canon of that = itself.
  have hcanon_sep_wq : (shapeEndpointInfOfWord wq).canon = shapeEndpointInfOfWord wq := by
    rw [hsep_wq]; exact ShapeNF.canon_canon _
  have hy_canon_sw_wq : (ShapeWord.eval sw_wq).canon = shapeEndpointInfOfWord wq := hsep_wq.symm
  obtain ⟨σ, hσ_inj, hσ_surj, hσ_act, hσ_eq⟩ :=
    ShapeNF.exists_relabel_eq_of_canon_eq hactive_eval_sw_wq hak_le_8
      hcanon_sep_wq hy_canon_sw_wq
  -- Use the neighbour helper to get s_actual and the canon equality.
  obtain ⟨s_actual, hcanon_eq⟩ :=
    shapeEndpointInf_append_canon_eq_mul_x_u hwq hcount_wq henc_wq hactive_wq
      hσ_inj hσ_surj hσ_act hσ_eq hu
  -- Apply hred.2 s_actual : distEq 3 (q * evalStep s_actual).
  have hred3 : distEq k n 1 3 (q * evalStep s_actual) := hred.2 s_actual
  -- Rewrite q * evalStep s_actual = evalWord k n (wq ++ [s_actual]).
  have hev_app : evalWord k n (wq ++ [s_actual]) = q * evalStep s_actual := by
    rw [evalWord_append_singleton]; rw [hq]
  have hq' : q * evalStep s_actual = evalWord k n (wq ++ [s_actual]) := hev_app.symm
  -- Forward inf distEq transfer at wq ++ [s_actual], r := 3.
  have hbudget' : 3 + (wq ++ [s_actual]).length ≤ 8 := by
    rw [List.length_append, List.length_singleton]; omega
  have hshape3 : shapeDistEqInf (activeRank k) 3
      (shapeEndpointInfOfWord (wq ++ [s_actual])) = true :=
    actual_distEq_to_shapeDistEq_inf_large hn hbudget' hq' hred3
  -- Translate to (mul x u.eval) via canon-invariance.
  rw [shapeDistEqInf_canon_invariant hcanon_eq] at hshape3
  exact hshape3

/-! ### MAIN INF TARGET -/

/-- **Target inf (large `n`).** From the actual `redPred` on `q = evalWord k n wq`
(with `wq.length ≤ 4`), the inf shape endpoint of `wq` is a member of
`shapeRedCandidatesInf (activeRank k)`. -/
theorem actual_redPred_to_shapeRed_inf_large
    {k n : Nat} [NeZero k] [NeZero n] (hn : 17 ≤ n) {wq : Word k} {q : X k n}
    (hwq : wq.length ≤ 4) (hq : q = evalWord k n wq) (hred : redPred k n 1 q) :
    (shapeRedCandidatesInf (activeRank k)).contains (shapeEndpointInfOfWord wq) = true := by
  rw [ShapeNF.contains_eq_true_iff_mem]
  -- Show shapeEndpointInfOfWord wq ∈ shapeRedCandidatesInf (activeRank k).
  unfold shapeRedCandidatesInf
  -- shapeRedCandidatesInf m = E4.filter (fun x => shapeDistEqInfIn E4 E3 x && ...).
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · -- shapeEndpointInfOfWord wq ∈ shapeEndpointsUpTo (activeRank k) 4.
    have hr4 : (4 : Nat) ≤ 8 := by omega
    exact shapeEndpointInf_mem_endpoints hwq hr4
  · -- Filter predicate: shapeDistEqInfIn E4 E3 x && (activeSteps).all (...) = true.
    -- shapeDistEqInfIn E4 E3 x is exactly shapeDistEqInf (activeRank k) 4 x.
    have hroot : shapeDistEqInf (activeRank k) 4 (shapeEndpointInfOfWord wq) = true :=
      actual_distEq_4_to_shapeDistEqInf_root_large hn hwq hq hred.1
    have hroot_in : shapeDistEqInfIn (shapeEndpointsUpTo (activeRank k) 4)
        (shapeEndpointsUpTo (activeRank k) 3) (shapeEndpointInfOfWord wq) = true := hroot
    rw [Bool.and_eq_true]
    refine ⟨hroot_in, ?_⟩
    -- activeSteps.all (fun s => shapeDistEqInfIn E3 E2 (mul x s.eval)) = true.
    rw [List.all_eq_true]
    intro u hu_mem
    -- u is active.
    have hu_active : ShapeStep.Active (activeRank k) u := active_of_mem_activeSteps hu_mem
    -- Apply neighbour lemma.
    have hnb : shapeDistEqInf (activeRank k) 3
        (ShapeNF.mul (shapeEndpointInfOfWord wq) u.eval) = true :=
      actual_redPred_to_shapeDistEqInf_neighbour_large hn hwq hq hred hu_active
    -- shapeDistEqInfIn E3 E2 = shapeDistEqInf (activeRank k) 3.
    exact hnb

/-! ## Part L — right-multiplicativity mirror for active steps

We mirror `ShapeEnv.interpNF_mul_step_active` to its right form:
`interpNF (mul y (eval s)) = interpNF y * interpNF (eval s)` for `y` of
active support and `s` an active step.  The structure is identical, but the
nonzero z-cross contribution shifts from `A`-steps (left form) to `C`-steps
(right form), since the cross term is `y.a · (eval s).c`. -/

/-- Right-mirror shape cross: for `(eval (Cp i₀)).c = shapeSingle i₀ 1`, the
cross-term sum `Σ_{i:Fin 8} y.a i * shapeSingle i₀ 1 i` collapses to `y.a i₀`. -/
private theorem cross_Cp_collapse_right {i₀ : ShapeLabel} (y : ShapeNF) :
    sumFinInt 8 (fun i => y.a i * shapeSingle i₀ 1 i) = y.a i₀ := by
  have h : (fun i : ShapeLabel => y.a i * shapeSingle i₀ 1 i)
      = singleI i₀ (y.a i₀ * 1) := by
    funext i
    show y.a i * (if i = i₀ then (1 : Int) else 0)
        = if i = i₀ then y.a i₀ * 1 else 0
    by_cases hi : i = i₀
    · subst hi; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hi, if_neg hi]; exact Int.mul_zero _
  rw [h, sumFinInt_singleI]
  exact Int.mul_one _

/-- Right-mirror shape cross: for `(eval (Cm i₀)).c = shapeSingle i₀ (-1)`, the
cross-term sum collapses to `-y.a i₀`. -/
private theorem cross_Cm_collapse_right {i₀ : ShapeLabel} (y : ShapeNF) :
    sumFinInt 8 (fun i => y.a i * shapeSingle i₀ (-1) i) = - y.a i₀ := by
  have h : (fun i : ShapeLabel => y.a i * shapeSingle i₀ (-1) i)
      = singleI i₀ (y.a i₀ * (-1)) := by
    funext i
    show y.a i * (if i = i₀ then (-1 : Int) else 0)
        = if i = i₀ then y.a i₀ * (-1) else 0
    by_cases hi : i = i₀
    · subst hi; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hi, if_neg hi]; exact Int.mul_zero _
  rw [h, sumFinInt_singleI]
  omega

/-- Right-mirror shape cross: for `Ap`/`Am` steps `(eval s).c = 0`, so the
cross-term sum `Σ_i y.a i * 0` vanishes. -/
private theorem cross_zero_collapse_right (y : ShapeNF) :
    sumFinInt 8 (fun i : ShapeLabel => y.a i * (0 : Int)) = 0 := by
  apply sumFinInt_eq_zero
  intro i; exact Int.mul_zero _

/-- Right-mirror H-side cross: `Σ_j x.a j * (H.C j₀).c j` collapses to `x.a j₀`. -/
private theorem H_cross_C_right {k : Nat} (j₀ : Fin k) (x : H k) :
    sumFinInt k (fun j => x.a j * (H.C j₀).c j) = x.a j₀ := by
  have h : (fun j : Fin k => x.a j * (H.C j₀).c j) = singleI j₀ (x.a j₀ * 1) := by
    funext j
    show x.a j * (if j = j₀ then (1 : Int) else 0)
        = if j = j₀ then x.a j₀ * 1 else 0
    by_cases hj : j = j₀
    · subst hj; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hj, if_neg hj]; exact Int.mul_zero _
  rw [h, sumFinInt_singleI]; exact Int.mul_one _

/-- Right-mirror H-side cross: `Σ_j x.a j * (H.inv (H.C j₀)).c j` collapses to
`-x.a j₀`. -/
private theorem H_cross_Cm_right {k : Nat} (j₀ : Fin k) (x : H k) :
    sumFinInt k (fun j => x.a j * (H.inv (H.C j₀)).c j) = - x.a j₀ := by
  have h : (fun j : Fin k => x.a j * (H.inv (H.C j₀)).c j)
      = singleI j₀ (x.a j₀ * (-1)) := by
    funext j
    show x.a j * (-(if j = j₀ then (1 : Int) else 0))
        = if j = j₀ then x.a j₀ * (-1) else 0
    by_cases hj : j = j₀
    · subst hj; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hj, if_neg hj]; show x.a j * (-(0 : Int)) = 0; omega
  rw [h, sumFinInt_singleI]; omega

/-- Right-mirror H-side cross: `Σ_j x.a j * (H.A j₀).c j = 0` since
`(H.A j₀).c = 0`. -/
private theorem H_cross_A_right {k : Nat} (j₀ : Fin k) (x : H k) :
    sumFinInt k (fun j => x.a j * (H.A j₀).c j) = 0 := by
  apply sumFinInt_eq_zero
  intro j
  show x.a j * (0 : Int) = 0
  exact Int.mul_zero _

/-- Right-mirror H-side cross: `Σ_j x.a j * (H.inv (H.A j₀)).c j = 0` since
`(H.inv (H.A j₀)).c = -0 = 0`. -/
private theorem H_cross_Am_right {k : Nat} (j₀ : Fin k) (x : H k) :
    sumFinInt k (fun j => x.a j * (H.inv (H.A j₀)).c j) = 0 := by
  apply sumFinInt_eq_zero
  intro j
  show x.a j * (-(0 : Int)) = 0
  omega

/-- **Step×active multiplicativity — right form.**  Mirror of
`ShapeEnv.interpNF_mul_step_active`.  When `s` is an active shape step and
`y` is an active-supported shape NF, `interpNF env (mul y s.eval)` equals the
H-product `interpNF env y * interpNF env s.eval`.

The structure is identical to the left form; the nonzero z-cross contribution
shifts from `A`-steps to `C`-steps because the cross term is now
`y.a · (eval s).c`. -/
theorem ShapeEnv.interpNF_mul_step_active_right {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {y : ShapeNF} (hy : y.activeSupport m)
    {s : ShapeStep} (hs : ShapeStep.Active m s) :
    env.interpNF (ShapeNF.mul y (ShapeStep.eval s))
      = env.interpNF y * env.interpNF (ShapeStep.eval s) := by
  apply H.ext
  · -- a-coord: unconditional multiplicativity.
    funext j
    show (env.interpNF (ShapeNF.mul y (ShapeStep.eval s))).a j
        = (env.interpNF y).a j + (env.interpNF (ShapeStep.eval s)).a j
    exact env.interpNF_mul_a _ _ j
  · -- c-coord: unconditional multiplicativity.
    funext j
    show (env.interpNF (ShapeNF.mul y (ShapeStep.eval s))).c j
        = (env.interpNF y).c j + (env.interpNF (ShapeStep.eval s)).c j
    exact env.interpNF_mul_c _ _ j
  · -- z-coord: case on s.
    -- LHS z = (mul y s.eval).z = y.z + (s.eval).z + Σ_{i:Fin 8} y.a i * (s.eval).c i.
    --       = y.z + 0 + cross_term.
    -- RHS z = (interpNF y).z + (interpNF s.eval).z + Σ_{j:Fin k} (interpNF y).a j * (interpNF s.eval).c j.
    --       = y.z + 0 + H-cross-term.
    show y.z + (ShapeStep.eval s).z
          + (List.finRange 8).foldr (fun i acc => y.a i * (ShapeStep.eval s).c i + acc) 0
        = (env.interpNF y).z + (env.interpNF (ShapeStep.eval s)).z
          + sumFinInt k (fun j => (env.interpNF y).a j * (env.interpNF (ShapeStep.eval s)).c j)
    have hsz : (env.interpNF (ShapeStep.eval s)).z = 0 := by
      cases s with
      | Ap _ => rfl
      | Am _ => rfl
      | Cp _ => rfl
      | Cm _ => rfl
    have hyz : (env.interpNF y).z = y.z := rfl
    rw [hyz, hsz, shapeFoldr_eq_sumFinInt]
    have hsevalz : (ShapeStep.eval s).z = 0 := by
      cases s with
      | Ap _ => rfl
      | Am _ => rfl
      | Cp _ => rfl
      | Cm _ => rfl
    rw [hsevalz]
    -- Reduce the goal to: shape-cross = H-cross.
    cases s with
    | Ap i₀ =>
      -- (eval (Ap i₀)).c = 0, so both shape and H crosses vanish.
      have h_lhs : sumFinInt 8 (fun i => y.a i * (ShapeStep.eval (ShapeStep.Ap i₀)).c i) = 0 := by
        show sumFinInt 8 (fun i : ShapeLabel => y.a i * (0 : Int)) = 0
        exact cross_zero_collapse_right y
      have h_rhs : sumFinInt k (fun j => (env.interpNF y).a j
                                          * (env.interpNF (ShapeStep.eval (ShapeStep.Ap i₀))).c j) = 0 := by
        have h₀ : i₀.val < m := hs
        have hstep : env.interpStep (ShapeStep.Ap i₀) = some (Step.Ap (env.toIndex ⟨i₀.val, h₀⟩)) := by
          show (if h : i₀.val < m then some (Step.Ap (env.toIndex ⟨i₀.val, h⟩)) else none)
              = some (Step.Ap (env.toIndex ⟨i₀.val, h₀⟩))
          rw [dif_pos h₀]
        have hcorr : env.interpNF (ShapeStep.eval (ShapeStep.Ap i₀))
            = H.A (env.toIndex ⟨i₀.val, h₀⟩) := by
          have := env.interpStep_correspondence hstep
          show env.interpNF (ShapeStep.eval (ShapeStep.Ap i₀))
              = H.A (env.toIndex ⟨i₀.val, h₀⟩)
          rw [this]; rfl
        rw [hcorr]
        exact H_cross_A_right (env.toIndex ⟨i₀.val, h₀⟩) (env.interpNF y)
      rw [h_lhs, h_rhs]
    | Am i₀ =>
      have h_lhs : sumFinInt 8 (fun i => y.a i * (ShapeStep.eval (ShapeStep.Am i₀)).c i) = 0 := by
        show sumFinInt 8 (fun i : ShapeLabel => y.a i * (0 : Int)) = 0
        exact cross_zero_collapse_right y
      have h_rhs : sumFinInt k (fun j => (env.interpNF y).a j
                                          * (env.interpNF (ShapeStep.eval (ShapeStep.Am i₀))).c j) = 0 := by
        have h₀ : i₀.val < m := hs
        have hstep : env.interpStep (ShapeStep.Am i₀) = some (Step.Am (env.toIndex ⟨i₀.val, h₀⟩)) := by
          show (if h : i₀.val < m then some (Step.Am (env.toIndex ⟨i₀.val, h⟩)) else none)
              = some (Step.Am (env.toIndex ⟨i₀.val, h₀⟩))
          rw [dif_pos h₀]
        have hcorr : env.interpNF (ShapeStep.eval (ShapeStep.Am i₀))
            = H.inv (H.A (env.toIndex ⟨i₀.val, h₀⟩)) := by
          have := env.interpStep_correspondence hstep
          show env.interpNF (ShapeStep.eval (ShapeStep.Am i₀))
              = H.inv (H.A (env.toIndex ⟨i₀.val, h₀⟩))
          rw [this]; rfl
        rw [hcorr]
        exact H_cross_Am_right (env.toIndex ⟨i₀.val, h₀⟩) (env.interpNF y)
      rw [h_lhs, h_rhs]
    | Cp i₀ =>
      have h₀ : i₀.val < m := hs
      -- shape-cross = sumFinInt 8 (y.a · shapeSingle i₀ 1) = y.a i₀.
      have h_lhs : sumFinInt 8 (fun i => y.a i * (ShapeStep.eval (ShapeStep.Cp i₀)).c i)
          = y.a i₀ := by
        show sumFinInt 8 (fun i => y.a i * shapeSingle i₀ 1 i) = y.a i₀
        exact cross_Cp_collapse_right y
      have h_rhs : sumFinInt k (fun j => (env.interpNF y).a j
                                          * (env.interpNF (ShapeStep.eval (ShapeStep.Cp i₀))).c j)
          = y.a i₀ := by
        have hstep : env.interpStep (ShapeStep.Cp i₀) = some (Step.Cp (env.toIndex ⟨i₀.val, h₀⟩)) := by
          show (if h : i₀.val < m then some (Step.Cp (env.toIndex ⟨i₀.val, h⟩)) else none)
              = some (Step.Cp (env.toIndex ⟨i₀.val, h₀⟩))
          rw [dif_pos h₀]
        have hcorr : env.interpNF (ShapeStep.eval (ShapeStep.Cp i₀))
            = H.C (env.toIndex ⟨i₀.val, h₀⟩) := by
          have := env.interpStep_correspondence hstep
          show env.interpNF (ShapeStep.eval (ShapeStep.Cp i₀))
              = H.C (env.toIndex ⟨i₀.val, h₀⟩)
          rw [this]; rfl
        rw [hcorr]
        rw [H_cross_C_right (env.toIndex ⟨i₀.val, h₀⟩) (env.interpNF y)]
        exact env.interpNF_active_value_a hy h₀
      rw [h_lhs, h_rhs]
    | Cm i₀ =>
      have h₀ : i₀.val < m := hs
      have h_lhs : sumFinInt 8 (fun i => y.a i * (ShapeStep.eval (ShapeStep.Cm i₀)).c i)
          = - y.a i₀ := by
        show sumFinInt 8 (fun i => y.a i * shapeSingle i₀ (-1) i) = - y.a i₀
        exact cross_Cm_collapse_right y
      have h_rhs : sumFinInt k (fun j => (env.interpNF y).a j
                                          * (env.interpNF (ShapeStep.eval (ShapeStep.Cm i₀))).c j)
          = - y.a i₀ := by
        have hstep : env.interpStep (ShapeStep.Cm i₀) = some (Step.Cm (env.toIndex ⟨i₀.val, h₀⟩)) := by
          show (if h : i₀.val < m then some (Step.Cm (env.toIndex ⟨i₀.val, h⟩)) else none)
              = some (Step.Cm (env.toIndex ⟨i₀.val, h₀⟩))
          rw [dif_pos h₀]
        have hcorr : env.interpNF (ShapeStep.eval (ShapeStep.Cm i₀))
            = H.inv (H.C (env.toIndex ⟨i₀.val, h₀⟩)) := by
          have := env.interpStep_correspondence hstep
          show env.interpNF (ShapeStep.eval (ShapeStep.Cm i₀))
              = H.inv (H.C (env.toIndex ⟨i₀.val, h₀⟩))
          rw [this]; rfl
        rw [hcorr]
        rw [H_cross_Cm_right (env.toIndex ⟨i₀.val, h₀⟩) (env.interpNF y)]
        have := env.interpNF_active_value_a hy h₀
        rw [this]
      rw [h_lhs, h_rhs]

/-! ## Packet 7c5d-2c: actual `redPred` ⇒ shape red candidate membership (MOD)

Mirrors `actual_redPred_to_shapeRed_inf_large` for the mod variant.  No `17 ≤ n`
hypothesis is needed: all mod transfer lemmas (7c5d-1) are unconditional in `n`,
and the mod neighbour identity uses `reduceMod_relabel` (7c5d-1) + `canon_relabel`
(7c4c) + the right-mul lemma (7c5d-2b) to relate `((mul A t.eval).reduceMod n).canon`
swaps. -/

/-! ### Reduce/interpNF/reduceMod invariance corollary -/

/-- **Corollary**: `reduce (env.interpNF x) = reduce (env.interpNF (x.reduceMod n))`.

Direct from `lift_reduce_interpNF_eq_interpNF_reduceMod` (applying `reduce` to both
sides and using `reduce_lift`). -/
theorem reduce_interpNF_eq_reduce_interpNF_reduceMod {k m n : Nat} [NeZero k] [NeZero n]
    (env : ShapeEnv k m) {x : ShapeNF} (hx : x.activeSupport m) :
    reduce k n (env.interpNF x) = reduce k n (env.interpNF (x.reduceMod n)) := by
  have h : lift (reduce k n (env.interpNF x)) = env.interpNF (x.reduceMod n) :=
    lift_reduce_interpNF_eq_interpNF_reduceMod env hx
  -- Apply reduce k n to both sides.
  have h' : reduce k n (lift (reduce k n (env.interpNF x)))
      = reduce k n (env.interpNF (x.reduceMod n)) := by rw [h]
  -- LHS = reduce k n (env.interpNF x) by reduce_lift.
  rw [reduce_lift] at h'
  exact h'

/-! ### Swap helper: `((mul A t.eval).reduceMod n).canon` is invariant under
`A ↔ A.reduceMod n` on the left arg of `mul`.

This is the key application of the right-mul lemma (7c5d-2b).  The cross term
inside `mul A t.eval` is `A.a · t.eval.c`, so under outer reduceMod-canon the
left arg can be replaced by its reduceMod-projection without changing the result.

Proof: `canon_reduceMod_eq_of_reduce_interpNF_eq` applied with the same env on
both sides, using `interpNF_mul_step_active_right` to factor each interpNF as
a product, then `reduce_mul` to push reduce inside the product, then the
reduce/interpNF/reduceMod invariance corollary on the `A` factor. -/
theorem swap_reduceMod_left_arg_canon {k m n : Nat} [NeZero k] [NeZero n]
    (env : ShapeEnv k m) {A : ShapeNF} (hA : A.activeSupport m)
    {t : ShapeStep} (ht : ShapeStep.Active m t) :
    ((ShapeNF.mul A t.eval).reduceMod n).canon
      = ((ShapeNF.mul (A.reduceMod n) t.eval).reduceMod n).canon := by
  -- Active-support of both muls.
  have ht_eval : t.eval.activeSupport m := ShapeStep.eval_activeSupport ht
  have hA_red : (A.reduceMod n).activeSupport m := ShapeNF.activeSupport_reduceMod hA
  have hmul_LHS : (ShapeNF.mul A t.eval).activeSupport m :=
    ShapeNF.activeSupport_mul hA ht_eval
  have hmul_RHS : (ShapeNF.mul (A.reduceMod n) t.eval).activeSupport m :=
    ShapeNF.activeSupport_mul hA_red ht_eval
  -- Apply canon_reduceMod_eq_of_reduce_interpNF_eq with both envs = env.
  apply ShapeNF.canon_reduceMod_eq_of_reduce_interpNF_eq env env hmul_LHS hmul_RHS
  -- Goal: reduce k n (env.interpNF (mul A t.eval))
  --     = reduce k n (env.interpNF (mul (A.reduceMod n) t.eval))
  -- Apply right-mul to both interpNFs.
  rw [env.interpNF_mul_step_active_right hA ht,
      env.interpNF_mul_step_active_right hA_red ht]
  -- Goal: reduce k n (env.interpNF A * env.interpNF t.eval)
  --     = reduce k n (env.interpNF (A.reduceMod n) * env.interpNF t.eval)
  rw [reduce_mul, reduce_mul]
  -- Goal: reduce (env.interpNF A) * reduce (env.interpNF t.eval)
  --     = reduce (env.interpNF (A.reduceMod n)) * reduce (env.interpNF t.eval)
  -- Cancel via reduce_interpNF_eq_reduce_interpNF_reduceMod on the A factor.
  rw [reduce_interpNF_eq_reduce_interpNF_reduceMod env hA]

/-! ### Mod neighbour identity (using σ canon-realising `(eval sw_wq).reduceMod n`) -/

/-- Mod analogue of `shapeEndpointInf_append_canon_eq_mul_x_u`.  For an
active-preserving σ_mod realising `relabel σ_mod ((eval sw_wq).reduceMod n) = x`
(where `x = shapeEndpointModOfWord n wq = ((eval sw_wq).reduceMod n).canon`) and an
active step `u`, there exists `s_actual : Step k` such that
`((shapeEndpointModOfWord n (wq ++ [s_actual])).reduceMod n).canon`
equals `((mul x u.eval).reduceMod n).canon`.

The proof:
1. Constructs `t := u.mapLabel σ_mod`, gets `s_actual := env_wq.interpStep t`.
2. Encodes `wq ++ [s_actual]` to `sw_app, data_app`.
3. Uses `canon_reduceMod_eq_of_reduce_interpNF_eq` on `(eval sw_app)` at env_app
   and `mul (eval sw_wq) t.eval` at env_wq (both reduce-interp to
   `evalWord k n (wq ++ [s_actual])`), giving:
     `((eval sw_app).reduceMod n).canon = ((mul (eval sw_wq) t.eval).reduceMod n).canon`.
4. Bridges `((mul x u.eval).reduceMod n).canon` to
   `((mul ((eval sw_wq).reduceMod n) t.eval).reduceMod n).canon` via σ_mod-relabel
   on both args (`relabel_mul` + `reduceMod_relabel` + `canon_relabel`).
5. Applies `swap_reduceMod_left_arg_canon` to swap `(eval sw_wq).reduceMod n` ↔
   `eval sw_wq` on the left arg, landing at `((mul (eval sw_wq) t.eval).reduceMod n).canon`.
6. Combines with step 3 and the `canon_canon`/`canon_reduceMod_canon` cleanup. -/
theorem shapeEndpointMod_append_canon_eq_mul_x_u
    {k : Nat} [NeZero k] (n : Nat) [NeZero n]
    {wq : Word k} (hwq : wq.length ≤ 4)
    {sw_wq : ShapeWord} {data_wq : EnvData k}
    (hcount_wq : data_wq.count ≤ activeRank k)
    (henc_wq : encodeWord wq = some (sw_wq, data_wq))
    (hactive_wq : ShapeWord.Active (activeRank k) sw_wq)
    {σ_mod : ShapeLabel → ShapeLabel}
    (hσ_inj : Function.Injective σ_mod) (hσ_surj : Function.Surjective σ_mod)
    (hσ_act : ∀ i : ShapeLabel, i.val < activeRank k → (σ_mod i).val < activeRank k)
    (hσ_eq : ShapeNF.relabel σ_mod ((ShapeWord.eval sw_wq).reduceMod n)
        = shapeEndpointModOfWord n wq)
    {u : ShapeStep} (hu : ShapeStep.Active (activeRank k) u) :
    ∃ s_actual : Step k,
      ((shapeEndpointModOfWord n (wq ++ [s_actual])).reduceMod n).canon
        = ((ShapeNF.mul (shapeEndpointModOfWord n wq) u.eval).reduceMod n).canon := by
  -- SETUP.
  let env_wq : ShapeEnv k (activeRank k) := data_wq.toShapeEnv hcount_wq
  let t : ShapeStep := u.mapLabel σ_mod
  have ht_active : ShapeStep.Active (activeRank k) t :=
    ShapeStep.Active.mapLabel hσ_act hu
  obtain ⟨s_actual, hs_actual⟩ := env_wq.interpStep_some_of_active ht_active
  refine ⟨s_actual, ?_⟩
  -- ENCODE wq ++ [s_actual].
  have hwq_app_len : (wq ++ [s_actual]).length ≤ 8 := by
    rw [List.length_append, List.length_singleton]; omega
  obtain ⟨sw_app, data_app, hcount_app, henc_app, _hlen_app, hactive_app,
          _hinterpWord_app, hinterpNF_app⟩ :=
    encodeWord_eval_correspondence (wq ++ [s_actual]) hwq_app_len
  let env_app : ShapeEnv k (activeRank k) := data_app.toShapeEnv hcount_app
  -- Rewrite LHS: shapeEndpointModOfWord n (wq ++ [s_actual]) = ((eval sw_app).reduceMod n).canon.
  rw [shapeEndpointModOfWord_eq henc_app]
  -- Goal: ((((eval sw_app).reduceMod n).canon).reduceMod n).canon
  --     = ((mul (shapeEndpointModOfWord n wq) u.eval).reduceMod n).canon
  -- Apply canon_reduceMod_canon with x := (eval sw_app).reduceMod n to absorb the
  -- inner canon, then reduceMod_idempotent.
  rw [canon_reduceMod_canon]
  -- Goal: (((eval sw_app).reduceMod n).reduceMod n).canon
  --     = ((mul (shapeEndpointModOfWord n wq) u.eval).reduceMod n).canon
  rw [ShapeNF.reduceMod_idempotent (Nat.pos_of_ne_zero (NeZero.ne n))]
  -- Goal: ((eval sw_app).reduceMod n).canon
  --     = ((mul (shapeEndpointModOfWord n wq) u.eval).reduceMod n).canon
  -- STEP A: bridge LHS to ((mul (eval sw_wq) t.eval).reduceMod n).canon via
  -- canon_reduceMod_eq_of_reduce_interpNF_eq.
  have hsw_t_active : ShapeWord.Active (activeRank k) (sw_wq ++ [t]) := by
    intro s' hs'
    rcases List.mem_append.mp hs' with hh | hh
    · exact hactive_wq s' hh
    · rw [List.mem_singleton] at hh
      subst hh
      exact ht_active
  have hinterpWord_wq : env_wq.interpWord sw_wq = some wq :=
    interpWord_encodeWord henc_wq hcount_wq
  have hinterpWord_app_sw_t : env_wq.interpWord (sw_wq ++ [t]) = some (wq ++ [s_actual]) :=
    env_wq.interpWord_append_singleton hinterpWord_wq hs_actual
  have hinterpNF_sw_t : env_wq.interpNF (ShapeWord.eval (sw_wq ++ [t]))
      = H.evalWord (wq ++ [s_actual]) :=
    env_wq.interpWord_evalCorrespondence hsw_t_active hinterpWord_app_sw_t
  have heval_sw_t : ShapeWord.eval (sw_wq ++ [t])
      = ShapeNF.mul (ShapeWord.eval sw_wq) t.eval := by
    rw [ShapeWord.eval_append]
    show ShapeNF.mul (ShapeWord.eval sw_wq)
            (ShapeNF.mul t.eval ShapeNF.one)
          = ShapeNF.mul (ShapeWord.eval sw_wq) t.eval
    rw [ShapeNF.mul_one]
  have hinterpNF_mul : env_wq.interpNF (ShapeNF.mul (ShapeWord.eval sw_wq) t.eval)
      = H.evalWord (wq ++ [s_actual]) := by
    rw [← heval_sw_t]; exact hinterpNF_sw_t
  -- Active-supports.
  have hactive_eval_sw_wq : (ShapeWord.eval sw_wq).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive_wq
  have hactive_t_eval : t.eval.activeSupport (activeRank k) :=
    ShapeStep.eval_activeSupport ht_active
  have hactive_mul : (ShapeNF.mul (ShapeWord.eval sw_wq) t.eval).activeSupport (activeRank k) :=
    ShapeNF.activeSupport_mul hactive_eval_sw_wq hactive_t_eval
  have hactive_eval_sw_app : (ShapeWord.eval sw_app).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive_app
  -- reduce of both interpNFs agree (both equal evalWord k n (wq ++ [s_actual])).
  have hreduce_eq : reduce k n (env_app.interpNF (ShapeWord.eval sw_app))
      = reduce k n (env_wq.interpNF (ShapeNF.mul (ShapeWord.eval sw_wq) t.eval)) := by
    rw [hinterpNF_app, hinterpNF_mul]
  -- canon-mod-equality from canon_reduceMod_eq_of_reduce_interpNF_eq.
  have hcanon_mod_app_eq :
      ((ShapeWord.eval sw_app).reduceMod n).canon
        = ((ShapeNF.mul (ShapeWord.eval sw_wq) t.eval).reduceMod n).canon :=
    ShapeNF.canon_reduceMod_eq_of_reduce_interpNF_eq env_app env_wq
      hactive_eval_sw_app hactive_mul hreduce_eq
  rw [hcanon_mod_app_eq]
  -- STEP B: bridge ((mul (eval sw_wq) t.eval).reduceMod n).canon
  --       = ((mul x u.eval).reduceMod n).canon
  -- via σ_mod-relabel on both args + relabel_mul + reduceMod_relabel + canon_relabel,
  -- plus swap_reduceMod_left_arg_canon to handle the canon-of-reduceMod swap on the
  -- left arg.
  symm
  -- Goal: ((mul (shapeEndpointModOfWord n wq) u.eval).reduceMod n).canon
  --     = ((mul (eval sw_wq) t.eval).reduceMod n).canon
  -- u.eval = relabel σ_mod t.eval.
  have hu_eval_eq : u.eval = ShapeNF.relabel σ_mod t.eval :=
    (ShapeStep.relabel_mapLabel_eval hσ_inj hσ_surj u).symm
  -- mul (shapeEndpointModOfWord n wq) u.eval
  --   = mul (relabel σ_mod ((eval sw_wq).reduceMod n)) (relabel σ_mod t.eval)   [hσ_eq + hu_eval_eq]
  --   = relabel σ_mod (mul ((eval sw_wq).reduceMod n) t.eval)                   [relabel_mul symm]
  have hmul_relabel :
      ShapeNF.mul (shapeEndpointModOfWord n wq) u.eval
        = ShapeNF.relabel σ_mod (ShapeNF.mul ((ShapeWord.eval sw_wq).reduceMod n) t.eval) := by
    rw [← hσ_eq, hu_eval_eq]
    exact (ShapeNF.relabel_mul hσ_inj hσ_surj _ _).symm
  rw [hmul_relabel]
  -- Goal: ((relabel σ_mod (mul ((eval sw_wq).reduceMod n) t.eval)).reduceMod n).canon
  --     = ((mul (eval sw_wq) t.eval).reduceMod n).canon
  -- Commute reduceMod past relabel: (relabel σ X).reduceMod n = relabel σ (X.reduceMod n).
  rw [ShapeNF.reduceMod_relabel n hσ_inj hσ_surj]
  -- Goal: (relabel σ_mod ((mul ((eval sw_wq).reduceMod n) t.eval).reduceMod n)).canon
  --     = ((mul (eval sw_wq) t.eval).reduceMod n).canon
  rw [ShapeNF.canon_relabel σ_mod hσ_inj hσ_surj _]
  -- Goal: ((mul ((eval sw_wq).reduceMod n) t.eval).reduceMod n).canon
  --     = ((mul (eval sw_wq) t.eval).reduceMod n).canon
  -- Apply swap_reduceMod_left_arg_canon symm.
  exact (swap_reduceMod_left_arg_canon env_wq hactive_eval_sw_wq ht_active).symm

/-! ### Per-step mod distEq neighbour lemma -/

/-- **Mod neighbour-step (unconditional in `n`).**  For every active shape step
`u`, `shapeDistEqMod (activeRank k) n 3 (mul x u.eval) = true`, where
`x := shapeEndpointModOfWord n wq`.  Derived by manufacturing `s_actual` via
`shapeEndpointMod_append_canon_eq_mul_x_u`, then applying `hred.2 s_actual` and
the forward mod distEq transfer at `wq ++ [s_actual]`. -/
theorem actual_redPred_to_shapeDistEqMod_neighbour
    {k n : Nat} [NeZero k] [NeZero n]
    {wq : Word k} {q : X k n}
    (hwq : wq.length ≤ 4) (hq : q = evalWord k n wq)
    (hred : redPred k n 1 q)
    {u : ShapeStep} (hu : ShapeStep.Active (activeRank k) u) :
    shapeDistEqMod (activeRank k) n 3
        (ShapeNF.mul (shapeEndpointModOfWord n wq) u.eval) = true := by
  -- Encoding data for wq.
  have hwq8 : wq.length ≤ 8 := by omega
  obtain ⟨sw_wq, data_wq, hcount_wq, henc_wq, _hlen_wq, hactive_wq,
          _hinterpWord_wq, _hinterpNF_wq⟩ :=
    encodeWord_eval_correspondence wq hwq8
  -- Get σ_mod canon-realising (eval sw_wq).reduceMod n.
  have hak_le_8 : activeRank k ≤ 8 := Nat.min_le_right _ _
  have hactive_eval_sw_wq : (ShapeWord.eval sw_wq).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive_wq
  have hactive_eval_sw_wq_reduceMod :
      ((ShapeWord.eval sw_wq).reduceMod n).activeSupport (activeRank k) :=
    ShapeNF.activeSupport_reduceMod hactive_eval_sw_wq
  -- shapeEndpointModOfWord n wq = ((eval sw_wq).reduceMod n).canon.
  have hsep_mod_wq : shapeEndpointModOfWord n wq = ((ShapeWord.eval sw_wq).reduceMod n).canon :=
    shapeEndpointModOfWord_eq henc_wq
  have hcanon_sep_mod_wq :
      ((ShapeWord.eval sw_wq).reduceMod n).canon.canon
        = ((ShapeWord.eval sw_wq).reduceMod n).canon := ShapeNF.canon_canon _
  have hy_canon_mod_wq :
      ((ShapeWord.eval sw_wq).reduceMod n).canon
        = ((ShapeWord.eval sw_wq).reduceMod n).canon := rfl
  obtain ⟨σ_mod, hσ_inj, hσ_surj, hσ_act, hσ_eq_raw⟩ :=
    ShapeNF.exists_relabel_eq_of_canon_eq hactive_eval_sw_wq_reduceMod hak_le_8
      hcanon_sep_mod_wq hy_canon_mod_wq
  -- Convert hσ_eq_raw to the form needed by shapeEndpointMod_append_canon_eq_mul_x_u.
  have hσ_eq : ShapeNF.relabel σ_mod ((ShapeWord.eval sw_wq).reduceMod n)
      = shapeEndpointModOfWord n wq := by
    rw [hσ_eq_raw, hsep_mod_wq]
  -- Use the neighbour helper.
  obtain ⟨s_actual, hcanon_eq⟩ :=
    shapeEndpointMod_append_canon_eq_mul_x_u n hwq hcount_wq henc_wq hactive_wq
      hσ_inj hσ_surj hσ_act hσ_eq hu
  -- Apply hred.2 s_actual : distEq 3 (q * evalStep s_actual).
  have hred3 : distEq k n 1 3 (q * evalStep s_actual) := hred.2 s_actual
  have hev_app : evalWord k n (wq ++ [s_actual]) = q * evalStep s_actual := by
    rw [evalWord_append_singleton]; rw [hq]
  have hq' : q * evalStep s_actual = evalWord k n (wq ++ [s_actual]) := hev_app.symm
  -- Forward mod distEq transfer at wq ++ [s_actual], r := 3.
  have hwq_app8 : (wq ++ [s_actual]).length ≤ 8 := by
    rw [List.length_append, List.length_singleton]; omega
  have hshape3 : shapeDistEqMod (activeRank k) n 3
      (shapeEndpointModOfWord n (wq ++ [s_actual])) = true :=
    actual_distEq_to_shapeDistEq_mod (by omega) hwq_app8 hq' hred3
  -- Translate to (mul x u.eval) via canon-invariance.
  exact (shapeDistEqMod_reduceMod_canon_invariant hcanon_eq) ▸ hshape3

/-! ### MAIN MOD TARGET -/

/-- **Target mod (unconditional in `n`).** From the actual `redPred` on
`q = evalWord k n wq` (with `wq.length ≤ 4`), the mod shape endpoint of `wq`
is a member of `shapeRedCandidatesMod (activeRank k) n`. -/
theorem actual_redPred_to_shapeRed_mod
    {k n : Nat} [NeZero k] [NeZero n] {wq : Word k} {q : X k n}
    (hwq : wq.length ≤ 4) (hq : q = evalWord k n wq) (hred : redPred k n 1 q) :
    (shapeRedCandidatesMod (activeRank k) n).contains
        (shapeEndpointModOfWord n wq) = true := by
  rw [ShapeNF.contains_eq_true_iff_mem]
  -- shapeRedCandidatesMod m n = shapeRedCandidatesModFromCover m n
  --   (shapeEndpointsUpTo m 4) (shapeEndpointsUpTo m 3) (shapeEndpointsUpTo m 2).
  unfold shapeRedCandidatesMod shapeRedCandidatesModFromCover
  -- The candidate list filters M4 := E4.map (reduceMod n).canon by the conjunction
  -- shapeDistEqModIn M4 M3 n x && all active steps s, shapeDistEqModIn M3 M2 n (mul x s.eval).
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · -- Show shapeEndpointModOfWord n wq ∈ E4.map (reduceMod n).canon
    -- This is exactly shapeEndpointsUpToMod m n 4 (by definition).
    have hr4 : (4 : Nat) ≤ 8 := by omega
    have hmem : shapeEndpointModOfWord n wq
        ∈ shapeEndpointsUpToMod (activeRank k) n 4 :=
      shapeEndpointMod_mem_endpoints hwq hr4
    -- shapeEndpointsUpToMod m n 4 = (shapeEndpointsUpTo m 4).map (reduceMod n).canon
    -- = M4 in the FromCover def.
    exact hmem
  · rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · -- shapeDistEqModIn M4 M3 n x = shapeDistEqMod m n 4 x = true.
      have hroot : shapeDistEqMod (activeRank k) n 4 (shapeEndpointModOfWord n wq) = true :=
        actual_distEq_4_to_shapeDistEqMod_root hwq hq hred.1
      -- shapeDistEqMod m n r x = shapeDistEqModIn (shapeEndpointsUpToMod m n r)
      --   (shapeEndpointsUpToMod m n (r-1)) n x.  By def both sides are the same.
      -- And shapeEndpointsUpToMod m n 4 = (E4).map (reduceMod n).canon = M4.
      -- Similarly for r - 1 = 3.
      exact hroot
    · -- activeSteps.all (fun s => shapeDistEqModIn M3 M2 n (mul x s.eval)) = true.
      rw [List.all_eq_true]
      intro u hu_mem
      have hu_active : ShapeStep.Active (activeRank k) u := active_of_mem_activeSteps hu_mem
      have hnb : shapeDistEqMod (activeRank k) n 3
          (ShapeNF.mul (shapeEndpointModOfWord n wq) u.eval) = true :=
        actual_redPred_to_shapeDistEqMod_neighbour hwq hq hred hu_active
      -- shapeDistEqModIn M3 M2 n (mul x u.eval) = shapeDistEqMod m n 3 (mul x u.eval).
      exact hnb

end Extraspecial
