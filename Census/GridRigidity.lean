/-
# Census.GridRigidity — rigidity of skew grids (P5 stages F–G)

Implements the G1-APPROVED P5 design (consult `20260611-p5-torus-g1-*`):
`SignedPerm` (the 8 monomial plane maps) with its `Step` action and
plane matrices, and THE RIGIDITY INDUCTION — every rooted black-graph
automorphism of a wrap-free skew grid is a signed permutation:

    grid_rigidity : ∃ σ, ∀ w,
      φ (evalWordC w) = reduceC (gridOf P) (sigmaH σ (evalWordH w))

via the single strong induction over word length (G1 finding 1) with
the opposite-step and diagonal-fill rules; the word-level form is the
primary statement (G1 finding 2).
-/

import Census.Grid

namespace Census

open Heisenberg

namespace QC

/-! ### Step inverse facts -/

theorem step_inv_inv (s : Step) : s.inv.inv = s := by
  cases s <;> rfl

theorem step_inv_ne (s : Step) : s.inv ≠ s := by
  cases s <;> simp [Step.inv]

/-! ### The grid is abelian -/

/-- Grid reductions ignore the central coordinate, so the grid
quotient is abelian. -/
theorem grid_mul_comm (P : Shape) (x y : QC (gridOf P)) :
    x * y = y * x := by
  rw [mul_def, mul_def]
  apply gridReduce_eq_of_plane
  · show (liftC x).i + (liftC y).i = (liftC y).i + (liftC x).i
    omega
  · show (liftC x).j + (liftC y).j = (liftC y).j + (liftC x).j
    omega

theorem grid_step_comm (P : Shape) (v : QC (gridOf P)) (a b : Step) :
    v * evalStepC (gridOf P) a * evalStepC (gridOf P) b
      = v * evalStepC (gridOf P) b * evalStepC (gridOf P) a := by
  rw [mul_assoc', mul_assoc',
    grid_mul_comm P (evalStepC (gridOf P) a) (evalStepC (gridOf P) b)]

/-- Pair evaluation as a product. -/
theorem evalWordC_pair (P : Shape) (a b : Step) :
    evalWordC P [a, b] = evalStepC P a * evalStepC P b := by
  show evalStepC P a * (evalStepC P b * 1) = _
  rw [mul_one']

/-- The diagonal is not the basepoint (wrap-free). -/
theorem grid_diag_ne_one (P : Shape) (h5 : plane5 P) {a b : Step}
    (hb : b ≠ a.inv) :
    evalWordC (gridOf P) [a, b] ≠ 1 := by
  intro h
  have h' : evalWordC (gridOf P) [a, b] = evalWordC (gridOf P) [] := h
  have hp := (gridEq_iff_plane P h5 (by show 2 + 0 ≤ 4; omega)).mp h'
  have hp1 := hp.1
  have hp2 := hp.2
  rw [evalWordH_pair_i, evalWordH_nil_i] at hp1
  rw [evalWordH_pair_j, evalWordH_nil_j] at hp2
  cases a <;> cases b <;>
    simp [stepVecI, stepVecJ, Step.inv] at hp1 hp2 hb

/-! ### SignedPerm -/

/-- The eight signed plane permutations. -/
inductive SignedPerm where
  | id | negI | negJ | negBoth | swap | swapNegI | swapNegJ | swapNegBoth
deriving DecidableEq, Repr

namespace SignedPerm

/-- Action on directed steps. -/
def act : SignedPerm → Step → Step
  | .id, s => s
  | .negI, .Ap => .Am
  | .negI, .Am => .Ap
  | .negI, .Cp => .Cp
  | .negI, .Cm => .Cm
  | .negJ, .Ap => .Ap
  | .negJ, .Am => .Am
  | .negJ, .Cp => .Cm
  | .negJ, .Cm => .Cp
  | .negBoth, .Ap => .Am
  | .negBoth, .Am => .Ap
  | .negBoth, .Cp => .Cm
  | .negBoth, .Cm => .Cp
  | .swap, .Ap => .Cp
  | .swap, .Am => .Cm
  | .swap, .Cp => .Ap
  | .swap, .Cm => .Am
  | .swapNegI, .Ap => .Cp
  | .swapNegI, .Am => .Cm
  | .swapNegI, .Cp => .Am
  | .swapNegI, .Cm => .Ap
  | .swapNegJ, .Ap => .Cm
  | .swapNegJ, .Am => .Cp
  | .swapNegJ, .Cp => .Ap
  | .swapNegJ, .Cm => .Am
  | .swapNegBoth, .Ap => .Cm
  | .swapNegBoth, .Am => .Cp
  | .swapNegBoth, .Cp => .Am
  | .swapNegBoth, .Cm => .Ap

theorem act_inv (σ : SignedPerm) (s : Step) :
    σ.act s.inv = (σ.act s).inv := by
  cases σ <;> cases s <;> rfl

theorem act_injective (σ : SignedPerm) {s t : Step}
    (h : σ.act s = σ.act t) : s = t := by
  cases σ <;> cases s <;> cases t <;> simp [SignedPerm.act] at h ⊢

/-- Word action. -/
def mapWord (σ : SignedPerm) (w : Word) : Word := w.map σ.act

end SignedPerm

/-- The plane matrix of a signed permutation, applied to `H`
(central coordinate dropped — the grid ignores it). -/
def sigmaH : SignedPerm → H → H
  | .id, x => ⟨x.i, x.j, 0⟩
  | .negI, x => ⟨-x.i, x.j, 0⟩
  | .negJ, x => ⟨x.i, -x.j, 0⟩
  | .negBoth, x => ⟨-x.i, -x.j, 0⟩
  | .swap, x => ⟨x.j, x.i, 0⟩
  | .swapNegI, x => ⟨-x.j, x.i, 0⟩
  | .swapNegJ, x => ⟨x.j, -x.i, 0⟩
  | .swapNegBoth, x => ⟨-x.j, -x.i, 0⟩

theorem evalStepH_i (s : Step) : (evalStepH s).i = stepVecI s := by
  cases s <;> rfl

theorem evalStepH_j (s : Step) : (evalStepH s).j = stepVecJ s := by
  cases s <;> rfl

/-- `sigmaH` matches the step action on plane vectors. -/
theorem sigmaH_step_i (σ : SignedPerm) (s : Step) :
    (sigmaH σ (evalStepH s)).i = stepVecI (σ.act s) := by
  cases σ <;> cases s <;> rfl

theorem sigmaH_step_j (σ : SignedPerm) (s : Step) :
    (sigmaH σ (evalStepH s)).j = stepVecJ (σ.act s) := by
  cases σ <;> cases s <;> rfl

/-- Plane linearity of `sigmaH` (`i`-component). -/
theorem sigmaH_mul_i (σ : SignedPerm) (x y : H) :
    (sigmaH σ (x * y)).i = (sigmaH σ x).i + (sigmaH σ y).i := by
  cases σ <;>
    (show _ = _ ; simp only [H.mul_i, H.mul_j, sigmaH]) <;> omega

/-- Plane linearity of `sigmaH` (`j`-component). -/
theorem sigmaH_mul_j (σ : SignedPerm) (x y : H) :
    (sigmaH σ (x * y)).j = (sigmaH σ x).j + (sigmaH σ y).j := by
  cases σ <;>
    (show _ = _ ; simp only [H.mul_i, H.mul_j, sigmaH]) <;> omega

/-- Word-level intertwining (`i`). -/
theorem sigmaH_evalWordH_i (σ : SignedPerm) (w : Word) :
    (sigmaH σ (evalWordH w)).i = (evalWordH (σ.mapWord w)).i := by
  induction w with
  | nil => cases σ <;> rfl
  | cons s w ih =>
    show (sigmaH σ (evalStepH s * evalWordH w)).i
        = (evalWordH (σ.act s :: σ.mapWord w)).i
    rw [sigmaH_mul_i]
    show _ = (evalStepH (σ.act s) * evalWordH (σ.mapWord w)).i
    rw [H.mul_i, sigmaH_step_i, ih, evalStepH_i]

/-- Word-level intertwining (`j`). -/
theorem sigmaH_evalWordH_j (σ : SignedPerm) (w : Word) :
    (sigmaH σ (evalWordH w)).j = (evalWordH (σ.mapWord w)).j := by
  induction w with
  | nil => cases σ <;> rfl
  | cons s w ih =>
    show (sigmaH σ (evalStepH s * evalWordH w)).j
        = (evalWordH (σ.act s :: σ.mapWord w)).j
    rw [sigmaH_mul_j]
    show _ = (evalStepH (σ.act s) * evalWordH (σ.mapWord w)).j
    rw [H.mul_j, sigmaH_step_j, ih, evalStepH_j]

/-! ### The root direction classification -/

/-- An injective, inverse-compatible self-map of the four steps is a
signed permutation. -/
theorem signedPerm_of_table (f : Step → Step)
    (hinj : ∀ s t, f s = f t → s = t)
    (hinv : ∀ s, f s.inv = (f s).inv) :
    ∃ σ : SignedPerm, ∀ s, f s = σ.act s := by
  have hAm : f .Am = (f .Ap).inv := hinv .Ap
  have hCm : f .Cm = (f .Cp).inv := hinv .Cp
  have provide : ∀ (σ : SignedPerm), f .Ap = σ.act .Ap → f .Cp = σ.act .Cp →
      ∀ s, f s = σ.act s := by
    intro σ h1 h2 s
    cases s
    · exact h1
    · rw [hAm, h1, ← SignedPerm.act_inv σ .Ap]
      rfl
    · exact h2
    · rw [hCm, h2, ← SignedPerm.act_inv σ .Cp]
      rfl
  have hd1 : f .Cp ≠ f .Ap := fun h => by
    have := hinj _ _ h; simp at this
  have hd2 : f .Cp ≠ f .Am := fun h => by
    have := hinj _ _ h; simp at this
  rw [hAm] at hd2
  rcases hAp : f .Ap with _ | _ | _ | _ <;> rw [hAp] at hd1 hd2 <;>
    rcases hCp : f .Cp with _ | _ | _ | _ <;> rw [hCp] at hd1 hd2
  -- f Ap = Ap
  · exact absurd rfl hd1
  · exact absurd rfl hd2
  · exact ⟨.id, provide .id hAp hCp⟩
  · exact ⟨.negJ, provide .negJ hAp hCp⟩
  -- f Ap = Am
  · exact absurd rfl hd2
  · exact absurd rfl hd1
  · exact ⟨.negI, provide .negI hAp hCp⟩
  · exact ⟨.negBoth, provide .negBoth hAp hCp⟩
  -- f Ap = Cp
  · exact ⟨.swap, provide .swap hAp hCp⟩
  · exact ⟨.swapNegI, provide .swapNegI hAp hCp⟩
  · exact absurd rfl hd1
  · exact absurd rfl hd2
  -- f Ap = Cm
  · exact ⟨.swapNegJ, provide .swapNegJ hAp hCp⟩
  · exact ⟨.swapNegBoth, provide .swapNegBoth hAp hCp⟩
  · exact absurd rfl hd2
  · exact absurd rfl hd1

/-! ### Root classification of a rooted automorphism -/

/-- The image of a root step under a rooted automorphism is a root
step. -/
theorem root_step_image (P : Shape) (φ : BlackAutC (gridOf P))
    (hroot : φ.toFun 1 = 1) (s : Step) :
    ∃ t : Step, φ.toFun (evalStepC (gridOf P) s) = evalStepC (gridOf P) t := by
  have hadj : blackAdjC (gridOf P) (1 : QC (gridOf P))
      (evalStepC (gridOf P) s) := ⟨s, (one_mul' _).symm⟩
  have hadj' := (φ.map_black _ _).mp hadj
  rw [hroot] at hadj'
  obtain ⟨t, ht⟩ := hadj'
  exact ⟨t, by rw [ht, one_mul']⟩

/-- Pulling a common neighbour of two image points back through the
automorphism. -/
theorem common_nbr_pullback (P : Shape) (φ : BlackAutC (gridOf P))
    {x y w : QC (gridOf P)}
    (h1 : blackAdjC (gridOf P) w (φ.toFun x))
    (h2 : blackAdjC (gridOf P) w (φ.toFun y)) :
    blackAdjC (gridOf P) (φ.invFun w) x ∧ blackAdjC (gridOf P) (φ.invFun w) y := by
  constructor
  · have := (φ.map_black (φ.invFun w) x).mpr (by rw [φ.right_inv]; exact h1)
    exact this
  · have := (φ.map_black (φ.invFun w) y).mpr (by rw [φ.right_inv]; exact h2)
    exact this

/-- The diagonal is a common neighbour of the two step translates. -/
theorem diag_common_nbr (P : Shape) (v : QC (gridOf P)) (a b : Step) :
    blackAdjC (gridOf P) (v * evalStepC (gridOf P) a * evalStepC (gridOf P) b)
        (v * evalStepC (gridOf P) a)
      ∧ blackAdjC (gridOf P) (v * evalStepC (gridOf P) a * evalStepC (gridOf P) b)
        (v * evalStepC (gridOf P) b) := by
  constructor
  · exact ⟨b.inv, (mul_step_inv _ _ _).symm⟩
  · refine ⟨a.inv, ?_⟩
    rw [grid_step_comm P v a b]
    exact (mul_step_inv _ _ _).symm

/-- **Rooted automorphisms act on root directions by a signed
permutation.** -/
theorem root_signedPerm (P : Shape) (h5 : plane5 P)
    (φ : BlackAutC (gridOf P)) (hroot : φ.toFun 1 = 1) :
    ∃ σ : SignedPerm, ∀ s : Step,
      φ.toFun (evalStepC (gridOf P) s) = evalStepC (gridOf P) (σ.act s) := by
  -- choose images
  have himg := fun s => root_step_image P φ hroot s
  -- define f via choice-free extraction: use the four instances
  obtain ⟨fAp, hfAp⟩ := himg .Ap
  obtain ⟨fAm, hfAm⟩ := himg .Am
  obtain ⟨fCp, hfCp⟩ := himg .Cp
  obtain ⟨fCm, hfCm⟩ := himg .Cm
  let f : Step → Step := fun s => match s with
    | .Ap => fAp | .Am => fAm | .Cp => fCp | .Cm => fCm
  have hfval : ∀ s, φ.toFun (evalStepC (gridOf P) s) = evalStepC (gridOf P) (f s) := by
    intro s
    cases s
    · exact hfAp
    · exact hfAm
    · exact hfCp
    · exact hfCm
  have hinj : ∀ s t, f s = f t → s = t := by
    intro s t h
    have h2 : φ.toFun (evalStepC (gridOf P) s) = φ.toFun (evalStepC (gridOf P) t) := by
      rw [hfval s, hfval t, h]
    have h3 := φ.injective h2
    exact if hst : s = t then hst else absurd h3 (grid_step_ne P h5 hst)
  have hinv : ∀ s, f s.inv = (f s).inv := by
    intro s
    -- the images of the opposite pair (S s, S s.inv) have only the
    -- root as common neighbour; if f s.inv ∉ {(f s).inv} a diagonal
    -- would be a second one.
    have huniq : ∀ w, blackAdjC (gridOf P) w (evalStepC (gridOf P) (f s)) →
        blackAdjC (gridOf P) w (evalStepC (gridOf P) (f s.inv)) → w = 1 := by
      intro w hw1 hw2
      rw [← hfval s] at hw1
      rw [← hfval s.inv] at hw2
      obtain ⟨hb1, hb2⟩ := common_nbr_pullback P φ hw1 hw2
      have h0 := grid_opposite_unique P h5 s (φ.invFun w) hb1 hb2
      have : φ.toFun (φ.invFun w) = φ.toFun 1 := by rw [h0]
      rw [φ.right_inv, hroot] at this
      exact this
    -- distinctness: f s.inv ≠ f s
    have hne : f s.inv ≠ f s := by
      intro h
      exact step_inv_ne s (hinj _ _ h)
    -- suppose f s.inv ≠ (f s).inv: build the second common neighbour
    exact if hcase : f s.inv = (f s).inv then hcase else by
      exfalso
      have hD1 : blackAdjC (gridOf P) (evalWordC (gridOf P) [f s, f s.inv])
          (evalStepC (gridOf P) (f s)) := by
        rw [evalWordC_pair]
        exact ⟨(f s.inv).inv,
          (mul_step_inv (gridOf P) (evalStepC (gridOf P) (f s)) (f s.inv)).symm⟩
      have hD2 : blackAdjC (gridOf P) (evalWordC (gridOf P) [f s, f s.inv])
          (evalStepC (gridOf P) (f s.inv)) := by
        rw [evalWordC_pair, grid_mul_comm P (evalStepC (gridOf P) (f s))
          (evalStepC (gridOf P) (f s.inv))]
        exact ⟨(f s).inv,
          (mul_step_inv (gridOf P) (evalStepC (gridOf P) (f s.inv)) (f s)).symm⟩
      exact grid_diag_ne_one P h5 hcase (huniq _ hD1 hD2)
  obtain ⟨σ, hσ⟩ := signedPerm_of_table f hinj hinv
  exact ⟨σ, fun s => by rw [hfval s, hσ s]⟩

/-! ### THE RIGIDITY INDUCTION -/

/-- Left-cancelled distinctness: `v · S a · S b = v` forces `b = a.inv`
(wrap-free). -/
theorem grid_two_step_eq_base (P : Shape) (h5 : plane5 P)
    (v : QC (gridOf P)) {a b : Step}
    (h : v * evalStepC (gridOf P) a * evalStepC (gridOf P) b = v) :
    b = a.inv := by
  have h1 : v * (evalStepC (gridOf P) a * evalStepC (gridOf P) b) = v * 1 := by
    rw [← mul_assoc', h, mul_one']
  have h2 := left_cancel v _ _ h1
  have h3 : evalWordC (gridOf P) [a, b] = evalWordC (gridOf P) [] := by
    rw [evalWordC_pair]
    exact h2
  have hp := (gridEq_iff_plane P h5 (by show 2 + 0 ≤ 4; omega)).mp h3
  have hp1 := hp.1
  have hp2 := hp.2
  rw [evalWordH_pair_i, evalWordH_nil_i] at hp1
  rw [evalWordH_pair_j, evalWordH_nil_j] at hp2
  cases a <;> cases b <;>
    simp [stepVecI, stepVecJ, Step.inv] at hp1 hp2 ⊢

/-- **Additivity** (the single strong induction, G1 finding 1): a
rooted automorphism advances every word endpoint by the signed
permutation, step by step. -/
theorem additivity (P : Shape) (h5 : plane5 P)
    (φ : BlackAutC (gridOf P)) (hroot : φ.toFun 1 = 1)
    (σ : SignedPerm)
    (hσ : ∀ s, φ.toFun (evalStepC (gridOf P) s) = evalStepC (gridOf P) (σ.act s)) :
    ∀ n : Nat, ∀ w : Word, w.length ≤ n → ∀ s : Step,
      φ.toFun (evalWordC (gridOf P) w * evalStepC (gridOf P) s)
        = φ.toFun (evalWordC (gridOf P) w) * evalStepC (gridOf P) (σ.act s) := by
  intro n
  induction n with
  | zero =>
    intro w hw s
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    subst hwnil
    show φ.toFun ((1 : QC (gridOf P)) * evalStepC (gridOf P) s)
        = φ.toFun (1 : QC (gridOf P)) * evalStepC (gridOf P) (σ.act s)
    rw [one_mul', hroot, one_mul']
    exact hσ s
  | succ n ih =>
    intro w hw s
    rcases Nat.lt_or_ge w.length (n + 1) with hshort | hlong
    · exact ih w (by omega) s
    have hlen' : w.length = n + 1 := by omega
    obtain ⟨w', s₀, rfl⟩ : ∃ w' s₀, w = w' ++ [s₀] := by
      rcases List.eq_nil_or_concat w with hnil | ⟨w', s₀, h⟩
      · rw [hnil] at hlen'; simp at hlen'
      · exact ⟨w', s₀, by rw [h, List.concat_eq_append]⟩
    have hw'len : w'.length ≤ n := by
      rw [List.length_append] at hlen'
      simp at hlen'
      omega
    have hsnoc : evalWordC (gridOf P) (w' ++ [s₀])
        = evalWordC (gridOf P) w' * evalStepC (gridOf P) s₀ :=
      evalWordC_append_step _ _ _
    have hv : φ.toFun (evalWordC (gridOf P) (w' ++ [s₀]))
        = φ.toFun (evalWordC (gridOf P) w') * evalStepC (gridOf P) (σ.act s₀) := by
      rw [hsnoc]
      exact ih w' hw'len s₀
    have hback : φ.toFun (evalWordC (gridOf P) (w' ++ [s₀]))
        * evalStepC (gridOf P) (σ.act s₀).inv
        = φ.toFun (evalWordC (gridOf P) w') := by
      rw [hv, mul_step_inv]
    rcases Decidable.em (s = s₀.inv) with hbk | hbk
    · -- BACK-STEP
      subst hbk
      have hL : evalWordC (gridOf P) (w' ++ [s₀]) * evalStepC (gridOf P) s₀.inv
          = evalWordC (gridOf P) w' := by
        rw [hsnoc, mul_step_inv]
      rw [hL, SignedPerm.act_inv]
      rw [← hback]
    · rcases Decidable.em (s = s₀) with hfw | hfw
      · -- FORWARD (opposite) STEP: the image step is forced
        -- unconditionally by opposite-pair pullback.
        subst hfw
        have hadj : blackAdjC (gridOf P) (evalWordC (gridOf P) (w' ++ [s]))
            (evalWordC (gridOf P) (w' ++ [s]) * evalStepC (gridOf P) s) :=
          ⟨s, rfl⟩
        obtain ⟨t, ht⟩ := (φ.map_black _ _).mp hadj
        -- D' := φ(v') * S t is a common neighbour of the images of
        -- (v · S s, v' = v · S s.inv)
        have hD1 : blackAdjC (gridOf P)
            (φ.toFun (evalWordC (gridOf P) w') * evalStepC (gridOf P) t)
            (φ.toFun (evalWordC (gridOf P) w')) :=
          ⟨t.inv, (mul_step_inv _ _ _).symm⟩
        have hD2 : blackAdjC (gridOf P)
            (φ.toFun (evalWordC (gridOf P) w') * evalStepC (gridOf P) t)
            (φ.toFun (evalWordC (gridOf P) (w' ++ [s])
              * evalStepC (gridOf P) s)) := by
          refine ⟨σ.act s, ?_⟩
          rw [ht, hv,
            grid_step_comm P (φ.toFun (evalWordC (gridOf P) w')) t (σ.act s)]
        obtain ⟨hb1, hb2⟩ := common_nbr_pullback P φ hD2 hD1
        have hv'eq : evalWordC (gridOf P) (w' ++ [s]) * evalStepC (gridOf P) s.inv
            = evalWordC (gridOf P) w' := by
          rw [hsnoc, mul_step_inv]
        have hb2' : blackAdjC (gridOf P)
            (φ.invFun (φ.toFun (evalWordC (gridOf P) w')
              * evalStepC (gridOf P) t))
            (evalWordC (gridOf P) (w' ++ [s]) * evalStepC (gridOf P) s.inv) := by
          rw [hv'eq]
          exact hb2
        have hDv := based_opposite_unique P h5
          (evalWordC (gridOf P) (w' ++ [s])) s _ hb1 hb2'
        have hDfv : φ.toFun (evalWordC (gridOf P) w') * evalStepC (gridOf P) t
            = φ.toFun (evalWordC (gridOf P) (w' ++ [s])) := by
          have h := congrArg φ.toFun hDv
          rwa [φ.right_inv] at h
        -- cancel: S t = S (σ s), then rewrite the goal
        have hcanc : evalStepC (gridOf P) t = evalStepC (gridOf P) (σ.act s) := by
          refine left_cancel (φ.toFun (evalWordC (gridOf P) w')) _ _ ?_
          rw [hDfv, hv]
        rw [ht, hcanc, hv]
      · -- PERPENDICULAR STEP (diagonal fill)
        have hperp1 : σ.act s ≠ σ.act s₀ := by
          intro h
          exact hfw (SignedPerm.act_injective σ h)
        have hperp2 : σ.act s ≠ (σ.act s₀).inv := by
          intro h
          rw [← SignedPerm.act_inv] at h
          exact hbk (SignedPerm.act_injective σ h)
        -- the two adjacencies of v·S s
        have hadj1 : blackAdjC (gridOf P)
            (evalWordC (gridOf P) (w' ++ [s₀]) * evalStepC (gridOf P) s)
            (evalWordC (gridOf P) (w' ++ [s₀])) :=
          ⟨s.inv, (mul_step_inv _ _ _).symm⟩
        have hadj2 : blackAdjC (gridOf P)
            (evalWordC (gridOf P) (w' ++ [s₀]) * evalStepC (gridOf P) s)
            (evalWordC (gridOf P) w' * evalStepC (gridOf P) s) := by
          refine ⟨s₀.inv, ?_⟩
          rw [hsnoc, grid_step_comm P (evalWordC (gridOf P) w') s₀ s,
            mul_step_inv]
        -- images
        have himg1 : blackAdjC (gridOf P)
            (φ.toFun (evalWordC (gridOf P) (w' ++ [s₀]) * evalStepC (gridOf P) s))
            (φ.toFun (evalWordC (gridOf P) w')
              * evalStepC (gridOf P) (σ.act s₀)) := by
          have h := (φ.map_black _ _).mp hadj1
          rwa [hv] at h
        have himg2 : blackAdjC (gridOf P)
            (φ.toFun (evalWordC (gridOf P) (w' ++ [s₀]) * evalStepC (gridOf P) s))
            (φ.toFun (evalWordC (gridOf P) w')
              * evalStepC (gridOf P) (σ.act s)) := by
          have h := (φ.map_black _ _).mp hadj2
          rwa [ih w' hw'len s] at h
        rcases based_diag_classify P h5 (φ.toFun (evalWordC (gridOf P) w'))
          hperp1 hperp2 _ himg1 himg2 with hX | hDiag
        · -- excluded: φ(v·S s) = φ(v')
          exfalso
          have h2 := φ.injective hX
          have h3 : evalWordC (gridOf P) w' * evalStepC (gridOf P) s₀
              * evalStepC (gridOf P) s = evalWordC (gridOf P) w' := by
            rw [← hsnoc]
            exact h2
          exact hbk (grid_two_step_eq_base P h5 _ h3)
        · rw [hDiag, evalWordC_pair, ← mul_assoc', ← hv]

/-! ### The word-level rigidity theorems -/

/-- Word images under a rooted automorphism are signed-permuted
words. -/
theorem rigidity_word (P : Shape) (h5 : plane5 P)
    (φ : BlackAutC (gridOf P)) (hroot : φ.toFun 1 = 1) :
    ∃ σ : SignedPerm, ∀ w : Word,
      φ.toFun (evalWordC (gridOf P) w)
        = evalWordC (gridOf P) (σ.mapWord w) := by
  obtain ⟨σ, hσ⟩ := root_signedPerm P h5 φ hroot
  refine ⟨σ, ?_⟩
  suffices h : ∀ n : Nat, ∀ w : Word, w.length ≤ n →
      φ.toFun (evalWordC (gridOf P) w) = evalWordC (gridOf P) (σ.mapWord w) by
    intro w
    exact h w.length w (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro w hw
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    subst hwnil
    exact hroot
  | succ n ih =>
    intro w hw
    rcases Nat.lt_or_ge w.length (n + 1) with hshort | hlong
    · exact ih w (by omega)
    have hlen' : w.length = n + 1 := by omega
    obtain ⟨w', s₀, rfl⟩ : ∃ w' s₀, w = w' ++ [s₀] := by
      rcases List.eq_nil_or_concat w with hnil | ⟨w', s₀, h⟩
      · rw [hnil] at hlen'; simp at hlen'
      · exact ⟨w', s₀, by rw [h, List.concat_eq_append]⟩
    have hw'len : w'.length ≤ n := by
      rw [List.length_append] at hlen'
      simp at hlen'
      omega
    rw [evalWordC_append_step,
      additivity P h5 φ hroot σ hσ n w' hw'len s₀,
      ih w' hw'len]
    have hmap : σ.mapWord (w' ++ [s₀]) = σ.mapWord w' ++ [σ.act s₀] := by
      unfold SignedPerm.mapWord
      rw [List.map_append]
      rfl
    rw [hmap, evalWordC_append_step]

/-- **P5 HEADLINE — skew-grid rigidity.**  Every rooted automorphism
of a wrap-free skew grid is induced by a signed plane permutation
(word-level form, G1 finding 2). -/
theorem grid_rigidity (P : Shape) (h5 : plane5 P)
    (φ : BlackAutC (gridOf P)) (hroot : φ.toFun 1 = 1) :
    ∃ σ : SignedPerm, ∀ w : Word,
      φ.toFun (evalWordC (gridOf P) w)
        = reduceC (gridOf P) (sigmaH σ (evalWordH w)) := by
  obtain ⟨σ, hσ⟩ := rigidity_word P h5 φ hroot
  refine ⟨σ, fun w => ?_⟩
  rw [hσ w, evalWordC_eq]
  exact gridReduce_eq_of_plane P (sigmaH_evalWordH_i σ w).symm
    (sigmaH_evalWordH_j σ w).symm

/-! ### Reachability and the pointwise/lattice corollaries -/

theorem evalWordH_replicate_Ap (n : Nat) :
    evalWordH (List.replicate n .Ap) = ⟨(n : Int), 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    show evalStepH .Ap * evalWordH (List.replicate k .Ap) = _
    rw [ih]
    ext
    · show (1 : Int) + (k : Int) = ((k + 1 : Nat) : Int)
      omega
    · show (0 : Int) + 0 = 0
      omega
    · show (0 : Int) + 0 + 1 * 0 = 0
      omega

theorem evalWordH_replicate_Am (n : Nat) :
    evalWordH (List.replicate n .Am) = ⟨-(n : Int), 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    show evalStepH .Am * evalWordH (List.replicate k .Am) = _
    rw [ih]
    ext
    · show (-1 : Int) + -(k : Int) = -((k + 1 : Nat) : Int)
      omega
    · show (-0 : Int) + 0 = 0
      omega
    · show (-0 : Int) + (-1) * 0 + 0 + -1 * 0 = 0
      omega

theorem evalWordH_replicate_Cp (n : Nat) :
    evalWordH (List.replicate n .Cp) = ⟨0, (n : Int), 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    show evalStepH .Cp * evalWordH (List.replicate k .Cp) = _
    rw [ih]
    ext
    · show (0 : Int) + 0 = 0
      omega
    · show (1 : Int) + (k : Int) = ((k + 1 : Nat) : Int)
      omega
    · show (0 : Int) + 0 + 0 * (k : Int) = 0
      generalize (k : Int) = K
      omega

theorem evalWordH_replicate_Cm (n : Nat) :
    evalWordH (List.replicate n .Cm) = ⟨0, -(n : Int), 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    show evalStepH .Cm * evalWordH (List.replicate k .Cm) = _
    rw [ih]
    ext
    · show (-0 : Int) + 0 = 0
      omega
    · show (-1 : Int) + -(k : Int) = -((k + 1 : Nat) : Int)
      omega
    · show (-0 : Int) + (-0) * (-1) + 0 + -0 * -(k : Int) = 0
      generalize (k : Int) = K
      omega

/-- A word with any prescribed plane vector. -/
theorem exists_word_plane (x y : Int) :
    ∃ w : Word, (evalWordH w).i = x ∧ (evalWordH w).j = y := by
  have hx : ∃ wx : Word, evalWordH wx = ⟨x, 0, 0⟩ := by
    rcases Decidable.em (0 ≤ x) with hpos | hneg
    · refine ⟨List.replicate x.toNat .Ap, ?_⟩
      rw [evalWordH_replicate_Ap]
      ext
      · show (x.toNat : Int) = x
        omega
      · rfl
      · rfl
    · refine ⟨List.replicate (-x).toNat .Am, ?_⟩
      rw [evalWordH_replicate_Am]
      ext
      · show -((-x).toNat : Int) = x
        omega
      · rfl
      · rfl
  have hy : ∃ wy : Word, evalWordH wy = ⟨0, y, 0⟩ := by
    rcases Decidable.em (0 ≤ y) with hpos | hneg
    · refine ⟨List.replicate y.toNat .Cp, ?_⟩
      rw [evalWordH_replicate_Cp]
      ext
      · rfl
      · show (y.toNat : Int) = y
        omega
      · rfl
    · refine ⟨List.replicate (-y).toNat .Cm, ?_⟩
      rw [evalWordH_replicate_Cm]
      ext
      · rfl
      · show -((-y).toNat : Int) = y
        omega
      · rfl
  obtain ⟨wx, hwx⟩ := hx
  obtain ⟨wy, hwy⟩ := hy
  refine ⟨wx ++ wy, ?_, ?_⟩
  · rw [evalWordH_append, hwx, hwy]
    show x + 0 = x
    omega
  · rw [evalWordH_append, hwx, hwy]
    show 0 + y = y
    omega

/-- Lattice elements reduce to the basepoint. -/
theorem reduceC_eq_one_of_memN (P : Shape) {d : H} (hd : memN P d) :
    reduceC P d = 1 := by
  have h : reduceC P d = reduceC P (d * 1) := by rw [H.mul_one']
  rw [h, reduceC_left_coset P hd 1, reduceC_one]

/-- Basepoint reductions are lattice elements. -/
theorem memN_of_reduceC_eq_one (P : Shape) {d : H}
    (h : reduceC P d = 1) : memN P d := by
  have hc := cosetWitness_mul P d
  rw [h, liftC_one, H.mul_one'] at hc
  rw [← hc]
  exact memN_cosetWitness P d

/-- `sigmaH` only reads the plane. -/
theorem sigmaH_plane_congr (σ : SignedPerm) {x y : H}
    (hi : x.i = y.i) (hj : x.j = y.j) : sigmaH σ x = sigmaH σ y := by
  cases σ <;> simp only [sigmaH] <;> rw [hi, hj]

/-- **Lattice preservation** (G1 finding 2's corollary, consumed by
P6): the signed permutation of a rooted grid automorphism preserves
the lattice. -/
theorem sigma_preserves_lattice (P : Shape)
    {φ : BlackAutC (gridOf P)} (hroot : φ.toFun 1 = 1)
    {σ : SignedPerm}
    (hσ : ∀ w : Word, φ.toFun (evalWordC (gridOf P) w)
        = reduceC (gridOf P) (sigmaH σ (evalWordH w)))
    {d : H} (hd : memN (gridOf P) d) :
    memN (gridOf P) (sigmaH σ d) := by
  obtain ⟨w, hwi, hwj⟩ := exists_word_plane d.i d.j
  have hred : reduceC (gridOf P) (evalWordH w) = reduceC (gridOf P) d :=
    gridReduce_eq_of_plane P hwi hwj
  have h1 : evalWordC (gridOf P) w = 1 := by
    rw [evalWordC_eq, hred]
    exact reduceC_eq_one_of_memN (gridOf P) hd
  have h2 : reduceC (gridOf P) (sigmaH σ (evalWordH w)) = 1 := by
    rw [← hσ w, h1, hroot]
  have h3 : sigmaH σ (evalWordH w) = sigmaH σ d :=
    sigmaH_plane_congr σ hwi hwj
  rw [h3] at h2
  exact memN_of_reduceC_eq_one (gridOf P) h2

end QC

end Census
