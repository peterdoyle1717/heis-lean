/-
# Census.Grid — skew grids as m = 1 census shapes (P5 stages A–C, E)

Implements the G1-APPROVED P5 design (consult `20260611-p5-torus-g1-*`):
`gridOf P` (the m = 1 shape whose black Cayley graph is the skew grid
Cay(Z²/L₀, ±e1, ±e2)), the wrap-freeness predicate `plane5` (derived
for every m ≥ 5 shape), the grid 2-ball exactness transfer
`gridEq_iff_plane`, and the three local facts driving the rigidity
induction: step distinctness, opposite-pair common-neighbour
uniqueness, and the diagonal two-common-neighbour classification —
each at the root by finite plane-vector analysis, then at any
basepoint by left translation.
-/

import Census.Aut

namespace Census

open Heisenberg

namespace QC

/-! ### Grids as m = 1 shapes -/

/-- The grid shape: kill the centre (`m = 1`), keep the plane. -/
def gridOf (P : Shape) : Shape :=
  ⟨P.e11, P.e12, P.e22, 1, 0, 0, P.pos11, P.pos22, by omega, P.e12_lt,
   by omega, by omega, Nat.one_dvd _, Nat.one_dvd _, Nat.one_dvd _⟩

/-- Grid lattice membership is the plane condition (the `m = 1`
central congruence is vacuous). -/
theorem memN_gridOf_iff (P : Shape) (d : H) :
    memN (gridOf P) d ↔ ∃ a b : Int,
      d.i = a * (P.e11 : Int) ∧ d.j = a * (P.e12 : Int) + b * (P.e22 : Int) := by
  constructor
  · rintro ⟨a, b, hi, hj, _⟩
    exact ⟨a, b, hi, hj⟩
  · rintro ⟨a, b, hi, hj⟩
    exact ⟨a, b, hi, hj, Int.one_dvd _⟩

/-- Wrap-freeness: no nonzero lattice plane vector has `ℓ¹ ≤ 4`. -/
def plane5 (P : Shape) : Prop :=
  ∀ d : H, memN (gridOf P) d → d.i.natAbs + d.j.natAbs ≤ 4 →
    d.i = 0 ∧ d.j = 0

/-- Every `m ≥ 5` shape is wrap-free: both coordinates of a lattice
plane vector are divisible by `m`, so a nonzero one has `ℓ¹ ≥ m ≥ 5`. -/
theorem plane5_of_m5 (P : Shape) (hm : 5 ≤ P.m) : plane5 P := by
  intro d hmem hl1
  obtain ⟨a, b, hi, hj⟩ := (memN_gridOf_iff P d).mp hmem
  have hdi : (P.m : Int) ∣ d.i := by
    rw [hi]; exact dvd_mul_left' (dvdI_e11 P) a
  have hdj : (P.m : Int) ∣ d.j := by
    rw [hj]
    exact Int.dvd_add (dvd_mul_left' (dvdI_e12 P) a)
      (dvd_mul_left' (dvdI_e22 P) b)
  exact ⟨int_eq_zero_of_dvd_of_natAbs_lt hdi (by omega),
    int_eq_zero_of_dvd_of_natAbs_lt hdj (by omega)⟩

/-- Grid reductions only read the plane (the `Fin 1` t-component is
unique). -/
theorem gridReduce_eq_of_plane (P : Shape) {x y : H}
    (hi : x.i = y.i) (hj : x.j = y.j) :
    reduceC (gridOf P) x = reduceC (gridOf P) y := by
  refine QC.ext ?_ ?_ ?_
  · show intToFinP _ x.i = intToFinP _ y.i
    rw [hi]
  · show intToFinP _ (yShift (gridOf P) x) = intToFinP _ (yShift (gridOf P) y)
    have h : yShift (gridOf P) x = yShift (gridOf P) y := by
      show x.j - x.i / ((gridOf P).e11 : Int) * ((gridOf P).e12 : Int)
          = y.j - y.i / ((gridOf P).e11 : Int) * ((gridOf P).e12 : Int)
      rw [hi, hj]
    rw [h]
  · apply Fin.ext
    have h1 : ((reduceC (gridOf P) x).t).val < 1 :=
      ((reduceC (gridOf P) x).t).isLt
    have h2 : ((reduceC (gridOf P) y).t).val < 1 :=
      ((reduceC (gridOf P) y).t).isLt
    omega

/-! ### Grid 2-ball exactness -/

/-- **Grid equality is plane equality** on combined length ≤ 4. -/
theorem gridEq_iff_plane (P : Shape) (h5 : plane5 P) {u v : Word}
    (hsum : u.length + v.length ≤ 4) :
    evalWordC (gridOf P) u = evalWordC (gridOf P) v
      ↔ (evalWordH u).i = (evalWordH v).i
        ∧ (evalWordH u).j = (evalWordH v).j := by
  rw [evalWordC_eq_iff_memN]
  constructor
  · intro hmem
    have hbound : (evalWordH u * (evalWordH v)⁻¹).i.natAbs
        + (evalWordH u * (evalWordH v)⁻¹).j.natAbs ≤ 4 := by
      have h1 := evalWordH_i_natAbs_le u
      have h2 := evalWordH_i_natAbs_le v
      have h3 := evalWordH_j_natAbs_le u
      have h4 := evalWordH_j_natAbs_le v
      have h5' := aCount_add_cCount u
      have h6 := aCount_add_cCount v
      show ((evalWordH u).i + -(evalWordH v).i).natAbs
          + ((evalWordH u).j + -(evalWordH v).j).natAbs ≤ 4
      omega
    obtain ⟨hi0, hj0⟩ := h5 _ hmem hbound
    have hi0' : (evalWordH u).i + -(evalWordH v).i = 0 := hi0
    have hj0' : (evalWordH u).j + -(evalWordH v).j = 0 := hj0
    constructor
    · omega
    · omega
  · rintro ⟨hi, hj⟩
    refine (memN_gridOf_iff P _).mpr ⟨0, 0, ?_, ?_⟩
    · show (evalWordH u).i + -(evalWordH v).i = 0 * (P.e11 : Int)
      omega
    · show (evalWordH u).j + -(evalWordH v).j
          = 0 * (P.e12 : Int) + 0 * (P.e22 : Int)
      omega

/-! ### Step plane vectors -/

/-- The plane vector of a step, `i`-component. -/
def stepVecI : Step → Int
  | .Ap => 1
  | .Am => -1
  | .Cp => 0
  | .Cm => 0

/-- The plane vector of a step, `j`-component. -/
def stepVecJ : Step → Int
  | .Ap => 0
  | .Am => 0
  | .Cp => 1
  | .Cm => -1

theorem evalWordH_single_i (x : Step) : (evalWordH [x]).i = stepVecI x := by
  cases x <;> rfl

theorem evalWordH_single_j (x : Step) : (evalWordH [x]).j = stepVecJ x := by
  cases x <;> rfl

theorem evalWordH_pair_i (x y : Step) :
    (evalWordH [x, y]).i = stepVecI x + stepVecI y := by
  cases x <;> cases y <;> rfl

theorem evalWordH_pair_j (x y : Step) :
    (evalWordH [x, y]).j = stepVecJ x + stepVecJ y := by
  cases x <;> cases y <;> rfl

theorem evalWordH_nil_i : (evalWordH []).i = 0 := rfl
theorem evalWordH_nil_j : (evalWordH []).j = 0 := rfl

/-! ### Adjacency solving -/

/-- The quotient inverse is involutive. -/
theorem invC_invC {P : Shape} (g : QC P) : invC (invC g) = g := by
  show invC (reduceC P (liftC g)⁻¹) = g
  rw [← reduceC_inv, H_inv_inv, reduceC_liftC]

/-- `evalStepC` of the formal inverse is the quotient inverse. -/
theorem evalStepC_inv (P : Shape) (s : Step) :
    evalStepC P s.inv = invC (evalStepC P s) := by
  cases s
  · rw [show Step.inv .Ap = .Am from rfl, evalStepC_Am, evalStepC_Ap]
  · rw [show Step.inv .Am = .Ap from rfl, evalStepC_Ap, evalStepC_Am]
    exact (invC_invC (aC P)).symm
  · rw [show Step.inv .Cp = .Cm from rfl, evalStepC_Cm, evalStepC_Cp]
  · rw [show Step.inv .Cm = .Cp from rfl, evalStepC_Cp, evalStepC_Cm]
    exact (invC_invC (cC P)).symm

/-- Stepping back: `(p * S s) * S s.inv = p`. -/
theorem mul_step_inv (P : Shape) (p : QC P) (s : Step) :
    (p * evalStepC P s) * evalStepC P s.inv = p := by
  rw [evalStepC_inv, mul_assoc', mul_invC, mul_one']

/-- Solving black adjacency backwards: a neighbour decomposes through
a step inverse. -/
theorem adj_solve {P : Shape} {w x : QC P} (h : blackAdjC P w x) :
    ∃ t : Step, w = x * evalStepC P t.inv := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, (mul_step_inv P w t).symm⟩

/-- A length-2 word form for the adjacency solution at a step. -/
theorem adj_solve_step (P : Shape) {w : QC P} {s : Step}
    (h : blackAdjC P w (evalStepC P s)) :
    ∃ t : Step, w = evalWordC P [s, t.inv] := by
  obtain ⟨t, ht⟩ := adj_solve h
  refine ⟨t, ?_⟩
  rw [ht]
  show evalStepC P s * evalStepC P t.inv
      = evalStepC P s * (evalStepC P t.inv * 1)
  rw [mul_one']

/-! ### The three root facts -/

/-- Root step images are pairwise distinct (wrap-free). -/
theorem grid_step_ne (P : Shape) (h5 : plane5 P) {s t : Step}
    (hst : s ≠ t) :
    evalStepC (gridOf P) s ≠ evalStepC (gridOf P) t := by
  intro h
  have h' : evalWordC (gridOf P) [s] = evalWordC (gridOf P) [t] := by
    show evalStepC (gridOf P) s * 1 = evalStepC (gridOf P) t * 1
    rw [mul_one', mul_one', h]
  have hp := (gridEq_iff_plane P h5 (by show 1 + 1 ≤ 4; omega)).mp h'
  rw [evalWordH_single_i, evalWordH_single_i] at hp
  have hp2 := hp.2
  rw [evalWordH_single_j, evalWordH_single_j] at hp2
  have hp1 := hp.1
  cases s <;> cases t <;> simp [stepVecI, stepVecJ] at hp1 hp2 <;>
    first
      | exact hst rfl
      | omega

/-- The root is not a root neighbour (wrap-free). -/
theorem grid_root_ne_step (P : Shape) (h5 : plane5 P) (s : Step) :
    (1 : QC (gridOf P)) ≠ evalStepC (gridOf P) s := by
  intro h
  have h' : evalWordC (gridOf P) [] = evalWordC (gridOf P) [s] := by
    show (1 : QC (gridOf P)) = evalStepC (gridOf P) s * 1
    rw [mul_one']
    exact h
  have hp := (gridEq_iff_plane P h5 (by show 0 + 1 ≤ 4; omega)).mp h'
  have hp1 := hp.1
  have hp2 := hp.2
  rw [evalWordH_nil_i, evalWordH_single_i] at hp1
  rw [evalWordH_nil_j, evalWordH_single_j] at hp2
  cases s <;> simp [stepVecI, stepVecJ] at hp1 hp2

/-- **Opposite uniqueness at the root**: the only common neighbour of
`S s` and `S s.inv` is the root. -/
theorem grid_opposite_unique (P : Shape) (h5 : plane5 P) (s : Step)
    (w : QC (gridOf P))
    (h1 : blackAdjC (gridOf P) w (evalStepC (gridOf P) s))
    (h2 : blackAdjC (gridOf P) w (evalStepC (gridOf P) s.inv)) :
    w = 1 := by
  obtain ⟨t, hw⟩ := adj_solve_step (gridOf P) h1
  obtain ⟨t', hw'⟩ := adj_solve_step (gridOf P) h2
  have hcross : evalWordC (gridOf P) [s, t.inv]
      = evalWordC (gridOf P) [s.inv, t'.inv] := by
    rw [← hw, ← hw']
  have hp := (gridEq_iff_plane P h5 (by show 2 + 2 ≤ 4; omega)).mp hcross
  have hp1 := hp.1
  have hp2 := hp.2
  rw [evalWordH_pair_i, evalWordH_pair_i] at hp1
  rw [evalWordH_pair_j, evalWordH_pair_j] at hp2
  have hone : w = 1 ↔ evalWordC (gridOf P) [s, t.inv]
      = evalWordC (gridOf P) [] := by
    rw [← hw]
    constructor
    · intro h; rw [h]; rfl
    · intro h; rw [h]; rfl
  rw [hone, gridEq_iff_plane P h5 (by show 2 + 0 ≤ 4; omega),
    evalWordH_pair_i, evalWordH_pair_j, evalWordH_nil_i, evalWordH_nil_j]
  cases s <;> cases t <;> cases t' <;>
    simp [stepVecI, stepVecJ, Step.inv] at hp1 hp2 ⊢ <;> omega

/-- **Diagonal classification at the root**: for non-parallel steps
`s, s'`, a common neighbour of `S s` and `S s'` is the root or the
diagonal `S s · S s'`. -/
theorem grid_diag_classify (P : Shape) (h5 : plane5 P) {s s' : Step}
    (hne : s' ≠ s) (hnop : s' ≠ s.inv) (w : QC (gridOf P))
    (h1 : blackAdjC (gridOf P) w (evalStepC (gridOf P) s))
    (h2 : blackAdjC (gridOf P) w (evalStepC (gridOf P) s')) :
    w = 1 ∨ w = evalWordC (gridOf P) [s, s'] := by
  obtain ⟨t, hw⟩ := adj_solve_step (gridOf P) h1
  obtain ⟨t', hw'⟩ := adj_solve_step (gridOf P) h2
  have hcross : evalWordC (gridOf P) [s, t.inv]
      = evalWordC (gridOf P) [s', t'.inv] := by
    rw [← hw, ← hw']
  have hp := (gridEq_iff_plane P h5 (by show 2 + 2 ≤ 4; omega)).mp hcross
  have hp1 := hp.1
  have hp2 := hp.2
  rw [evalWordH_pair_i, evalWordH_pair_i] at hp1
  rw [evalWordH_pair_j, evalWordH_pair_j] at hp2
  have hone : (w = 1 ↔ evalWordC (gridOf P) [s, t.inv]
      = evalWordC (gridOf P) []) := by
    rw [← hw]
    constructor
    · intro h; rw [h]; rfl
    · intro h; rw [h]; rfl
  have hdiag : (w = evalWordC (gridOf P) [s, s']
      ↔ evalWordC (gridOf P) [s, t.inv] = evalWordC (gridOf P) [s, s']) := by
    rw [← hw]
  rw [hone, hdiag,
    gridEq_iff_plane P h5 (by show 2 + 0 ≤ 4; omega),
    gridEq_iff_plane P h5 (by show 2 + 2 ≤ 4; omega),
    evalWordH_pair_i, evalWordH_pair_j, evalWordH_nil_i, evalWordH_nil_j,
    evalWordH_pair_i, evalWordH_pair_j]
  cases s <;> cases s' <;> cases t <;> cases t' <;>
    first
      | exact absurd rfl hne
      | exact absurd rfl hnop
      | (simp [stepVecI, stepVecJ, Step.inv] at hp1 hp2 ⊢ <;> omega)

/-! ### Based versions (left translation) -/

theorem based_opposite_unique (P : Shape) (h5 : plane5 P)
    (v : QC (gridOf P)) (s : Step) (w : QC (gridOf P))
    (h1 : blackAdjC (gridOf P) w (v * evalStepC (gridOf P) s))
    (h2 : blackAdjC (gridOf P) w (v * evalStepC (gridOf P) s.inv)) :
    w = v := by
  have e1 : blackAdjC (gridOf P) (invC v * w)
      (invC v * (v * evalStepC (gridOf P) s)) :=
    ((leftMulAut (P := gridOf P) (invC v)).map_black w _).mp h1
  have e2 : blackAdjC (gridOf P) (invC v * w)
      (invC v * (v * evalStepC (gridOf P) s.inv)) :=
    ((leftMulAut (P := gridOf P) (invC v)).map_black w _).mp h2
  rw [← mul_assoc', invC_mul, one_mul'] at e1 e2
  have h0 := grid_opposite_unique P h5 s (invC v * w) e1 e2
  calc w = 1 * w := (one_mul' w).symm
    _ = (v * invC v) * w := by rw [mul_invC]
    _ = v * (invC v * w) := mul_assoc' _ _ _
    _ = v * 1 := by rw [h0]
    _ = v := mul_one' v

theorem based_diag_classify (P : Shape) (h5 : plane5 P)
    (v : QC (gridOf P)) {s s' : Step} (hne : s' ≠ s) (hnop : s' ≠ s.inv)
    (w : QC (gridOf P))
    (h1 : blackAdjC (gridOf P) w (v * evalStepC (gridOf P) s))
    (h2 : blackAdjC (gridOf P) w (v * evalStepC (gridOf P) s')) :
    w = v ∨ w = v * evalWordC (gridOf P) [s, s'] := by
  have e1 : blackAdjC (gridOf P) (invC v * w)
      (invC v * (v * evalStepC (gridOf P) s)) :=
    ((leftMulAut (P := gridOf P) (invC v)).map_black w _).mp h1
  have e2 : blackAdjC (gridOf P) (invC v * w)
      (invC v * (v * evalStepC (gridOf P) s')) :=
    ((leftMulAut (P := gridOf P) (invC v)).map_black w _).mp h2
  rw [← mul_assoc', invC_mul, one_mul'] at e1 e2
  rcases grid_diag_classify P h5 hne hnop (invC v * w) e1 e2 with h0 | h0
  · left
    calc w = 1 * w := (one_mul' w).symm
      _ = (v * invC v) * w := by rw [mul_invC]
      _ = v * (invC v * w) := mul_assoc' _ _ _
      _ = v * 1 := by rw [h0]
      _ = v := mul_one' v
  · right
    calc w = 1 * w := (one_mul' w).symm
      _ = (v * invC v) * w := by rw [mul_invC]
      _ = v * (invC v * w) := mul_assoc' _ _ _
      _ = v * evalWordC (gridOf P) [s, s'] := by rw [h0]

end QC

end Census
