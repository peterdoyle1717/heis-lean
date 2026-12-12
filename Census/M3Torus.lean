/-
# Census.M3Torus — thin-cylinder grid rigidity (M3-4)

Implements the G1-APPROVED M3-4 design (consult
`20260612-m34-torus-g1v2-*`): `GridStepLaw` for the THIN m = 3 grids
`e12 = 0 ∧ (e11 = 3 ∨ e22 = 3)`.  These grids are the unskewed
abelian product tori `C_e11 □ C_e22` with one short `C_3` axis
(`a² = a⁻¹`, a triangle), where the plane5 rigidity stack does not
apply.  Foundation: the exact membership characterization
`memN (gridOf P) d ↔ e11 ∣ d.i ∧ e22 ∣ d.j` (e12 = 0) and the thin
2-ball equality, replacing `gridEq_iff_plane`.

This file is built up in stages; the headline is `thin_gridStepLaw`,
consumed by `subholo_m3` (Census.SubholoM3).
-/

import Census.Subholo

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### Exact membership for unskewed grids -/

/-- For `e12 = 0` the grid lattice is the honest product:
`memN (gridOf P) d ↔ e11 ∣ d.i ∧ e22 ∣ d.j`. -/
theorem thin_memN_iff (P : Shape) (he12 : P.e12 = 0) (d : H) :
    memN (gridOf P) d ↔ ((P.e11 : Int) ∣ d.i ∧ (P.e22 : Int) ∣ d.j) := by
  rw [memN_gridOf_iff]
  constructor
  · rintro ⟨a, b, hi, hj⟩
    have hj' : d.j = b * (P.e22 : Int) := by
      rw [hj, he12]; simp
    exact ⟨⟨a, by rw [hi, Int.mul_comm]⟩, ⟨b, by rw [hj', Int.mul_comm]⟩⟩
  · rintro ⟨⟨a, hi⟩, ⟨b, hj⟩⟩
    refine ⟨a, b, by rw [hi, Int.mul_comm], ?_⟩
    rw [hj, he12]; simp [Int.mul_comm]

/-- **Thin grid equality**: word evaluations agree iff their plane
coordinates agree mod the two axis periods.  (No `ℓ¹` restriction —
the unskewed lattice is the exact product.) -/
theorem thin_gridEq (P : Shape) (he12 : P.e12 = 0) (u v : Word) :
    evalWordC (gridOf P) u = evalWordC (gridOf P) v
      ↔ ((P.e11 : Int) ∣ ((evalWordH u).i - (evalWordH v).i)
        ∧ (P.e22 : Int) ∣ ((evalWordH u).j - (evalWordH v).j)) := by
  rw [evalWordC_eq_iff_memN, thin_memN_iff P he12]
  have hi : (evalWordH u * (evalWordH v)⁻¹).i
      = (evalWordH u).i - (evalWordH v).i := by
    rw [H.mul_i, H.inv_i]; omega
  have hj : (evalWordH u * (evalWordH v)⁻¹).j
      = (evalWordH u).j - (evalWordH v).j := by
    rw [H.mul_j, H.inv_j]; omega
  rw [hi, hj]

/-! ### Divisibility helpers -/

/-- A multiple of `n ≥ 3` of absolute value `≤ 2` is zero. -/
theorem dvd_small_zero {n : Nat} (h3n : 3 ≤ n) {k : Int}
    (hk : k.natAbs ≤ 2) (hd : (n : Int) ∣ k) : k = 0 := by
  obtain ⟨c, hc⟩ := hd
  rcases Decidable.em (c = 0) with h0 | h0
  · rw [hc, h0, Int.mul_zero]
  · exfalso
    have hcn : 1 ≤ c.natAbs := by
      rcases Decidable.em (c.natAbs = 0) with hz | hz
      · exact absurd (Int.natAbs_eq_zero.mp hz) h0
      · omega
    have : k.natAbs = n * c.natAbs := by rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
    have h1 : n * 1 ≤ n * c.natAbs := Nat.mul_le_mul_left _ hcn
    omega

/-- A multiple of `n` (with `n = 3` or `n ≥ 6`) of absolute value
`≤ 4` is `0`, or `n = 3` and it is `±3`. -/
theorem dvd_le4_cases {n : Nat} (hn : n = 3 ∨ 6 ≤ n) {k : Int}
    (hk : k.natAbs ≤ 4) (hd : (n : Int) ∣ k) :
    k = 0 ∨ (n = 3 ∧ (k = 3 ∨ k = -3)) := by
  obtain ⟨c, hc⟩ := hd
  have hkn : k.natAbs = n * c.natAbs := by
    rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
  rcases hn with rfl | hn6
  · -- n = 3: |3c| ≤ 4 ⟹ |c| ≤ 1 ⟹ k ∈ {0, ±3}
    have hc1 : c.natAbs ≤ 1 := by
      have : k.natAbs = 3 * c.natAbs := hkn
      omega
    have : c = 0 ∨ c = 1 ∨ c = -1 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl (by rw [hc, Int.mul_zero])
    · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
    · exact Or.inr ⟨rfl, Or.inr (by omega)⟩
  · -- n ≥ 6: any nonzero multiple exceeds 4
    refine Or.inl ?_
    rcases Decidable.em (c = 0) with h0 | h0
    · rw [hc, h0, Int.mul_zero]
    · exfalso
      have hcn : 1 ≤ c.natAbs := by
        rcases Decidable.em (c.natAbs = 0) with hz | hz
        · exact absurd (Int.natAbs_eq_zero.mp hz) h0
        · omega
      have h1 : n * 1 ≤ n * c.natAbs := Nat.mul_le_mul_left _ hcn
      omega

/-! ### Axis predicates and uniform local lemmas -/

variable (P) in
/-- A step on the SHORT (period-3) axis. -/
def ShortStep (s : Step) : Prop :=
  (P.e11 = 3 ∧ (s = Step.Ap ∨ s = Step.Am))
    ∨ (P.e22 = 3 ∧ (s = Step.Cp ∨ s = Step.Cm))

/-- Step distinctness (uniform, `e ≥ 3`) = `grid_step_injective_small`
contrapositive. -/
theorem thin_step_ne (P : Shape) (h11 : 3 ≤ P.e11) (h22 : 3 ≤ P.e22)
    {s t : Step} (hst : s ≠ t) :
    evalStepC (gridOf P) s ≠ evalStepC (gridOf P) t :=
  fun h => hst (grid_step_injective_small P h11 h22 h)

/-- Two-step return forces the inverse (uniform, `e ≥ 3`: the
short-axis wrap `±3` cannot arise from `ℓ¹ ≤ 2`). -/
theorem thin_two_step_eq_base (P : Shape) (he12 : P.e12 = 0)
    (h11 : 3 ≤ P.e11) (h22 : 3 ≤ P.e22) (v : QC (gridOf P)) {a b : Step}
    (h : v * evalStepC (gridOf P) a * evalStepC (gridOf P) b = v) :
    b = a.inv := by
  have h1 : v * (evalStepC (gridOf P) a * evalStepC (gridOf P) b) = v * 1 := by
    rw [← mul_assoc', h, mul_one']
  have h2 := left_cancel v _ _ h1
  have h3 : evalWordC (gridOf P) [a, b] = evalWordC (gridOf P) [] := by
    rw [evalWordC_pair]; exact h2
  obtain ⟨hpi, hpj⟩ := (thin_gridEq P he12 [a, b] []).mp h3
  have hbi : (((evalWordH [a, b]).i) - (evalWordH ([] : Word)).i).natAbs ≤ 2 := by
    rw [evalWordH_pair_i, evalWordH_nil_i]; cases a <;> cases b <;> decide
  have hbj : (((evalWordH [a, b]).j) - (evalWordH ([] : Word)).j).natAbs ≤ 2 := by
    rw [evalWordH_pair_j, evalWordH_nil_j]; cases a <;> cases b <;> decide
  have hi0 := dvd_small_zero h11 hbi hpi
  have hj0 := dvd_small_zero h22 hbj hpj
  rw [evalWordH_pair_i, evalWordH_nil_i] at hi0
  rw [evalWordH_pair_j, evalWordH_nil_j] at hj0
  cases a <;> cases b <;>
    simp [stepVecI, stepVecJ, Step.inv] at hi0 hj0 ⊢

/-- The root is not a root neighbour (uniform). -/
theorem thin_root_ne_step (P : Shape) (he12 : P.e12 = 0)
    (h11 : 3 ≤ P.e11) (h22 : 3 ≤ P.e22) (s : Step) :
    (1 : QC (gridOf P)) ≠ evalStepC (gridOf P) s := by
  intro h
  have h' : evalWordC (gridOf P) [] = evalWordC (gridOf P) [s] := by
    show (1 : QC (gridOf P)) = evalStepC (gridOf P) s * 1
    rw [mul_one']; exact h
  obtain ⟨hpi, hpj⟩ := (thin_gridEq P he12 [] [s]).mp h'
  have hbi : (((evalWordH ([] : Word)).i) - (evalWordH [s]).i).natAbs ≤ 2 := by
    rw [evalWordH_nil_i, evalWordH_single_i]; cases s <;> decide
  have hbj : (((evalWordH ([] : Word)).j) - (evalWordH [s]).j).natAbs ≤ 2 := by
    rw [evalWordH_nil_j, evalWordH_single_j]; cases s <;> decide
  have hi0 := dvd_small_zero h11 hbi hpi
  have hj0 := dvd_small_zero h22 hbj hpj
  rw [evalWordH_nil_i, evalWordH_single_i] at hi0
  rw [evalWordH_nil_j, evalWordH_single_j] at hj0
  cases s <;> simp [stepVecI, stepVecJ] at hi0 hj0

/-! ### Axis-aware opposite / triangle / diagonal classifiers -/

/-- Plane `i` of a length-2 word. -/
private theorem pair_i (a b : Step) :
    (evalWordH [a, b]).i = stepVecI a + stepVecI b := evalWordH_pair_i a b
private theorem pair_j (a b : Step) :
    (evalWordH [a, b]).j = stepVecJ a + stepVecJ b := evalWordH_pair_j a b

/-- **Opposite uniqueness, UNIFORM** (long AND short axis): the only
common neighbour of `S s` and `S s.inv` is the root.  Holds even on
the short `C₃` axis (where `s, s.inv` form a triangle) — the wrap on
one axis is killed by the other axis's tighter divisibility. -/
theorem thin_opp_root (P : Shape) (he12 : P.e12 = 0)
    (h11 : P.e11 = 3 ∨ 6 ≤ P.e11) (h22 : P.e22 = 3 ∨ 6 ≤ P.e22)
    (s : Step) (w : QC (gridOf P))
    (h1 : blackAdjC (gridOf P) w (evalStepC (gridOf P) s))
    (h2 : blackAdjC (gridOf P) w (evalStepC (gridOf P) s.inv)) :
    w = 1 := by
  obtain ⟨t, hw⟩ := adj_solve_step (gridOf P) h1
  obtain ⟨t', hw'⟩ := adj_solve_step (gridOf P) h2
  have hcross : evalWordC (gridOf P) [s, t.inv]
      = evalWordC (gridOf P) [s.inv, t'.inv] := by rw [← hw, ← hw']
  obtain ⟨hdi, hdj⟩ :=
    (thin_gridEq P he12 [s, t.inv] [s.inv, t'.inv]).mp hcross
  rw [pair_i, pair_i] at hdi
  rw [pair_j, pair_j] at hdj
  have bi : (stepVecI s + stepVecI t.inv
      - (stepVecI s.inv + stepVecI t'.inv)).natAbs ≤ 4 := by
    cases s <;> cases t <;> cases t' <;> decide
  have bj : (stepVecJ s + stepVecJ t.inv
      - (stepVecJ s.inv + stepVecJ t'.inv)).natAbs ≤ 4 := by
    cases s <;> cases t <;> cases t' <;> decide
  have hkey : stepVecI s + stepVecI t.inv = 0
      ∧ stepVecJ s + stepVecJ t.inv = 0 := by
    rcases dvd_le4_cases h11 bi hdi with hI | ⟨hE1, hI⟩ <;>
      rcases dvd_le4_cases h22 bj hdj with hJ | ⟨hE2, hJ⟩ <;>
        cases s <;> cases t <;> cases t' <;>
          simp only [Step.inv, stepVecI, stepVecJ] at hI hJ ⊢ <;> omega
  obtain ⟨hki, hkj⟩ := hkey
  rw [hw]
  refine (thin_gridEq P he12 [s, t.inv] []).mpr ?_
  rw [pair_i, pair_j, evalWordH_nil_i, evalWordH_nil_j]
  exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩

/-- **Diagonal classification, UNIFORM**: for non-parallel steps
`s, s'` (`s' ≠ s`, `s' ≠ s.inv`), a common neighbour of `S s` and
`S s'` is the root or the diagonal `S s · S s'`. -/
theorem thin_diag_root (P : Shape) (he12 : P.e12 = 0)
    (h11 : P.e11 = 3 ∨ 6 ≤ P.e11) (h22 : P.e22 = 3 ∨ 6 ≤ P.e22)
    {s s' : Step} (hne : s' ≠ s) (hnop : s' ≠ s.inv) (w : QC (gridOf P))
    (h1 : blackAdjC (gridOf P) w (evalStepC (gridOf P) s))
    (h2 : blackAdjC (gridOf P) w (evalStepC (gridOf P) s')) :
    w = 1 ∨ w = evalWordC (gridOf P) [s, s'] := by
  obtain ⟨t, hw⟩ := adj_solve_step (gridOf P) h1
  obtain ⟨t', hw'⟩ := adj_solve_step (gridOf P) h2
  have hcross : evalWordC (gridOf P) [s, t.inv]
      = evalWordC (gridOf P) [s', t'.inv] := by rw [← hw, ← hw']
  obtain ⟨hdi, hdj⟩ :=
    (thin_gridEq P he12 [s, t.inv] [s', t'.inv]).mp hcross
  rw [pair_i, pair_i] at hdi
  rw [pair_j, pair_j] at hdj
  have bi : (stepVecI s + stepVecI t.inv
      - (stepVecI s' + stepVecI t'.inv)).natAbs ≤ 4 := by
    cases s <;> cases s' <;> cases t <;> cases t' <;> decide
  have bj : (stepVecJ s + stepVecJ t.inv
      - (stepVecJ s' + stepVecJ t'.inv)).natAbs ≤ 4 := by
    cases s <;> cases s' <;> cases t <;> cases t' <;> decide
  have hval : (stepVecI s + stepVecI t.inv = 0
        ∧ stepVecJ s + stepVecJ t.inv = 0)
      ∨ (stepVecI s + stepVecI t.inv = stepVecI s + stepVecI s'
        ∧ stepVecJ s + stepVecJ t.inv = stepVecJ s + stepVecJ s') := by
    rcases dvd_le4_cases h11 bi hdi with hI | ⟨_, hI⟩ <;>
      rcases dvd_le4_cases h22 bj hdj with hJ | ⟨_, hJ⟩ <;>
        cases s <;> cases s' <;> cases t <;> cases t' <;>
          first
            | exact absurd rfl hne
            | exact absurd rfl hnop
            | (simp only [Step.inv, stepVecI, stepVecJ] at hI hJ ⊢; omega)
            | (simp only [Step.inv, stepVecI, stepVecJ]; decide)
            | (simp only [Step.inv, stepVecI, stepVecJ] at hI hJ ⊢; decide)
  rcases hval with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · left
    rw [hw]
    refine (thin_gridEq P he12 [s, t.inv] []).mpr ?_
    rw [pair_i, pair_j, evalWordH_nil_i, evalWordH_nil_j]
    exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
  · right
    rw [hw]
    refine (thin_gridEq P he12 [s, t.inv] [s, s']).mpr ?_
    rw [pair_i, pair_j, pair_i, pair_j]
    exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩


/-! ### Based (left-translated) classifiers -/

theorem based_thin_opp (P : Shape) (he12 : P.e12 = 0)
    (h11 : P.e11 = 3 ∨ 6 ≤ P.e11) (h22 : P.e22 = 3 ∨ 6 ≤ P.e22)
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
  have h0 := thin_opp_root P he12 h11 h22 s (invC v * w) e1 e2
  calc w = 1 * w := (one_mul' w).symm
    _ = (v * invC v) * w := by rw [mul_invC]
    _ = v * (invC v * w) := mul_assoc' _ _ _
    _ = v * 1 := by rw [h0]
    _ = v := mul_one' v

theorem based_thin_diag (P : Shape) (he12 : P.e12 = 0)
    (h11 : P.e11 = 3 ∨ 6 ≤ P.e11) (h22 : P.e22 = 3 ∨ 6 ≤ P.e22)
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
  rcases thin_diag_root P he12 h11 h22 hne hnop (invC v * w) e1 e2 with h0 | h0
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


/-! ### Thin rigidity (port of the plane5 induction) -/

/-- The diagonal is not the basepoint (thin). -/
theorem thin_diag_ne_one (P : Shape) (he12 : P.e12 = 0)
    (h11 : 3 ≤ P.e11) (h22 : 3 ≤ P.e22) {a b : Step}
    (hb : b ≠ a.inv) : evalWordC (gridOf P) [a, b] ≠ 1 := by
  intro h
  have h' : evalWordC (gridOf P) [a, b] = evalWordC (gridOf P) [] := h
  obtain ⟨hpi, hpj⟩ := (thin_gridEq P he12 [a, b] []).mp h'
  have hbi : (((evalWordH [a, b]).i) - (evalWordH ([] : Word)).i).natAbs ≤ 2 := by
    rw [pair_i, evalWordH_nil_i]; cases a <;> cases b <;> decide
  have hbj : (((evalWordH [a, b]).j) - (evalWordH ([] : Word)).j).natAbs ≤ 2 := by
    rw [pair_j, evalWordH_nil_j]; cases a <;> cases b <;> decide
  have hi0 := dvd_small_zero h11 hbi hpi
  have hj0 := dvd_small_zero h22 hbj hpj
  rw [pair_i, evalWordH_nil_i] at hi0
  rw [pair_j, evalWordH_nil_j] at hj0
  cases a <;> cases b <;> simp [stepVecI, stepVecJ, Step.inv] at hi0 hj0 hb

theorem thin_root_signedPerm (P : Shape) (he12 : P.e12 = 0)
    (h11 : P.e11 = 3 ∨ 6 ≤ P.e11) (h22 : P.e22 = 3 ∨ 6 ≤ P.e22)
    (φ : BlackAutC (gridOf P)) (hroot : φ.toFun 1 = 1) :
    ∃ σ : SignedPerm, ∀ s : Step,
      φ.toFun (evalStepC (gridOf P) s) = evalStepC (gridOf P) (σ.act s) := by
  have h11a : 3 ≤ P.e11 := by rcases h11 with h | h <;> omega
  have h22a : 3 ≤ P.e22 := by rcases h22 with h | h <;> omega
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
    exact if hst : s = t then hst else absurd h3 (thin_step_ne P h11a h22a hst)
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
      have h0 := thin_opp_root P he12 h11 h22 s (φ.invFun w) hb1 hb2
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
      exact thin_diag_ne_one P he12 h11a h22a hcase (huniq _ hD1 hD2)
  obtain ⟨σ, hσ⟩ := signedPerm_of_table f hinj hinv
  exact ⟨σ, fun s => by rw [hfval s, hσ s]⟩


theorem thin_additivity (P : Shape) (he12 : P.e12 = 0)
    (h11 : P.e11 = 3 ∨ 6 ≤ P.e11) (h22 : P.e22 = 3 ∨ 6 ≤ P.e22)
    (φ : BlackAutC (gridOf P)) (hroot : φ.toFun 1 = 1)
    (σ : SignedPerm)
    (hσ : ∀ s, φ.toFun (evalStepC (gridOf P) s) = evalStepC (gridOf P) (σ.act s)) :
    ∀ n : Nat, ∀ w : Word, w.length ≤ n → ∀ s : Step,
      φ.toFun (evalWordC (gridOf P) w * evalStepC (gridOf P) s)
        = φ.toFun (evalWordC (gridOf P) w) * evalStepC (gridOf P) (σ.act s) := by
  have h11a : 3 ≤ P.e11 := by rcases h11 with h | h <;> omega
  have h22a : 3 ≤ P.e22 := by rcases h22 with h | h <;> omega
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
        have hDv := based_thin_opp P he12 h11 h22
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
        rcases based_thin_diag P he12 h11 h22 (φ.toFun (evalWordC (gridOf P) w'))
          hperp1 hperp2 _ himg1 himg2 with hX | hDiag
        · -- excluded: φ(v·S s) = φ(v')
          exfalso
          have h2 := φ.injective hX
          have h3 : evalWordC (gridOf P) w' * evalStepC (gridOf P) s₀
              * evalStepC (gridOf P) s = evalWordC (gridOf P) w' := by
            rw [← hsnoc]
            exact h2
          exact hbk (thin_two_step_eq_base P he12 h11a h22a _ h3)
        · rw [hDiag, evalWordC_pair, ← mul_assoc', ← hv]


/-! ### The thin grid step law -/

/-- **The thin grid step law** (`GridStepLaw` for the thin cylinders):
a rooted automorphism advances every edge by its root signed
permutation. -/
theorem thin_gridStepLaw (P : Shape) (he12 : P.e12 = 0)
    (h11 : P.e11 = 3 ∨ 6 ≤ P.e11) (h22 : P.e22 = 3 ∨ 6 ≤ P.e22)
    (F : BlackAutC (gridOf P)) (hroot : F.toFun 1 = 1) :
    ∃ σ : SignedPerm, ∀ (g : QC (gridOf P)) (s : Step),
      F.toFun (g * evalStepC (gridOf P) s)
        = F.toFun g * evalStepC (gridOf P) (σ.act s) := by
  obtain ⟨σ, hσ⟩ := thin_root_signedPerm P he12 h11 h22 F hroot
  refine ⟨σ, fun g s => ?_⟩
  obtain ⟨w, rfl⟩ := exists_word_grid P g
  exact thin_additivity P he12 h11 h22 F hroot σ hσ w.length w (Nat.le_refl _) s


end QC

end Census
