/-
# Census.M3Red — the m = 3 classification and red-layer assembly (M3-3c)

Implements the G1-APPROVED M3-3c design (consult
`20260612-m3-3c-g1-*`): bounded shapes are their own certificate
rows (covers-certificates + `shape_ext` dispatch); unbounded shapes
transfer their root iff along `sameKernelL 10` to in-regime
reference rows (witness-transfer with window forcing — the P4b
`sameKernel8_*` pattern); assembly through the based iff to

    fiber_pres_m3 : at m = 3 every black automorphism moves central
    powers to central powers.

The regimes (e22 ≥ 30 for e11 = 3 — below that the second bounded
box absorbs all window overlaps; G1 finding 1): S1 (e12 ∈ {0,3,6}),
S2 (e12 ∈ {e22−6, e22−3}), S3 (|2e12 − e22| ≤ 4), S4 (3e12 ∈
{e22, 2e22}), S5 generic-else; e11 = 6 and 9 single-row columns at
e22 ≥ 15; the row-free e11 ≥ 12 columns; the global generic regime
(no noncentral ℓ¹ ≤ 10 vectors — the central column stays, G1
finding 3).
-/

import Census.M3Cert
import Census.Descent

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-- Robust linear closer: omega after product normalization. -/
macro "linOmega" : tactic =>
  `(tactic| first
      | omega
      | (simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
          Int.one_mul, Int.neg_mul, Int.mul_one, Int.mul_assoc,
          Int.neg_neg]
         <;> omega))

/-! ### Shape extensionality and central words -/

theorem shape_ext {P P' : Shape} (h11 : P.e11 = P'.e11)
    (h12 : P.e12 = P'.e12) (h22 : P.e22 = P'.e22) (hm : P.m = P'.m)
    (ht1 : P.t1 = P'.t1) (ht2 : P.t2 = P'.t2) : P = P' := by
  cases P
  cases P'
  simp only at h11 h12 h22 hm ht1 ht2
  subst h11
  subst h12
  subst h22
  subst hm
  subst ht1
  subst ht2
  rfl

theorem evalWordC_wordZ_eq (P : Shape) :
    evalWordC P [Step.Ap, Step.Cp, Step.Am, Step.Cm] = zC P := by
  rw [evalWordC_eq, evalWordH_wordZ]
  rfl

theorem evalWordC_wordZinv_eq (P : Shape) :
    evalWordC P [Step.Cp, Step.Ap, Step.Cm, Step.Am] = invC (zC P) := by
  rw [evalWordC_eq, evalWordH_wordZinv, invC_zC_eq]

/-! ### Window-forcing helpers -/

/-- A residue `b·n + c` confined to a window narrower than `n` forces
`b = 0`. -/
theorem int_b_zero_of_window {b c : Int} {n W : Nat}
    (hn : (b * (n : Int) + c).natAbs ≤ W) (hcW : c.natAbs + W < n) :
    b = 0 := by
  rcases Decidable.em (b = 0) with h0 | h0
  · exact h0
  · exfalso
    have hb1 : 1 ≤ b.natAbs := by
      rcases Decidable.em (b.natAbs = 0) with hz | hz
      · exact absurd (Int.natAbs_eq_zero.mp hz) h0
      · linOmega
    have habs : (b * (n : Int)).natAbs = b.natAbs * n := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have htri := Int.natAbs_add_le (b * (n : Int)) c
    have htri2 : (b * (n : Int)).natAbs
        ≤ (b * (n : Int) + c).natAbs + c.natAbs := by
      have h := Int.natAbs_add_le (b * (n : Int) + c) (-c)
      have hsimp : b * (n : Int) + c + -c = b * (n : Int) := by linOmega
      rw [hsimp] at h
      have hnc : (-c).natAbs = c.natAbs := Int.natAbs_neg c
      linOmega
    have : b.natAbs * n ≤ W + c.natAbs := by linOmega
    have : 1 * n ≤ b.natAbs * n := Nat.mul_le_mul_right n hb1
    linOmega

/-- `|a| ≤ K` from `|a·n| ≤ K·n`-style window bounds. -/
theorem int_a_natAbs_le {a : Int} {n B : Nat}
    (hn : 0 < n) (h : (a * (n : Int)).natAbs ≤ B) :
    a.natAbs ≤ B / n := by
  have habs : (a * (n : Int)).natAbs = a.natAbs * n := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [habs] at h
  exact Nat.le_div_iff_mul_le hn |>.mpr h

/-! ### The witness-transfer sameKernelL lemmas

Each regime lemma proves `sameKernelL 10 P R` for an in-regime
reference `R` with the SAME `(t1, t2)`: the window arithmetic forces
the same `(a, b)`-witness support on both sides, so the character
data transfers verbatim (only the `m = 3` cast moves). -/

/-- The central-character transfer when the `(a, b)`-witness is
reused verbatim. -/
theorem memN_same_witness {P R : Shape} (h3 : P.m = 3) (h3R : R.m = 3)
    (ht1 : R.t1 = P.t1) (ht2 : R.t2 = P.t2) {d : H} {a b : Int}
    (hi : d.i = a * (R.e11 : Int))
    (hj : d.j = a * (R.e12 : Int) + b * (R.e22 : Int))
    (hk : (P.m : Int) ∣ (d.k - (a * (P.t1 : Int) + b * (P.t2 : Int)))) :
    memN R d := by
  refine ⟨a, b, hi, hj, ?_⟩
  rw [h3R, ht1, ht2]
  rw [h3] at hk
  exact hk

/-- GENERIC regime: no noncentral ℓ¹ ≤ 10 vectors on either side
(the central column transfers; G1 finding 3). -/
theorem sameKernelL_gen {P R : Shape} (h3 : P.m = 3) (h3R : R.m = 3)
    (ht1 : R.t1 = P.t1) (ht2 : R.t2 = P.t2)
    (hgenP : ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (P.e11 : Int) →
      d.j = a * (P.e12 : Int) + b * (P.e22 : Int) → a = 0 ∧ b = 0)
    (hgenR : ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (R.e11 : Int) →
      d.j = a * (R.e12 : Int) + b * (R.e22 : Int) → a = 0 ∧ b = 0) :
    sameKernelL 10 P R := by
  intro d hl
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    obtain ⟨rfl, rfl⟩ := hgenP a b d hl hi hj
    exact memN_same_witness h3 h3R ht1 ht2
      (by rw [hi]; linOmega) (by rw [hj]; linOmega) hk
  · rintro ⟨a, b, hi, hj, hk⟩
    obtain ⟨rfl, rfl⟩ := hgenR a b d hl hi hj
    refine ⟨0, 0, by rw [hi]; linOmega, by rw [hj]; linOmega, ?_⟩
    rw [h3]
    rw [h3R, ht1, ht2] at hk
    exact hk

/-- Row-freeness of the `i`-rows for `e11 ≥ 12`. -/
theorem a_zero_of_e11_big {P : Shape} (h11 : 12 ≤ P.e11) {a : Int}
    {d : H} (hl : d.i.natAbs ≤ 10) (hi : d.i = a * (P.e11 : Int)) :
    a = 0 := by
  apply int_b_zero_of_window (c := 0) (n := P.e11) (W := 10)
  · rw [Int.add_zero, ← hi]
    exact hl
  · show (0 : Int).natAbs + 10 < P.e11
    have : (0 : Int).natAbs = 0 := rfl
    linOmega

/-- Column-freeness of the `j`-column for `e22 ≥ 12` (given `a = 0`). -/
theorem b_zero_of_e22_big {P : Shape} (h22 : 12 ≤ P.e22) {b : Int}
    {d : H} (hl : d.j.natAbs ≤ 10)
    (hj : d.j = 0 * (P.e12 : Int) + b * (P.e22 : Int)) : b = 0 := by
  apply int_b_zero_of_window (c := 0) (n := P.e22) (W := 10)
  · have hj' : d.j = b * (P.e22 : Int) := by linOmega
    rw [Int.add_zero, ← hj']
    exact hl
  · show (0 : Int).natAbs + 10 < P.e22
    have : (0 : Int).natAbs = 0 := rfl
    linOmega

/-- COLUMN regime (`e11 ≥ 12`, shared `e22 ≤ 9` data): only the
`a = 0` column, identical on both sides. -/
theorem sameKernelL_col {P R : Shape} (h3 : P.m = 3) (h3R : R.m = 3)
    (ht1 : R.t1 = P.t1) (ht2 : R.t2 = P.t2) (he22 : R.e22 = P.e22)
    (h11P : 12 ≤ P.e11) (h11R : 12 ≤ R.e11) :
    sameKernelL 10 P R := by
  intro d hl
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    have ha : a = 0 := a_zero_of_e11_big h11P (by linOmega) hi
    subst ha
    refine memN_same_witness h3 h3R ht1 ht2 (by rw [hi]; linOmega) ?_ hk
    rw [he22]
    linOmega
  · rintro ⟨a, b, hi, hj, hk⟩
    have ha : a = 0 := a_zero_of_e11_big h11R (by linOmega) hi
    subst ha
    refine ⟨0, b, by rw [hi]; linOmega, by rw [← he22]; linOmega, ?_⟩
    rw [h3]
    rw [h3R, ht1, ht2] at hk
    exact hk

/-- Support forcing for the single-row columns: `e11 ∈ {6, 9}` with
window `≤ 10 − e11 < e11`, so `a ∈ {0, ±1}`; `e22 ≥ 15` then forces
`b` per row. The regime data: `a = ±1` carries `j = ±j₀` with
`b = ∓bsh` (j₀ and the b-shift shared by P and R). -/
theorem sameKernelL_onerow {P R : Shape} (h3 : P.m = 3) (h3R : R.m = 3)
    (ht1 : R.t1 = P.t1) (ht2 : R.t2 = P.t2)
    (hrowP : ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (P.e11 : Int) →
      d.j = a * (P.e12 : Int) + b * (P.e22 : Int) →
      (a = 0 ∧ b = 0) ∨ ∃ s : Int, (s = 1 ∨ s = -1) ∧ a = s ∧
        ∃ j₀ bP : Int, d.j = s * j₀ ∧ b = s * bP ∧
          j₀ = (P.e12 : Int) + bP * (P.e22 : Int)
            ∧ j₀ = (R.e12 : Int) + bP * (R.e22 : Int)
            ∧ d.i = s * (R.e11 : Int))
    (hrowR : ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (R.e11 : Int) →
      d.j = a * (R.e12 : Int) + b * (R.e22 : Int) →
      (a = 0 ∧ b = 0) ∨ ∃ s : Int, (s = 1 ∨ s = -1) ∧ a = s ∧
        ∃ j₀ bR : Int, d.j = s * j₀ ∧ b = s * bR ∧
          j₀ = (R.e12 : Int) + bR * (R.e22 : Int)
            ∧ j₀ = (P.e12 : Int) + bR * (P.e22 : Int)
            ∧ d.i = s * (P.e11 : Int)) :
    sameKernelL 10 P R := by
  intro d hl
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    rcases hrowP a b d hl hi hj with ⟨rfl, rfl⟩ | ⟨s, hs, rfl, j₀, bP, hdj, rfl, hP0, hR0, hiR⟩
    · exact memN_same_witness h3 h3R ht1 ht2 (by rw [hi]; linOmega)
        (by linOmega) hk
    · refine memN_same_witness h3 h3R ht1 ht2 hiR ?_ hk
      rcases hs with rfl | rfl
      · rw [hdj, hR0]
        linOmega
      · rw [hdj, hR0]
        linOmega
  · rintro ⟨a, b, hi, hj, hk⟩
    rcases hrowR a b d hl hi hj with ⟨rfl, rfl⟩ | ⟨s, hs, rfl, j₀, bR, hdj, rfl, hR0, hP0, hiP⟩
    · refine ⟨0, 0, by rw [hi]; linOmega, by linOmega, ?_⟩
      rw [h3]
      rw [h3R, ht1, ht2] at hk
      exact hk
    · refine ⟨a, a * bR, hiP, ?_, ?_⟩
      · rcases hs with rfl | rfl
        · rw [hdj, hP0]
          linOmega
        · rw [hdj, hP0]
          linOmega
      · rw [h3]
        rw [h3R, ht1, ht2] at hk
        exact hk

/-- AXIS regime (`e12 = 0` on both sides, same `e11`, `e22 ≥ 15`):
all rows sit at `j = 0` with `b = 0`. Covers `(3,0,·)`, `(6,0,·)`,
`(9,0,·)` at large `e22` in one stroke. -/
theorem sameKernelL_axis {P R : Shape} (h3 : P.m = 3) (h3R : R.m = 3)
    (ht1 : R.t1 = P.t1) (ht2 : R.t2 = P.t2) (he11 : R.e11 = P.e11)
    (he12P : P.e12 = 0) (he12R : R.e12 = 0)
    (h22P : 15 ≤ P.e22) (h22R : 15 ≤ R.e22) :
    sameKernelL 10 P R := by
  intro d hl
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    have hb : b = 0 := by
      apply int_b_zero_of_window (c := 0) (n := P.e22) (W := 10)
      · have hj' : d.j = b * (P.e22 : Int) := by
          rw [hj, he12P]
          linOmega
        rw [Int.add_zero, ← hj']
        linOmega
      · show (0 : Int).natAbs + 10 < P.e22
        have h0 : (0 : Int).natAbs = 0 := rfl
        linOmega
    subst hb
    refine memN_same_witness h3 h3R ht1 ht2 (by rw [hi, he11]) ?_ hk
    rw [hj, he12P, he12R]
    linOmega
  · rintro ⟨a, b, hi, hj, hk⟩
    have hb : b = 0 := by
      apply int_b_zero_of_window (c := 0) (n := R.e22) (W := 10)
      · have hj' : d.j = b * (R.e22 : Int) := by
          rw [hj, he12R]
          linOmega
        rw [Int.add_zero, ← hj']
        linOmega
      · show (0 : Int).natAbs + 10 < R.e22
        have h0 : (0 : Int).natAbs = 0 := rfl
        linOmega
    subst hb
    refine ⟨a, 0, by rw [hi, ← he11], ?_, ?_⟩
    · rw [hj, he12P, he12R]
      linOmega
    · rw [h3]
      rw [h3R, ht1, ht2] at hk
      exact hk

/-! ### Per-regime row forcing (symmetric in the two shapes) -/

/-- Row forcing, S2 (`e12 = e22 − c`, `c ∈ {3, 6}`, `e22 ≥ 30`):
the only rows are `a = ±1`, `b = ∓1`, `j = ∓c`. Stated for an
ordered pair `(X, Y)` of in-regime shapes so one proof serves both
transfer directions. -/
theorem rowforce_S2 {X Y : Shape} {c : Nat}
    (hc : c = 3 ∨ c = 6)
    (hX11 : X.e11 = 3) (hX22 : 30 ≤ X.e22) (hXe : X.e12 + c = X.e22)
    (hY11 : Y.e11 = 3) (_hY22 : 30 ≤ Y.e22) (hYe : Y.e12 + c = Y.e22) :
    ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (X.e11 : Int) →
      d.j = a * (X.e12 : Int) + b * (X.e22 : Int) →
      (a = 0 ∧ b = 0) ∨ ∃ s : Int, (s = 1 ∨ s = -1) ∧ a = s ∧
        ∃ j₀ bs : Int, d.j = s * j₀ ∧ b = s * bs ∧
          j₀ = (X.e12 : Int) + bs * (X.e22 : Int)
            ∧ j₀ = (Y.e12 : Int) + bs * (Y.e22 : Int)
            ∧ d.i = s * (Y.e11 : Int) := by
  intro a b d hl hi hj
  have ha3 : a.natAbs ≤ 3 := by
    have : (a * (X.e11 : Int)).natAbs ≤ 10 := by rw [← hi]; linOmega
    rw [Int.natAbs_mul, Int.natAbs_natCast, hX11] at this
    linOmega
  have hacase : a = 0 ∨ a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 ∨ a = 3 ∨ a = -3 := by
    linOmega
  -- the j-window per |a|: |d.j| ≤ 10 − 3|a|
  have hwin : d.j.natAbs ≤ 10 - a.natAbs * 3 := by
    have hia : d.i.natAbs = a.natAbs * 3 := by
      rw [hi, Int.natAbs_mul, Int.natAbs_natCast, hX11]
    linOmega
  rcases hacase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- a = 0: j = b e22, window 10 < 30 forces b = 0
    left
    refine ⟨rfl, ?_⟩
    apply int_b_zero_of_window (c := 0) (n := X.e22) (W := 10)
    · have hj' : d.j = b * (X.e22 : Int) := by rw [hj]; linOmega
      rw [Int.add_zero, ← hj']
      linOmega
    · show (0 : Int).natAbs + 10 < X.e22
      have h0 : (0 : Int).natAbs = 0 := rfl
      linOmega
  · -- a = 1: j = e12 + b e22 = (b+1) e22 − c: window 7 forces b = −1
    right
    have hb : b + 1 = 0 := by
      apply int_b_zero_of_window (c := -(c : Int)) (n := X.e22) (W := 7)
      · have hj' : (b + 1) * (X.e22 : Int) + -(c : Int) = d.j := by
          rw [hj]
          have : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
            have := hXe
            linOmega
          rw [this]
          linOmega
        rw [hj']
        linOmega
      · have hcv : (-(c : Int)).natAbs = c := by
          rw [Int.natAbs_neg, Int.natAbs_natCast]
        linOmega
    refine ⟨1, Or.inl rfl, rfl, -(c : Int), -1, ?_, by linOmega, ?_, ?_, ?_⟩
    · rw [hj]
      have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
        have := hXe; linOmega
      rw [h12]
      have hbv : b = -1 := by linOmega
      rw [hbv]
      linOmega
    · have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
        have := hXe; linOmega
      rw [h12]
      linOmega
    · have h12 : (Y.e12 : Int) = (Y.e22 : Int) - (c : Int) := by
        have := hYe; linOmega
      rw [h12]
      linOmega
    · rw [hi, hX11, hY11]
  · -- a = −1: mirror
    right
    have hb : b - 1 = 0 := by
      apply int_b_zero_of_window (c := (c : Int)) (n := X.e22) (W := 7)
      · have hj' : (b - 1) * (X.e22 : Int) + (c : Int) = d.j := by
          rw [hj]
          have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
            have := hXe; linOmega
          rw [h12]
          linOmega
        rw [hj']
        linOmega
      · have hcv : ((c : Int)).natAbs = c := Int.natAbs_natCast c
        linOmega
    refine ⟨-1, Or.inr rfl, rfl, -(c : Int), -1, ?_, by linOmega, ?_, ?_, ?_⟩
    · rw [hj]
      have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
        have := hXe; linOmega
      rw [h12]
      have hbv : b = 1 := by linOmega
      rw [hbv]
      linOmega
    · have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
        have := hXe; linOmega
      rw [h12]
      linOmega
    · have h12 : (Y.e12 : Int) = (Y.e22 : Int) - (c : Int) := by
        have := hYe; linOmega
      rw [h12]
      linOmega
    · rw [hi, hX11, hY11]
  · -- a = 2: j = 2(e22 − c) + b e22 = (b+2) e22 − 2c, window 4: kill
    exfalso
    have hb : b + 2 = 0 := by
      apply int_b_zero_of_window (c := -(2 * (c : Int))) (n := X.e22) (W := 4)
      · have hj' : (b + 2) * (X.e22 : Int) + -(2 * (c : Int)) = d.j := by
          rw [hj]
          have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
            have := hXe; linOmega
          rw [h12]
          linOmega
        rw [hj']
        linOmega
      · have hcv : (-(2 * (c : Int))).natAbs = 2 * c := by
          rw [Int.natAbs_neg]
          rcases hc with rfl | rfl <;> rfl
        linOmega
    -- then j = −2c with |−2c| ≥ 6 > 4
    have hjv : d.j = -(2 * (c : Int)) := by
      rw [hj]
      have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
        have := hXe; linOmega
      rw [h12]
      have hbv : b = -2 := by linOmega
      rw [hbv]
      linOmega
    have : d.j.natAbs = 2 * c := by
      rw [hjv, Int.natAbs_neg]
      rcases hc with rfl | rfl <;> rfl
    linOmega
  · -- a = −2: mirror kill
    exfalso
    have hb : b - 2 = 0 := by
      apply int_b_zero_of_window (c := (2 * (c : Int))) (n := X.e22) (W := 4)
      · have hj' : (b - 2) * (X.e22 : Int) + (2 * (c : Int)) = d.j := by
          rw [hj]
          have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
            have := hXe; linOmega
          rw [h12]
          linOmega
        rw [hj']
        linOmega
      · have hcv : ((2 * (c : Int))).natAbs = 2 * c := by
          rcases hc with rfl | rfl <;> rfl
        linOmega
    have hjv : d.j = (2 * (c : Int)) := by
      rw [hj]
      have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
        have := hXe; linOmega
      rw [h12]
      have hbv : b = 2 := by linOmega
      rw [hbv]
      linOmega
    have : d.j.natAbs = 2 * c := by
      rw [hjv]
      rcases hc with rfl | rfl <;> rfl
    linOmega
  · -- a = 3: j = (b+3) e22 − 3c, window 1: kill
    exfalso
    have hb : b + 3 = 0 := by
      apply int_b_zero_of_window (c := -(3 * (c : Int))) (n := X.e22) (W := 1)
      · have hj' : (b + 3) * (X.e22 : Int) + -(3 * (c : Int)) = d.j := by
          rw [hj]
          have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
            have := hXe; linOmega
          rw [h12]
          linOmega
        rw [hj']
        linOmega
      · have hcv : (-(3 * (c : Int))).natAbs = 3 * c := by
          rw [Int.natAbs_neg]
          rcases hc with rfl | rfl <;> rfl
        linOmega
    have hjv : d.j = -(3 * (c : Int)) := by
      rw [hj]
      have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
        have := hXe; linOmega
      rw [h12]
      have hbv : b = -3 := by linOmega
      rw [hbv]
      linOmega
    have : d.j.natAbs = 3 * c := by
      rw [hjv, Int.natAbs_neg]
      rcases hc with rfl | rfl <;> rfl
    linOmega
  · -- a = −3: mirror kill
    exfalso
    have hb : b - 3 = 0 := by
      apply int_b_zero_of_window (c := (3 * (c : Int))) (n := X.e22) (W := 1)
      · have hj' : (b - 3) * (X.e22 : Int) + (3 * (c : Int)) = d.j := by
          rw [hj]
          have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
            have := hXe; linOmega
          rw [h12]
          linOmega
        rw [hj']
        linOmega
      · have hcv : ((3 * (c : Int))).natAbs = 3 * c := by
          rcases hc with rfl | rfl <;> rfl
        linOmega
    have hjv : d.j = (3 * (c : Int)) := by
      rw [hj]
      have h12 : (X.e12 : Int) = (X.e22 : Int) - (c : Int) := by
        have := hXe; linOmega
      rw [h12]
      have hbv : b = 3 := by linOmega
      rw [hbv]
      linOmega
    have : d.j.natAbs = 3 * c := by
      rw [hjv]
      rcases hc with rfl | rfl <;> rfl
    linOmega

/-- Row forcing, S1 nonzero (`e12 = e ∈ {3, 6}` shared, `e22 ≥ 30`):
the only rows are `a = ±1`, `b = 0`, `j = ±e12`. -/
theorem rowforce_S1nz {X Y : Shape} {e : Nat}
    (he : e = 3 ∨ e = 6)
    (hX11 : X.e11 = 3) (hX22 : 30 ≤ X.e22) (hXe : X.e12 = e)
    (hY11 : Y.e11 = 3) (_hY22 : 30 ≤ Y.e22) (hYe : Y.e12 = e) :
    ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (X.e11 : Int) →
      d.j = a * (X.e12 : Int) + b * (X.e22 : Int) →
      (a = 0 ∧ b = 0) ∨ ∃ s : Int, (s = 1 ∨ s = -1) ∧ a = s ∧
        ∃ j₀ bs : Int, d.j = s * j₀ ∧ b = s * bs ∧
          j₀ = (X.e12 : Int) + bs * (X.e22 : Int)
            ∧ j₀ = (Y.e12 : Int) + bs * (Y.e22 : Int)
            ∧ d.i = s * (Y.e11 : Int) := by
  intro a b d hl hi hj
  have ha3 : a.natAbs ≤ 3 := by
    have h10 : (a * (X.e11 : Int)).natAbs ≤ 10 := by rw [← hi]; linOmega
    rw [Int.natAbs_mul, Int.natAbs_natCast, hX11] at h10
    linOmega
  have hia : d.i.natAbs = a.natAbs * 3 := by
    rw [hi, Int.natAbs_mul, Int.natAbs_natCast, hX11]
  have hwin : d.j.natAbs ≤ 10 - a.natAbs * 3 := by linOmega
  have hev : e ≤ 6 := by rcases he with rfl | rfl <;> linOmega
  have hbzero : b = 0 := by
    apply int_b_zero_of_window (c := a * (X.e12 : Int)) (n := X.e22)
      (W := 10)
    · have hj' : b * (X.e22 : Int) + a * (X.e12 : Int) = d.j := by
        rw [hj]
        linOmega
      rw [hj']
      linOmega
    · have hcb : (a * (X.e12 : Int)).natAbs ≤ 18 := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, hXe]
        have h1 : a.natAbs * e ≤ 3 * e := Nat.mul_le_mul_right e ha3
        linOmega
      linOmega
  subst hbzero
  have hjv : d.j = a * (e : Int) := by
    rw [hj, hXe]
    linOmega
  have hacase : a = 0 ∨ a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 ∨ a = 3 ∨ a = -3 := by
    linOmega
  rcases hacase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · right
    refine ⟨1, Or.inl rfl, rfl, (e : Int), 0, by linOmega, by linOmega, ?_, ?_, ?_⟩
    · rw [hXe]; linOmega
    · rw [hYe]; linOmega
    · rw [hi, hX11, hY11]
  · right
    refine ⟨-1, Or.inr rfl, rfl, (e : Int), 0, by linOmega, by linOmega, ?_, ?_, ?_⟩
    · rw [hXe]; linOmega
    · rw [hYe]; linOmega
    · rw [hi, hX11, hY11]
  · exfalso
    have : d.j.natAbs = 2 * e := by
      rw [hjv]
      rcases he with rfl | rfl <;> rfl
    linOmega
  · exfalso
    have : d.j.natAbs = 2 * e := by
      have hjv2 : d.j = -(2 * (e : Int)) := by linOmega
      rw [hjv2, Int.natAbs_neg]
      rcases he with rfl | rfl <;> rfl
    linOmega
  · exfalso
    have : d.j.natAbs = 3 * e := by
      rw [hjv]
      rcases he with rfl | rfl <;> rfl
    linOmega
  · exfalso
    have : d.j.natAbs = 3 * e := by
      have hjv2 : d.j = -(3 * (e : Int)) := by linOmega
      rw [hjv2, Int.natAbs_neg]
      rcases he with rfl | rfl <;> rfl
    linOmega

/-- Row forcing, the `e11 = 6` shifted column (`e12 = e22 − 3`,
`e22 ≥ 15`): only `a = ±1`, `b = ∓1`, `j = ∓3`. -/
theorem rowforce_col6 {X Y : Shape}
    (hX11 : X.e11 = 6) (hX22 : 15 ≤ X.e22) (hXe : X.e12 + 3 = X.e22)
    (hY11 : Y.e11 = 6) (_hY22 : 15 ≤ Y.e22) (hYe : Y.e12 + 3 = Y.e22) :
    ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (X.e11 : Int) →
      d.j = a * (X.e12 : Int) + b * (X.e22 : Int) →
      (a = 0 ∧ b = 0) ∨ ∃ s : Int, (s = 1 ∨ s = -1) ∧ a = s ∧
        ∃ j₀ bs : Int, d.j = s * j₀ ∧ b = s * bs ∧
          j₀ = (X.e12 : Int) + bs * (X.e22 : Int)
            ∧ j₀ = (Y.e12 : Int) + bs * (Y.e22 : Int)
            ∧ d.i = s * (Y.e11 : Int) := by
  intro a b d hl hi hj
  have ha1 : a.natAbs ≤ 1 := by
    have h10 : (a * (X.e11 : Int)).natAbs ≤ 10 := by rw [← hi]; linOmega
    rw [Int.natAbs_mul, Int.natAbs_natCast, hX11] at h10
    linOmega
  have hia : d.i.natAbs = a.natAbs * 6 := by
    rw [hi, Int.natAbs_mul, Int.natAbs_natCast, hX11]
  have hwin : d.j.natAbs ≤ 10 - a.natAbs * 6 := by linOmega
  have hacase : a = 0 ∨ a = 1 ∨ a = -1 := by linOmega
  rcases hacase with rfl | rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    apply int_b_zero_of_window (c := 0) (n := X.e22) (W := 10)
    · have hj' : d.j = b * (X.e22 : Int) := by rw [hj]; linOmega
      rw [Int.add_zero, ← hj']
      linOmega
    · show (0 : Int).natAbs + 10 < X.e22
      have h0 : (0 : Int).natAbs = 0 := rfl
      linOmega
  · right
    have hb : b + 1 = 0 := by
      apply int_b_zero_of_window (c := -3) (n := X.e22) (W := 4)
      · have hj' : (b + 1) * (X.e22 : Int) + -3 = d.j := by
          rw [hj]
          have h12 : (X.e12 : Int) = (X.e22 : Int) - 3 := by
            have := hXe; linOmega
          rw [h12]
          linOmega
        rw [hj']
        linOmega
      · show ((-3 : Int)).natAbs + 4 < X.e22
        have h3 : ((-3 : Int)).natAbs = 3 := rfl
        linOmega
    refine ⟨1, Or.inl rfl, rfl, -3, -1, ?_, by linOmega, ?_, ?_, ?_⟩
    · have h12 : (X.e12 : Int) = (X.e22 : Int) - 3 := by
        have := hXe; linOmega
      rw [hj, h12]
      have hbv : b = -1 := by linOmega
      rw [hbv]
      linOmega
    · have h12 : (X.e12 : Int) = (X.e22 : Int) - 3 := by
        have := hXe; linOmega
      rw [h12]
      linOmega
    · have h12 : (Y.e12 : Int) = (Y.e22 : Int) - 3 := by
        have := hYe; linOmega
      rw [h12]
      linOmega
    · rw [hi, hX11, hY11]
  · right
    have hb : b - 1 = 0 := by
      apply int_b_zero_of_window (c := 3) (n := X.e22) (W := 4)
      · have hj' : (b - 1) * (X.e22 : Int) + 3 = d.j := by
          rw [hj]
          have h12 : (X.e12 : Int) = (X.e22 : Int) - 3 := by
            have := hXe; linOmega
          rw [h12]
          linOmega
        rw [hj']
        linOmega
      · show ((3 : Int)).natAbs + 4 < X.e22
        have h3 : ((3 : Int)).natAbs = 3 := rfl
        linOmega
    refine ⟨-1, Or.inr rfl, rfl, -3, -1, ?_, by linOmega, ?_, ?_, ?_⟩
    · have h12 : (X.e12 : Int) = (X.e22 : Int) - 3 := by
        have := hXe; linOmega
      rw [hj, h12]
      have hbv : b = 1 := by linOmega
      rw [hbv]
      linOmega
    · have h12 : (X.e12 : Int) = (X.e22 : Int) - 3 := by
        have := hXe; linOmega
      rw [h12]
      linOmega
    · have h12 : (Y.e12 : Int) = (Y.e22 : Int) - 3 := by
        have := hYe; linOmega
      rw [h12]
      linOmega
    · rw [hi, hX11, hY11]

/-- Row forcing, the `e11 = 6` straight column (`e12 = 3`,
`e22 ≥ 15`): only `a = ±1`, `b = 0`, `j = ±3`. -/
theorem rowforce_col6straight {X Y : Shape}
    (hX11 : X.e11 = 6) (hX22 : 15 ≤ X.e22) (hXe : X.e12 = 3)
    (hY11 : Y.e11 = 6) (_hY22 : 15 ≤ Y.e22) (hYe : Y.e12 = 3) :
    ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (X.e11 : Int) →
      d.j = a * (X.e12 : Int) + b * (X.e22 : Int) →
      (a = 0 ∧ b = 0) ∨ ∃ s : Int, (s = 1 ∨ s = -1) ∧ a = s ∧
        ∃ j₀ bs : Int, d.j = s * j₀ ∧ b = s * bs ∧
          j₀ = (X.e12 : Int) + bs * (X.e22 : Int)
            ∧ j₀ = (Y.e12 : Int) + bs * (Y.e22 : Int)
            ∧ d.i = s * (Y.e11 : Int) := by
  intro a b d hl hi hj
  have ha1 : a.natAbs ≤ 1 := by
    have h10 : (a * (X.e11 : Int)).natAbs ≤ 10 := by rw [← hi]; linOmega
    rw [Int.natAbs_mul, Int.natAbs_natCast, hX11] at h10
    linOmega
  have hia : d.i.natAbs = a.natAbs * 6 := by
    rw [hi, Int.natAbs_mul, Int.natAbs_natCast, hX11]
  have hwin : d.j.natAbs ≤ 10 - a.natAbs * 6 := by linOmega
  have hbzero : b = 0 := by
    apply int_b_zero_of_window (c := a * (X.e12 : Int)) (n := X.e22)
      (W := 10)
    · have hj' : b * (X.e22 : Int) + a * (X.e12 : Int) = d.j := by
        rw [hj]
        linOmega
      rw [hj']
      linOmega
    · have hcb : (a * (X.e12 : Int)).natAbs ≤ 3 := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, hXe]
        have h1 : a.natAbs * 3 ≤ 1 * 3 := Nat.mul_le_mul_right 3 ha1
        linOmega
      linOmega
  subst hbzero
  have hjv : d.j = a * 3 := by
    rw [hj, hXe]
    linOmega
  have hacase : a = 0 ∨ a = 1 ∨ a = -1 := by linOmega
  rcases hacase with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · right
    refine ⟨1, Or.inl rfl, rfl, 3, 0, by linOmega, by linOmega, ?_, ?_, ?_⟩
    · rw [hXe]; linOmega
    · rw [hYe]; linOmega
    · rw [hi, hX11, hY11]
  · right
    refine ⟨-1, Or.inr rfl, rfl, 3, 0, by linOmega, by linOmega, ?_, ?_, ?_⟩
    · rw [hXe]; linOmega
    · rw [hYe]; linOmega
    · rw [hi, hX11, hY11]

/-- Row forcing, S3 (`2·e12 = e22 + δ`, `δ ∈ {−3, 0, 3}` shared,
`e22 ≥ 30`): only `a = ±2`, `b = ∓1`, `j = ±δ`. -/
theorem rowforce_S3 {X Y : Shape} {δ : Int}
    (hδ : δ = -3 ∨ δ = 0 ∨ δ = 3)
    (hX11 : X.e11 = 3) (hX22 : 30 ≤ X.e22)
    (hXe : 2 * (X.e12 : Int) = (X.e22 : Int) + δ)
    (hY11 : Y.e11 = 3) (_hY22 : 30 ≤ Y.e22)
    (hYe : 2 * (Y.e12 : Int) = (Y.e22 : Int) + δ) :
    ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (X.e11 : Int) →
      d.j = a * (X.e12 : Int) + b * (X.e22 : Int) →
      (a = 0 ∧ b = 0) ∨ ∃ s : Int, (s = 1 ∨ s = -1) ∧ a = 2 * s ∧
        ∃ j₀ bs : Int, d.j = s * j₀ ∧ b = s * bs ∧
          j₀ = 2 * (X.e12 : Int) + bs * (X.e22 : Int)
            ∧ j₀ = 2 * (Y.e12 : Int) + bs * (Y.e22 : Int)
            ∧ d.i = 2 * s * (Y.e11 : Int) := by
  intro a b d hl hi hj
  have ha3 : a.natAbs ≤ 3 := by
    have h10 : (a * (X.e11 : Int)).natAbs ≤ 10 := by rw [← hi]; linOmega
    rw [Int.natAbs_mul, Int.natAbs_natCast, hX11] at h10
    linOmega
  have hia : d.i.natAbs = a.natAbs * 3 := by
    rw [hi, Int.natAbs_mul, Int.natAbs_natCast, hX11]
  have hwin : d.j.natAbs ≤ 10 - a.natAbs * 3 := by linOmega
  -- e12 is large: 2 e12 = e22 + δ ⟹ e12 ≥ (30 − 3)/2
  have h12big : 13 ≤ (X.e12 : Int) ∧ 2 * (X.e12 : Int) ≤ (X.e22 : Int) + 3 := by
    constructor
    · rcases hδ with rfl | rfl | rfl <;> linOmega
    · rcases hδ with rfl | rfl | rfl <;> linOmega
  have hacase : a = 0 ∨ a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 ∨ a = 3 ∨ a = -3 := by
    linOmega
  rcases hacase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    apply int_b_zero_of_window (c := 0) (n := X.e22) (W := 10)
    · have hj' : d.j = b * (X.e22 : Int) := by rw [hj]; linOmega
      rw [Int.add_zero, ← hj']
      linOmega
    · show (0 : Int).natAbs + 10 < X.e22
      have h0 : (0 : Int).natAbs = 0 := rfl
      linOmega
  · -- a = 1: j = e12 + b e22; e12 ∈ [13, e22/2 + 1]: every b leaves
    -- |j| ≥ 12 > 7: kill
    exfalso
    -- candidate windows: b = 0: j = e12 ≥ 13; b = −1: j = e12 − e22
    --   = −(e22 − e12) with e22 − e12 ≥ e22/2 − 2 ≥ 13; others worse
    have hj' : d.j = (X.e12 : Int) + b * (X.e22 : Int) := by
      rw [hj]; linOmega
    have hwin7 : d.j.natAbs ≤ 7 := by linOmega
    rcases Decidable.em (0 ≤ b) with hb | hb
    · have : (X.e12 : Int) + b * (X.e22 : Int) ≥ 13 := by
        have hbe : b * (X.e22 : Int) ≥ 0 :=
          Int.mul_nonneg hb (by linOmega)
        linOmega
      linOmega
    · have hble : b ≤ -1 := by linOmega
      have : (X.e12 : Int) + b * (X.e22 : Int) ≤ -13 := by
        have hbe : b * (X.e22 : Int) ≤ -1 * (X.e22 : Int) := by
          apply Int.mul_le_mul_of_nonneg_right hble
          linOmega
        linOmega
      linOmega
  · exfalso
    have hj' : d.j = -(X.e12 : Int) + b * (X.e22 : Int) := by
      rw [hj]; linOmega
    have hwin7 : d.j.natAbs ≤ 7 := by linOmega
    rcases Decidable.em (b ≤ 0) with hb | hb
    · have : -(X.e12 : Int) + b * (X.e22 : Int) ≤ -13 := by
        have hbe : b * (X.e22 : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hb (by linOmega)
        linOmega
      linOmega
    · have hbge : 1 ≤ b := by linOmega
      have : -(X.e12 : Int) + b * (X.e22 : Int) ≥ 13 := by
        have hbe : b * (X.e22 : Int) ≥ 1 * (X.e22 : Int) := by
          apply Int.mul_le_mul_of_nonneg_right hbge
          linOmega
        linOmega
      linOmega
  · -- a = 2: j = 2 e12 + b e22 = (b+1) e22 + δ: window 4 ⟹ b = −1
    right
    have hb : b + 1 = 0 := by
      apply int_b_zero_of_window (c := δ) (n := X.e22) (W := 4)
      · have hj' : (b + 1) * (X.e22 : Int) + δ = d.j := by
          rw [hj]
          have h2e : 2 * (X.e12 : Int) = (X.e22 : Int) + δ := hXe
          linOmega
        rw [hj']
        linOmega
      · have hδv : δ.natAbs ≤ 3 := by
          rcases hδ with rfl | rfl | rfl <;> decide
        linOmega
    refine ⟨1, Or.inl rfl, by linOmega, δ, -1, ?_, by linOmega, ?_, ?_, ?_⟩
    · have hbv : b = -1 := by linOmega
      rw [hj, hbv]
      have h2e : 2 * (X.e12 : Int) = (X.e22 : Int) + δ := hXe
      linOmega
    · linOmega
    · linOmega
    · rw [hi, hX11, hY11]
      linOmega
  · right
    have hb : b - 1 = 0 := by
      apply int_b_zero_of_window (c := -δ) (n := X.e22) (W := 4)
      · have hj' : (b - 1) * (X.e22 : Int) + -δ = d.j := by
          rw [hj]
          have h2e : 2 * (X.e12 : Int) = (X.e22 : Int) + δ := hXe
          linOmega
        rw [hj']
        linOmega
      · have hδv : (-δ).natAbs ≤ 3 := by
          rcases hδ with rfl | rfl | rfl <;> decide
        linOmega
    refine ⟨-1, Or.inr rfl, by linOmega, δ, -1, ?_, by linOmega, ?_, ?_, ?_⟩
    · have hbv : b = 1 := by linOmega
      rw [hj, hbv]
      have h2e : 2 * (X.e12 : Int) = (X.e22 : Int) + δ := hXe
      linOmega
    · linOmega
    · linOmega
    · rw [hi, hX11, hY11]
      linOmega
  · -- a = 3: j = 3 e12 + b e22 = e22 + (e22 + 3δ)/2 + b e22 …: window 1:
    -- 2j = 3(e22 + δ) + 2b e22 = (2b + 3) e22 + 3δ; |2j| ≤ 2:
    -- (2b+3) odd ⟹ |(2b+3) e22| ≥ e22 ≥ 30; |3δ| ≤ 9: kill
    exfalso
    have h2j : 2 * d.j = (2 * b + 3) * (X.e22 : Int) + 3 * δ := by
      rw [hj]
      have h2e : 2 * (X.e12 : Int) = (X.e22 : Int) + δ := hXe
      linOmega
    have hwin1 : d.j.natAbs ≤ 1 := by linOmega
    have hodd : 2 * b + 3 ≠ 0 := by linOmega
    have habs : ((2 * b + 3) * (X.e22 : Int)).natAbs ≥ X.e22 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : 1 ≤ (2 * b + 3).natAbs := by linOmega
      have := Nat.mul_le_mul_right X.e22 h1
      linOmega
    have hδv : (3 * δ).natAbs ≤ 9 := by
      rcases hδ with rfl | rfl | rfl <;> decide
    have h2jabs : (2 * d.j).natAbs ≤ 2 := by linOmega
    have htri : ((2 * b + 3) * (X.e22 : Int)).natAbs
        ≤ (2 * d.j).natAbs + (3 * δ).natAbs := by
      have h := Int.natAbs_add_le (2 * d.j) (-(3 * δ))
      have hsimp : 2 * d.j + -(3 * δ) = (2 * b + 3) * (X.e22 : Int) := by
        linOmega
      rw [hsimp] at h
      have hneg : (-(3 * δ)).natAbs = (3 * δ).natAbs := Int.natAbs_neg _
      linOmega
    linOmega
  · exfalso
    have h2j : 2 * d.j = (2 * b - 3) * (X.e22 : Int) - 3 * δ := by
      rw [hj]
      have h2e : 2 * (X.e12 : Int) = (X.e22 : Int) + δ := hXe
      linOmega
    have hwin1 : d.j.natAbs ≤ 1 := by linOmega
    have hodd : 2 * b - 3 ≠ 0 := by linOmega
    have habs : ((2 * b - 3) * (X.e22 : Int)).natAbs ≥ X.e22 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : 1 ≤ (2 * b - 3).natAbs := by linOmega
      have := Nat.mul_le_mul_right X.e22 h1
      linOmega
    have hδv : (3 * δ).natAbs ≤ 9 := by
      rcases hδ with rfl | rfl | rfl <;> decide
    have h2jabs : (2 * d.j).natAbs ≤ 2 := by linOmega
    have htri : ((2 * b - 3) * (X.e22 : Int)).natAbs
        ≤ (2 * d.j).natAbs + (3 * δ).natAbs := by
      have h := Int.natAbs_add_le (2 * d.j) (3 * δ)
      have hsimp : 2 * d.j + 3 * δ = (2 * b - 3) * (X.e22 : Int) := by
        linOmega
      rw [hsimp] at h
      linOmega
    linOmega

/-- Row forcing, S4 (`3·e12 = b₀·e22`, `b₀ ∈ {1, 2}` shared,
`e22 ≥ 30`, `9 ∣ e22`): only `a = ±3`, `b = ∓b₀`, `j = 0`. -/
theorem rowforce_S4 {X Y : Shape} {b₀ : Int}
    (hb₀ : b₀ = 1 ∨ b₀ = 2)
    (hX11 : X.e11 = 3) (hX22 : 30 ≤ X.e22)
    (hXe : 3 * (X.e12 : Int) = b₀ * (X.e22 : Int))
    (hY11 : Y.e11 = 3) (_hY22 : 30 ≤ Y.e22)
    (hYe : 3 * (Y.e12 : Int) = b₀ * (Y.e22 : Int)) :
    ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (X.e11 : Int) →
      d.j = a * (X.e12 : Int) + b * (X.e22 : Int) →
      (a = 0 ∧ b = 0) ∨ ∃ s : Int, (s = 1 ∨ s = -1) ∧ a = 3 * s
        ∧ b = -(s * b₀) ∧ d.j = 0
        ∧ d.i = 3 * s * (Y.e11 : Int)
        ∧ (0 : Int) = 3 * s * (Y.e12 : Int) + -(s * b₀) * (Y.e22 : Int) := by
  intro a b d hl hi hj
  have ha3 : a.natAbs ≤ 3 := by
    have h10 : (a * (X.e11 : Int)).natAbs ≤ 10 := by rw [← hi]; linOmega
    rw [Int.natAbs_mul, Int.natAbs_natCast, hX11] at h10
    linOmega
  have hia : d.i.natAbs = a.natAbs * 3 := by
    rw [hi, Int.natAbs_mul, Int.natAbs_natCast, hX11]
  have hwin : d.j.natAbs ≤ 10 - a.natAbs * 3 := by linOmega
  -- 3 e12 = b₀ e22 ⟹ e12 = b₀ e22 / 3 ∈ {e22/3, 2e22/3}: 10 ≤ e12 ≤ 2e22/3
  have h12rng : 3 * 10 ≤ 3 * (X.e12 : Int)
      ∧ 3 * (X.e12 : Int) ≤ 2 * (X.e22 : Int) := by
    constructor
    · rcases hb₀ with rfl | rfl <;> linOmega
    · rcases hb₀ with rfl | rfl <;> linOmega
  have hacase : a = 0 ∨ a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 ∨ a = 3 ∨ a = -3 := by
    linOmega
  rcases hacase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    apply int_b_zero_of_window (c := 0) (n := X.e22) (W := 10)
    · have hj' : d.j = b * (X.e22 : Int) := by rw [hj]; linOmega
      rw [Int.add_zero, ← hj']
      linOmega
    · show (0 : Int).natAbs + 10 < X.e22
      have h0 : (0 : Int).natAbs = 0 := rfl
      linOmega
  · -- a = 1: 3j = 3 e12 + 3b e22 = (b₀ + 3b) e22; |3j| ≤ 21 < 30 and
    -- b₀ + 3b ≢ 0 mod 3 ⟹ ≠ 0 ⟹ |…| ≥ 30: kill
    exfalso
    have h3j : 3 * d.j = (b₀ + 3 * b) * (X.e22 : Int) := by
      rw [hj]
      linOmega
    have hnz : b₀ + 3 * b ≠ 0 := by
      rcases hb₀ with rfl | rfl <;> linOmega
    have habs : ((b₀ + 3 * b) * (X.e22 : Int)).natAbs ≥ X.e22 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : 1 ≤ (b₀ + 3 * b).natAbs := by linOmega
      have := Nat.mul_le_mul_right X.e22 h1
      linOmega
    have hwin7 : d.j.natAbs ≤ 7 := by linOmega
    have h3jabs : (3 * d.j).natAbs ≤ 21 := by linOmega
    rw [h3j] at h3jabs
    linOmega
  · exfalso
    have h3j : 3 * d.j = (-b₀ + 3 * b) * (X.e22 : Int) := by
      rw [hj]
      linOmega
    have hnz : -b₀ + 3 * b ≠ 0 := by
      rcases hb₀ with rfl | rfl <;> linOmega
    have habs : ((-b₀ + 3 * b) * (X.e22 : Int)).natAbs ≥ X.e22 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : 1 ≤ (-b₀ + 3 * b).natAbs := by linOmega
      have := Nat.mul_le_mul_right X.e22 h1
      linOmega
    have hwin7 : d.j.natAbs ≤ 7 := by linOmega
    have h3jabs : (3 * d.j).natAbs ≤ 21 := by linOmega
    rw [h3j] at h3jabs
    linOmega
  · -- a = 2: 3j = (2b₀ + 3b) e22, 2b₀ + 3b ≢ 0 mod 3: kill
    exfalso
    have h3j : 3 * d.j = (2 * b₀ + 3 * b) * (X.e22 : Int) := by
      rw [hj]
      linOmega
    have hnz : 2 * b₀ + 3 * b ≠ 0 := by
      rcases hb₀ with rfl | rfl <;> linOmega
    have habs : ((2 * b₀ + 3 * b) * (X.e22 : Int)).natAbs ≥ X.e22 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : 1 ≤ (2 * b₀ + 3 * b).natAbs := by linOmega
      have := Nat.mul_le_mul_right X.e22 h1
      linOmega
    have hwin4 : d.j.natAbs ≤ 4 := by linOmega
    have h3jabs : (3 * d.j).natAbs ≤ 12 := by linOmega
    rw [h3j] at h3jabs
    linOmega
  · exfalso
    have h3j : 3 * d.j = (-(2 * b₀) + 3 * b) * (X.e22 : Int) := by
      rw [hj]
      linOmega
    have hnz : -(2 * b₀) + 3 * b ≠ 0 := by
      rcases hb₀ with rfl | rfl <;> linOmega
    have habs : ((-(2 * b₀) + 3 * b) * (X.e22 : Int)).natAbs ≥ X.e22 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : 1 ≤ (-(2 * b₀) + 3 * b).natAbs := by linOmega
      have := Nat.mul_le_mul_right X.e22 h1
      linOmega
    have hwin4 : d.j.natAbs ≤ 4 := by linOmega
    have h3jabs : (3 * d.j).natAbs ≤ 12 := by linOmega
    rw [h3j] at h3jabs
    linOmega
  · -- a = 3: j = 3 e12 + b e22 = (b₀ + b) e22: window 1 ⟹ b = −b₀, j = 0
    right
    have hb : b + b₀ = 0 := by
      apply int_b_zero_of_window (c := 0) (n := X.e22) (W := 1)
      · have hj' : (b + b₀) * (X.e22 : Int) + 0 = d.j := by
          rw [hj]
          have h3e : 3 * (X.e12 : Int) = b₀ * (X.e22 : Int) := hXe
          linOmega
        rw [hj']
        linOmega
      · show (0 : Int).natAbs + 1 < X.e22
        have h0 : (0 : Int).natAbs = 0 := rfl
        linOmega
    have hjz : d.j = 0 := by
      rw [hj]
      have h3e : 3 * (X.e12 : Int) = b₀ * (X.e22 : Int) := hXe
      have hbv : b = -b₀ := by linOmega
      rw [hbv]
      linOmega
    refine ⟨1, Or.inl rfl, by linOmega, by linOmega, hjz, by rw [hi, hX11, hY11]; linOmega, ?_⟩
    have h3e : 3 * (Y.e12 : Int) = b₀ * (Y.e22 : Int) := hYe
    linOmega
  · right
    have hb : b - b₀ = 0 := by
      apply int_b_zero_of_window (c := 0) (n := X.e22) (W := 1)
      · have hj' : (b - b₀) * (X.e22 : Int) + 0 = d.j := by
          rw [hj]
          have h3e : 3 * (X.e12 : Int) = b₀ * (X.e22 : Int) := hXe
          linOmega
        rw [hj']
        linOmega
      · show (0 : Int).natAbs + 1 < X.e22
        have h0 : (0 : Int).natAbs = 0 := rfl
        linOmega
    have hjz : d.j = 0 := by
      rw [hj]
      have h3e : 3 * (X.e12 : Int) = b₀ * (X.e22 : Int) := hXe
      have hbv : b = b₀ := by linOmega
      rw [hbv]
      linOmega
    refine ⟨-1, Or.inr rfl, by linOmega, by linOmega, hjz, by rw [hi, hX11, hY11]; linOmega, ?_⟩
    have h3e : 3 * (Y.e12 : Int) = b₀ * (Y.e22 : Int) := hYe
    linOmega

/-! ### Generic-regime forcing -/

/-- Generic forcing for `e11 = 3` (S5): `7 < e12`, `e12 + 7 < e22`,
`|2e12 − e22| > 4`, `3e12 ∉ {e22, 2e22}` kill every row. -/
theorem genforce_S5 {X : Shape}
    (hX11 : X.e11 = 3) (hX22 : 30 ≤ X.e22) (hd22 : 3 ∣ X.e22)
    (h1 : 7 < X.e12) (h2 : X.e12 + 7 < X.e22)
    (h3 : 4 < (2 * (X.e12 : Int) - (X.e22 : Int)).natAbs)
    (h4 : 3 * (X.e12 : Int) ≠ (X.e22 : Int))
    (h5 : 3 * (X.e12 : Int) ≠ 2 * (X.e22 : Int)) :
    ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (X.e11 : Int) →
      d.j = a * (X.e12 : Int) + b * (X.e22 : Int) → a = 0 ∧ b = 0 := by
  intro a b d hl hi hj
  have ha3 : a.natAbs ≤ 3 := by
    have h10 : (a * (X.e11 : Int)).natAbs ≤ 10 := by rw [← hi]; linOmega
    rw [Int.natAbs_mul, Int.natAbs_natCast, hX11] at h10
    linOmega
  have hia : d.i.natAbs = a.natAbs * 3 := by
    rw [hi, Int.natAbs_mul, Int.natAbs_natCast, hX11]
  have hwin : d.j.natAbs ≤ 10 - a.natAbs * 3 := by linOmega
  have hacase : a = 0 ∨ a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 ∨ a = 3 ∨ a = -3 := by
    linOmega
  have hjeq : d.j = a * (X.e12 : Int) + b * (X.e22 : Int) := hj
  rcases hacase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, ?_⟩
    apply int_b_zero_of_window (c := 0) (n := X.e22) (W := 10)
    · have hj' : d.j = b * (X.e22 : Int) := by linOmega
      rw [Int.add_zero, ← hj']
      linOmega
    · show (0 : Int).natAbs + 10 < X.e22
      have h0 : (0 : Int).natAbs = 0 := rfl
      linOmega
  all_goals exfalso
  -- a = ±1: j ≡ ±e12 (mod e22), both representatives ≥ 8 in abs;
  -- a = ±2: 2e12-residues > 4; a = ±3: 3e12-residues ≥ 3 > 1.
  -- Uniform kill: bound |j| from below by case analysis on b.
  · -- a = 1, window ≤ 7
    have hwin7 : d.j.natAbs ≤ 7 := by linOmega
    rcases Decidable.em (0 ≤ b) with hb | hb
    · have : d.j ≥ (X.e12 : Int) := by
        have hbe : b * (X.e22 : Int) ≥ 0 := Int.mul_nonneg hb (by linOmega)
        linOmega
      linOmega
    · have hble : b ≤ -1 := by linOmega
      have : d.j ≤ (X.e12 : Int) - (X.e22 : Int) := by
        have hbe : b * (X.e22 : Int) ≤ -1 * (X.e22 : Int) := by
          apply Int.mul_le_mul_of_nonneg_right hble
          linOmega
        linOmega
      linOmega
  · have hwin7 : d.j.natAbs ≤ 7 := by linOmega
    rcases Decidable.em (b ≤ 0) with hb | hb
    · have : d.j ≤ -(X.e12 : Int) := by
        have hbe : b * (X.e22 : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hb (by linOmega)
        linOmega
      linOmega
    · have hbge : 1 ≤ b := by linOmega
      have : d.j ≥ (X.e22 : Int) - (X.e12 : Int) := by
        have hbe : b * (X.e22 : Int) ≥ 1 * (X.e22 : Int) := by
          apply Int.mul_le_mul_of_nonneg_right hbge
          linOmega
        linOmega
      linOmega
  · -- a = 2, window ≤ 4: residues of 2e12: 2e12 (b=0: ≥ 16),
    -- 2e12 − e22 (b=−1: |…| > 4), 2e12 − 2e22 (b=−2: ≤ −16), others worse
    have hwin4 : d.j.natAbs ≤ 4 := by linOmega
    have h2e12 : 14 ≤ 2 * (X.e12 : Int) ∧ 2 * (X.e12 : Int) + 14 ≤ 2 * (X.e22 : Int) := by
      linOmega
    rcases Decidable.em (0 ≤ b) with hb | hb
    · have : d.j ≥ 2 * (X.e12 : Int) := by
        have hbe : b * (X.e22 : Int) ≥ 0 := Int.mul_nonneg hb (by linOmega)
        linOmega
      linOmega
    · rcases Decidable.em (b = -1) with rfl | hbne
      · have : d.j = 2 * (X.e12 : Int) - (X.e22 : Int) := by linOmega
        linOmega
      · have hble : b ≤ -2 := by linOmega
        have : d.j ≤ 2 * (X.e12 : Int) - 2 * (X.e22 : Int) := by
          have hbe : b * (X.e22 : Int) ≤ -2 * (X.e22 : Int) := by
            apply Int.mul_le_mul_of_nonneg_right hble
            linOmega
          linOmega
        linOmega
  · have hwin4 : d.j.natAbs ≤ 4 := by linOmega
    have h2e12 : 14 ≤ 2 * (X.e12 : Int) ∧ 2 * (X.e12 : Int) + 14 ≤ 2 * (X.e22 : Int) := by
      linOmega
    rcases Decidable.em (b ≤ 0) with hb | hb
    · have : d.j ≤ -(2 * (X.e12 : Int)) := by
        have hbe : b * (X.e22 : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hb (by linOmega)
        linOmega
      linOmega
    · rcases Decidable.em (b = 1) with rfl | hbne
      · have : d.j = (X.e22 : Int) - 2 * (X.e12 : Int) := by linOmega
        linOmega
      · have hbge : 2 ≤ b := by linOmega
        have : d.j ≥ 2 * (X.e22 : Int) - 2 * (X.e12 : Int) := by
          have hbe : b * (X.e22 : Int) ≥ 2 * (X.e22 : Int) := by
            apply Int.mul_le_mul_of_nonneg_right hbge
            linOmega
          linOmega
        linOmega
  · -- a = 3, window ≤ 1, j ∈ 3Z so j = 0 needed: 3e12 + b e22 = 0
    -- forces e22 ∣ 3e12 with 24 ≤ 3e12 ≤ 3e22 − 24: b ∈ {−1, −2}
    -- excluded by h4/h5; |j| ≥ 1 otherwise… direct: any b leaves |j| ≥ 2
    have hwin1 : d.j.natAbs ≤ 1 := by linOmega
    have h3e12 : 21 ≤ 3 * (X.e12 : Int) ∧ 3 * (X.e12 : Int) + 21 ≤ 3 * (X.e22 : Int) := by
      linOmega
    rcases Decidable.em (0 ≤ b) with hb | hb
    · have : d.j ≥ 3 * (X.e12 : Int) := by
        have hbe : b * (X.e22 : Int) ≥ 0 := Int.mul_nonneg hb (by linOmega)
        linOmega
      linOmega
    · obtain ⟨kk, hkk⟩ := hd22
      rcases Decidable.em (b = -1) with rfl | hb1
      · have hjv : d.j = 3 * (X.e12 : Int) - (X.e22 : Int) := by linOmega
        rcases Decidable.em (3 * (X.e12 : Int) - (X.e22 : Int) = 0) with h0 | h0
        · exact h4 (by linOmega)
        · have h3d : (3 : Int) ∣ (3 * (X.e12 : Int) - (X.e22 : Int)) :=
            ⟨(X.e12 : Int) - (kk : Int), by
              have : (X.e22 : Int) = 3 * (kk : Int) := by
                have := hkk
                omega
              linOmega⟩
          have hbig : ¬((3 * (X.e12 : Int) - (X.e22 : Int)).natAbs < 3) := by
            intro hsm
            exact h0 (int_eq_zero_of_dvd_of_natAbs_lt h3d hsm)
          linOmega
      · rcases Decidable.em (b = -2) with rfl | hb2
        · have hjv : d.j = 3 * (X.e12 : Int) - 2 * (X.e22 : Int) := by linOmega
          rcases Decidable.em (3 * (X.e12 : Int) - 2 * (X.e22 : Int) = 0) with h0 | h0
          · exact h5 (by linOmega)
          · have h3d : (3 : Int) ∣ (3 * (X.e12 : Int) - 2 * (X.e22 : Int)) :=
              ⟨(X.e12 : Int) - 2 * (kk : Int), by
                have : (X.e22 : Int) = 3 * (kk : Int) := by
                  have := hkk
                  omega
                linOmega⟩
            have hbig : ¬((3 * (X.e12 : Int) - 2 * (X.e22 : Int)).natAbs < 3) := by
              intro hsm
              exact h0 (int_eq_zero_of_dvd_of_natAbs_lt h3d hsm)
            linOmega
        · have hble : b ≤ -3 := by linOmega
          have : d.j ≤ 3 * (X.e12 : Int) - 3 * (X.e22 : Int) := by
            have hbe : b * (X.e22 : Int) ≤ -3 * (X.e22 : Int) := by
              apply Int.mul_le_mul_of_nonneg_right hble
              linOmega
            linOmega
          linOmega
  · have hwin1 : d.j.natAbs ≤ 1 := by linOmega
    have h3e12 : 21 ≤ 3 * (X.e12 : Int) ∧ 3 * (X.e12 : Int) + 21 ≤ 3 * (X.e22 : Int) := by
      linOmega
    rcases Decidable.em (b ≤ 0) with hb | hb
    · have : d.j ≤ -(3 * (X.e12 : Int)) := by
        have hbe : b * (X.e22 : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hb (by linOmega)
        linOmega
      linOmega
    · obtain ⟨kk, hkk⟩ := hd22
      rcases Decidable.em (b = 1) with rfl | hb1
      · have hjv : d.j = (X.e22 : Int) - 3 * (X.e12 : Int) := by linOmega
        rcases Decidable.em ((X.e22 : Int) - 3 * (X.e12 : Int) = 0) with h0 | h0
        · exact h4 (by linOmega)
        · have h3d : (3 : Int) ∣ ((X.e22 : Int) - 3 * (X.e12 : Int)) :=
            ⟨(kk : Int) - (X.e12 : Int), by
              have : (X.e22 : Int) = 3 * (kk : Int) := by
                have := hkk
                omega
              linOmega⟩
          have hbig : ¬(((X.e22 : Int) - 3 * (X.e12 : Int)).natAbs < 3) := by
            intro hsm
            exact h0 (int_eq_zero_of_dvd_of_natAbs_lt h3d hsm)
          linOmega
      · rcases Decidable.em (b = 2) with rfl | hb2
        · have hjv : d.j = 2 * (X.e22 : Int) - 3 * (X.e12 : Int) := by linOmega
          rcases Decidable.em (2 * (X.e22 : Int) - 3 * (X.e12 : Int) = 0) with h0 | h0
          · exact h5 (by linOmega)
          · have h3d : (3 : Int) ∣ (2 * (X.e22 : Int) - 3 * (X.e12 : Int)) :=
              ⟨2 * (kk : Int) - (X.e12 : Int), by
                have : (X.e22 : Int) = 3 * (kk : Int) := by
                  have := hkk
                  omega
                linOmega⟩
            have hbig : ¬((2 * (X.e22 : Int) - 3 * (X.e12 : Int)).natAbs < 3) := by
              intro hsm
              exact h0 (int_eq_zero_of_dvd_of_natAbs_lt h3d hsm)
            linOmega
        · have hbge : 3 ≤ b := by linOmega
          have : d.j ≥ 3 * (X.e22 : Int) - 3 * (X.e12 : Int) := by
            have hbe : b * (X.e22 : Int) ≥ 3 * (X.e22 : Int) := by
              apply Int.mul_le_mul_of_nonneg_right hbge
              linOmega
            linOmega
          linOmega

/-- Generic forcing for `e11 ∈ {6, 9}` with `e12` outside the
windows: `0 < e12`, `e12 + W < e22` where `W = 10 − e11` (so `≤ 4`),
and (for `e11 = 6`) `e12 ∉ {3}`-style handled by `W < e12`. -/
theorem genforce_mid {X : Shape}
    (h11 : 6 ≤ X.e11) (_hW : 10 < 2 * X.e11) (h22 : 15 ≤ X.e22)
    (h1 : 10 - X.e11 < X.e12) (h2 : X.e12 + (10 - X.e11) < X.e22) :
    ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (X.e11 : Int) →
      d.j = a * (X.e12 : Int) + b * (X.e22 : Int) → a = 0 ∧ b = 0 := by
  intro a b d hl hi hj
  have ha1 : a.natAbs ≤ 1 := by
    have h10 : (a * (X.e11 : Int)).natAbs ≤ 10 := by rw [← hi]; linOmega
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h10
    rcases Decidable.em (a.natAbs ≤ 1) with h | h
    · exact h
    · exfalso
      have h2a : 2 ≤ a.natAbs := by linOmega
      have := Nat.mul_le_mul_right X.e11 h2a
      linOmega
  have hia : d.i.natAbs = a.natAbs * X.e11 := by
    rw [hi, Int.natAbs_mul, Int.natAbs_natCast]
  have hacase : a = 0 ∨ a = 1 ∨ a = -1 := by linOmega
  rcases hacase with rfl | rfl | rfl
  · refine ⟨rfl, ?_⟩
    apply int_b_zero_of_window (c := 0) (n := X.e22) (W := 10)
    · have hj' : d.j = b * (X.e22 : Int) := by rw [hj]; linOmega
      rw [Int.add_zero, ← hj']
      linOmega
    · show (0 : Int).natAbs + 10 < X.e22
      have h0 : (0 : Int).natAbs = 0 := rfl
      linOmega
  · exfalso
    have hwin : d.j.natAbs ≤ 10 - X.e11 := by linOmega
    rcases Decidable.em (0 ≤ b) with hb | hb
    · have : d.j ≥ (X.e12 : Int) := by
        have hbe : b * (X.e22 : Int) ≥ 0 := Int.mul_nonneg hb (by linOmega)
        rw [hj]
        linOmega
      linOmega
    · have hble : b ≤ -1 := by linOmega
      have : d.j ≤ (X.e12 : Int) - (X.e22 : Int) := by
        have hbe : b * (X.e22 : Int) ≤ -1 * (X.e22 : Int) := by
          apply Int.mul_le_mul_of_nonneg_right hble
          linOmega
        rw [hj]
        linOmega
      linOmega
  · exfalso
    have hwin : d.j.natAbs ≤ 10 - X.e11 := by linOmega
    rcases Decidable.em (b ≤ 0) with hb | hb
    · have : d.j ≤ -(X.e12 : Int) := by
        have hbe : b * (X.e22 : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hb (by linOmega)
        rw [hj]
        linOmega
      linOmega
    · have hbge : 1 ≤ b := by linOmega
      have : d.j ≥ (X.e22 : Int) - (X.e12 : Int) := by
        have hbe : b * (X.e22 : Int) ≥ 1 * (X.e22 : Int) := by
          apply Int.mul_le_mul_of_nonneg_right hbge
          linOmega
        rw [hj]
        linOmega
      linOmega

/-- Generic forcing for `e11 ≥ 12 ∧ e22 ≥ 12`. -/
theorem genforce_big {X : Shape} (h11 : 12 ≤ X.e11) (h22 : 12 ≤ X.e22) :
    ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (X.e11 : Int) →
      d.j = a * (X.e12 : Int) + b * (X.e22 : Int) → a = 0 ∧ b = 0 := by
  intro a b d hl hi hj
  have ha : a = 0 := a_zero_of_e11_big h11 (by linOmega) hi
  subst ha
  exact ⟨rfl, b_zero_of_e22_big h22 (by linOmega) hj⟩

/-! ### Per-regime sameKernelL transfers for the special row formats -/

/-- S3-format transfer (`a = ±2` rows). -/
theorem sameKernelL_S3 {P R : Shape} (h3 : P.m = 3) (h3R : R.m = 3)
    (ht1 : R.t1 = P.t1) (ht2 : R.t2 = P.t2) {δ : Int}
    (hδ : δ = -3 ∨ δ = 0 ∨ δ = 3)
    (hP11 : P.e11 = 3) (hP22 : 30 ≤ P.e22)
    (hPe : 2 * (P.e12 : Int) = (P.e22 : Int) + δ)
    (hR11 : R.e11 = 3) (hR22 : 30 ≤ R.e22)
    (hRe : 2 * (R.e12 : Int) = (R.e22 : Int) + δ) :
    sameKernelL 10 P R := by
  intro d hl
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    rcases rowforce_S3 hδ hP11 hP22 hPe hR11 hR22 hRe a b d hl hi hj with
      ⟨rfl, rfl⟩ | ⟨s, hs, rfl, j₀, bs, hdj, rfl, hX0, hY0, hiR⟩
    · exact memN_same_witness h3 h3R ht1 ht2 (by rw [hi, hP11, hR11])
        (by linOmega) hk
    · refine memN_same_witness h3 h3R ht1 ht2 hiR ?_ hk
      rcases hs with rfl | rfl
      · linOmega
      · linOmega
  · rintro ⟨a, b, hi, hj, hk⟩
    rcases rowforce_S3 hδ hR11 hR22 hRe hP11 hP22 hPe a b d hl hi hj with
      ⟨rfl, rfl⟩ | ⟨s, hs, rfl, j₀, bs, hdj, rfl, hX0, hY0, hiP⟩
    · refine ⟨0, 0, by rw [hi, hR11, hP11], by linOmega, ?_⟩
      rw [h3]
      rw [h3R, ht1, ht2] at hk
      exact hk
    · refine ⟨2 * s, s * bs, hiP, ?_, ?_⟩
      · rcases hs with rfl | rfl
        · linOmega
        · linOmega
      · rw [h3]
        rw [h3R, ht1, ht2] at hk
        exact hk

/-- S4-format transfer (`a = ±3` rows). -/
theorem sameKernelL_S4 {P R : Shape} (h3 : P.m = 3) (h3R : R.m = 3)
    (ht1 : R.t1 = P.t1) (ht2 : R.t2 = P.t2) {b₀ : Int}
    (hb₀ : b₀ = 1 ∨ b₀ = 2)
    (hP11 : P.e11 = 3) (hP22 : 30 ≤ P.e22)
    (hPe : 3 * (P.e12 : Int) = b₀ * (P.e22 : Int))
    (hR11 : R.e11 = 3) (hR22 : 30 ≤ R.e22)
    (hRe : 3 * (R.e12 : Int) = b₀ * (R.e22 : Int)) :
    sameKernelL 10 P R := by
  intro d hl
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    rcases rowforce_S4 hb₀ hP11 hP22 hPe hR11 hR22 hRe a b d hl hi hj with
      ⟨rfl, rfl⟩ | ⟨s, hs, rfl, rfl, hdj, hiR, hj0R⟩
    · exact memN_same_witness h3 h3R ht1 ht2 (by rw [hi, hP11, hR11])
        (by linOmega) hk
    · refine memN_same_witness h3 h3R ht1 ht2 hiR ?_ hk
      rw [hdj]
      linOmega
  · rintro ⟨a, b, hi, hj, hk⟩
    rcases rowforce_S4 hb₀ hR11 hR22 hRe hP11 hP22 hPe a b d hl hi hj with
      ⟨rfl, rfl⟩ | ⟨s, hs, rfl, rfl, hdj, hiP, hj0P⟩
    · refine ⟨0, 0, by rw [hi, hR11, hP11], by linOmega, ?_⟩
      rw [h3]
      rw [h3R, ht1, ht2] at hk
      exact hk
    · refine ⟨3 * s, -(s * b₀), hiP, by rw [hdj]; linOmega, ?_⟩
      rw [h3]
      rw [h3R, ht1, ht2] at hk
      exact hk

/-- onerow-format transfer (S1nz / col6 / col6straight). -/
theorem sameKernelL_of_rowforce {P R : Shape} (h3 : P.m = 3) (h3R : R.m = 3)
    (ht1 : R.t1 = P.t1) (ht2 : R.t2 = P.t2)
    (hPR : ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (P.e11 : Int) →
      d.j = a * (P.e12 : Int) + b * (P.e22 : Int) →
      (a = 0 ∧ b = 0) ∨ ∃ s : Int, (s = 1 ∨ s = -1) ∧ a = s ∧
        ∃ j₀ bs : Int, d.j = s * j₀ ∧ b = s * bs ∧
          j₀ = (P.e12 : Int) + bs * (P.e22 : Int)
            ∧ j₀ = (R.e12 : Int) + bs * (R.e22 : Int)
            ∧ d.i = s * (R.e11 : Int))
    (hRP : ∀ a b : Int, ∀ d : H, d.i.natAbs + d.j.natAbs ≤ 10 →
      d.i = a * (R.e11 : Int) →
      d.j = a * (R.e12 : Int) + b * (R.e22 : Int) →
      (a = 0 ∧ b = 0) ∨ ∃ s : Int, (s = 1 ∨ s = -1) ∧ a = s ∧
        ∃ j₀ bs : Int, d.j = s * j₀ ∧ b = s * bs ∧
          j₀ = (R.e12 : Int) + bs * (R.e22 : Int)
            ∧ j₀ = (P.e12 : Int) + bs * (P.e22 : Int)
            ∧ d.i = s * (P.e11 : Int))
    (he11 : R.e11 = P.e11) :
    sameKernelL 10 P R := by
  intro d hl
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    rcases hPR a b d hl hi hj with
      ⟨rfl, rfl⟩ | ⟨s, hs, rfl, j₀, bs, hdj, rfl, hX0, hY0, hiR⟩
    · exact memN_same_witness h3 h3R ht1 ht2 (by rw [hi, he11])
        (by linOmega) hk
    · refine memN_same_witness h3 h3R ht1 ht2 hiR ?_ hk
      rcases hs with rfl | rfl
      · linOmega
      · linOmega
  · rintro ⟨a, b, hi, hj, hk⟩
    rcases hRP a b d hl hi hj with
      ⟨rfl, rfl⟩ | ⟨s, hs, rfl, j₀, bs, hdj, rfl, hX0, hY0, hiP⟩
    · refine ⟨0, 0, by rw [hi, he11], by linOmega, ?_⟩
      rw [h3]
      rw [h3R, ht1, ht2] at hk
      exact hk
    · refine ⟨a, a * bs, hiP, ?_, ?_⟩
      · rcases hs with rfl | rfl
        · rw [hdj, hY0]
          linOmega
        · rw [hdj, hY0]
          linOmega
      · rw [h3]
        rw [h3R, ht1, ht2] at hk
        exact hk

/-! ### Bounded dispatch: rows are their own certificates -/

def rowKey (r : M3Ref) : Nat × Nat × Nat × Nat × Nat :=
  (r.e11, r.e12, r.e22, r.t1, r.t2)

/-- The first bounded box is covered by the generated rows. -/
def box1Check : Bool :=
  [3, 6, 9, 12].all fun a => [3, 6, 9, 12].all fun c =>
    (List.range c).all fun b => (!(b % 3 == 0)) ||
      ([0, 1, 2].all fun s => [0, 1, 2].all fun u =>
        m3RefRows.any (fun r => rowKey r == (a, b, c, s, u)))

/-- The second bounded box (`e11 = 3`, `e22 ∈ {15..27}`) is covered. -/
def box2Check : Bool :=
  [15, 18, 21, 24, 27].all fun c =>
    (List.range c).all fun b => (!(b % 3 == 0)) ||
      ([0, 1, 2].all fun s => [0, 1, 2].all fun u =>
        m3RefRows.any (fun r => rowKey r == (3, b, c, s, u)))

/-- The in-regime representative keys are covered. -/
def repsCheck : Bool :=
  ([(3, 0, 30), (3, 3, 30), (3, 6, 30), (3, 24, 30), (3, 27, 30),
    (3, 15, 30), (3, 15, 33), (3, 18, 33), (3, 12, 36), (3, 24, 36),
    (6, 0, 15), (6, 3, 15), (6, 12, 15), (9, 0, 15),
    (15, 0, 3), (15, 0, 6), (15, 3, 6), (15, 0, 9), (15, 3, 9),
    (15, 6, 9), (15, 0, 15)] :
      List (Nat × Nat × Nat)).all fun e =>
    [0, 1, 2].all fun s => [0, 1, 2].all fun u =>
      m3RefRows.any (fun r => rowKey r == (e.1, e.2.1, e.2.2, s, u))

theorem box1_cert : box1Check = true := by native_decide
theorem box2_cert : box2Check = true := by native_decide
theorem reps_cert : repsCheck = true := by native_decide

/-- A matching generated row yields the root iff for `P` itself. -/
theorem root_iff_of_row {P : Shape} (h3 : P.m = 3) (r : M3Ref)
    (hmem : r ∈ m3RefRows)
    (hkey : rowKey r = (P.e11, P.e12, P.e22, P.t1, P.t2)) :
    r.lit.wf = true ∧
      ∀ q : QC P, qS4At r.lit P 1 q = true ↔ (q = zC P ∨ q = invC (zC P)) := by
  have h11 : r.e11 = P.e11 := congrArg (fun x => x.1) hkey
  have h12 : r.e12 = P.e12 := congrArg (fun x => x.2.1) hkey
  have h22 : r.e22 = P.e22 := congrArg (fun x => x.2.2.1) hkey
  have ht1 : r.t1 = P.t1 := congrArg (fun x => x.2.2.2.1) hkey
  have ht2 : r.t2 = P.t2 := congrArg (fun x => x.2.2.2.2) hkey
  have hcond : 0 < r.e11 ∧ 0 < r.e22 ∧ r.e12 < r.e22 ∧ r.t1 < 3
      ∧ r.t2 < 3 ∧ 3 ∣ r.e11 ∧ 3 ∣ r.e12 ∧ 3 ∣ r.e22 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h11]; exact P.pos11
    · rw [h22]; exact P.pos22
    · rw [h12, h22]; exact P.e12_lt
    · rw [ht1]; have := P.t1_lt; linOmega
    · rw [ht2]; have := P.t2_lt; linOmega
    · rw [h11]; have := P.dvd11; rw [h3] at this; exact this
    · rw [h12]; have := P.dvd12; rw [h3] at this; exact this
    · rw [h22]; have := P.dvd22; rw [h3] at this; exact this
  have hshape : rowShape? r = some P := by
    unfold rowShape?
    rw [dif_pos hcond]
    refine congrArg some (shape_ext ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first
        | exact h11
        | exact h12
        | exact h22
        | exact h3.symm
        | exact ht1
        | exact ht2
  have hcheck : sigCheckRow r = true :=
    List.all_eq_true.mp m3RefRows_cert r hmem
  have hwf : r.lit.wf = true := by
    have hc' : (qS4W r.lit P (zC P) && qS4W r.lit P (invC (zC P))
        && (wordsOfLengthR r.lit.zd).all (fun w =>
             !(qS4W r.lit P (evalWordC P w))
               || (evalWordC P w == zC P)
               || (evalWordC P w == invC (zC P)))) = true := by
      have h := hcheck
      unfold sigCheckRow at h
      rw [hshape] at h
      exact h
    have hz : qS4W r.lit P (zC P) = true := band_left (band_left hc')
    unfold qS4W at hz
    exact band_left (band_left (band_left (band_left (band_left
      (band_left hz)))))
  exact ⟨hwf, fun q => sigCheckRow_spec r hshape hcheck q⟩

/-- Cap extraction from a well-formed literal. -/
theorem caps_of_wf {c : SigLit} (hwf : c.wf = true) :
    c.zd ≤ 4 ∧ (∀ e ∈ c.nbr, e.1.1 ≤ 3) ∧ (∀ e ∈ c.two, e.1.1 ≤ 4) := by
  unfold SigLit.wf at hwf
  have h1 := band_left hwf
  have htwo := band_right hwf
  have h2 := band_left h1
  have hnbr := band_right h1
  have hzd := band_right h2
  refine ⟨of_decide_eq_true hzd, ?_, ?_⟩
  · intro e he
    exact of_decide_eq_true (List.all_eq_true.mp hnbr e he)
  · intro e he
    exact of_decide_eq_true (List.all_eq_true.mp htwo e he)


/-! ### Root-iff transfer along sameKernelL -/

theorem root_iff_of_transfer {P R : Shape} (hker : sameKernelL 10 P R)
    {c : SigLit} (hwf : c.wf = true)
    (hR : ∀ q : QC R, qS4At c R 1 q = true ↔ (q = zC R ∨ q = invC (zC R))) :
    ∀ q : QC P, qS4At c P 1 q = true ↔ (q = zC P ∨ q = invC (zC P)) := by
  obtain ⟨hzd, hnbrcap, htwocap⟩ := caps_of_wf hwf
  -- the predicate transfers at any word of length ≤ 4
  have htrans : ∀ u : Word, u.length ≤ 4 →
      qS4At c P 1 (evalWordC P u) = qS4At c R 1 (evalWordC R u) := by
    intro u hu
    apply qS4At_transferL hker c u
    · linOmega
    · intro e he
      have := hnbrcap e he
      linOmega
    · intro e he
      have := htwocap e he
      linOmega
    · linOmega
    · linOmega
  -- word-pair transfer
  have hpair : ∀ u v : Word, u.length + v.length ≤ 10 →
      ((evalWordC P u = evalWordC P v) ↔ (evalWordC R u = evalWordC R v)) :=
    fun u v h => evalWordC_eq_transferL hker h
  intro q
  constructor
  · intro hq
    -- extract a word of length exactly zd for q
    have hshell : qDistEqAt P 1 c.zd q = true := by
      have h1 := band_right (band_left (band_left (band_left
        (band_left (band_left (by
          have h0 : qS4At c P 1 q = true := hq
          unfold qS4At at h0
          exact h0))))))
      exact h1
    have hle : qDistLeAt P 1 c.zd q = true := by
      have hunfold : qDistEqAt P 1 c.zd q
          = (qDistLeAt P 1 c.zd q && ! qDistLeAt P 1 (c.zd - 1) q) := rfl
      rw [hunfold] at hshell
      exact band_left hshell
    have hnotlt : qDistLeAt P 1 (c.zd - 1) q = false := by
      have hunfold : qDistEqAt P 1 c.zd q
          = (qDistLeAt P 1 c.zd q && ! qDistLeAt P 1 (c.zd - 1) q) := rfl
      rw [hunfold] at hshell
      have h2 := band_right hshell
      cases hb : qDistLeAt P 1 (c.zd - 1) q with
      | false => rfl
      | true => rw [hb] at h2; cases h2
    rw [qDistLeAt_one] at hle
    obtain ⟨u, hu, huq⟩ := (qDistLe_iff P c.zd q).mp hle
    have hulen : u.length = c.zd := by
      have hub := length_le_of_mem_wordsUpToLength hu
      rcases Nat.lt_or_ge u.length c.zd with hlt | hge
      · exfalso
        have : qDistLeAt P 1 (c.zd - 1) q = true := by
          rw [qDistLeAt_one]
          exact (qDistLe_iff P (c.zd - 1) q).mpr
            ⟨u, mem_wordsUpToLength u (by linOmega), huq⟩
        rw [this] at hnotlt
        cases hnotlt
      · linOmega
    -- transfer the predicate to R at u
    have hqR : qS4At c R 1 (evalWordC R u) = true := by
      rw [← htrans u (by linOmega)]
      rw [huq]
      exact hq
    rcases (hR (evalWordC R u)).mp hqR with hz | hz
    · left
      rw [← huq]
      rw [← evalWordC_wordZ_eq P]
      apply (hpair u [Step.Ap, Step.Cp, Step.Am, Step.Cm] (by
        rw [hulen]
        show c.zd + 4 ≤ 10
        omega)).mpr
      rw [hz, ← evalWordC_wordZ_eq R]
    · right
      rw [← huq]
      rw [← evalWordC_wordZinv_eq P]
      apply (hpair u [Step.Cp, Step.Ap, Step.Cm, Step.Am] (by
        rw [hulen]
        show c.zd + 4 ≤ 10
        omega)).mpr
      rw [hz, ← evalWordC_wordZinv_eq R]
  · rintro (rfl | rfl)
    · rw [← evalWordC_wordZ_eq P, htrans [Step.Ap, Step.Cp, Step.Am, Step.Cm]
        (by decide), evalWordC_wordZ_eq R]
      exact (hR (zC R)).mpr (Or.inl rfl)
    · rw [← evalWordC_wordZinv_eq P,
        htrans [Step.Cp, Step.Ap, Step.Cm, Step.Am] (by decide),
        evalWordC_wordZinv_eq R]
      exact (hR (invC (zC R))).mpr (Or.inr rfl)

/-! ### Row lookup helpers -/

/-- Extract the matching row for a key the certificates cover. -/
theorem row_of_any {k : Nat × Nat × Nat × Nat × Nat}
    (h : m3RefRows.any (fun r => rowKey r == k) = true) :
    ∃ r ∈ m3RefRows, rowKey r = k := by
  obtain ⟨r, hr, hk⟩ := List.any_eq_true.mp h
  exact ⟨r, hr, eq_of_beq hk⟩

/-- The root iff for `P`, given a covered key equal to `P`'s data. -/
theorem root_iff_of_covered {P : Shape} (h3 : P.m = 3)
    (h : m3RefRows.any (fun r =>
      rowKey r == (P.e11, P.e12, P.e22, P.t1, P.t2)) = true) :
    ∃ c : SigLit, c.wf = true ∧
      ∀ q : QC P, qS4At c P 1 q = true ↔ (q = zC P ∨ q = invC (zC P)) := by
  obtain ⟨r, hmem, hkey⟩ := row_of_any h
  obtain ⟨hwf, hiff⟩ := root_iff_of_row h3 r hmem hkey
  exact ⟨r.lit, hwf, hiff⟩

/-- Well-formedness of a checked row's literal (extracted from the
positive `qS4W` check at `zC`). -/
theorem wf_of_check {r : M3Ref} {R : Shape} (hshape : rowShape? r = some R)
    (hcheck : sigCheckRow r = true) : r.lit.wf = true := by
  have hc' : (qS4W r.lit R (zC R) && qS4W r.lit R (invC (zC R))
      && (wordsOfLengthR r.lit.zd).all (fun w =>
           !(qS4W r.lit R (evalWordC R w))
             || (evalWordC R w == zC R)
             || (evalWordC R w == invC (zC R)))) = true := by
    have h := hcheck
    unfold sigCheckRow at h
    rw [hshape] at h
    exact h
  have hz : qS4W r.lit R (zC R) = true := band_left (band_left hc')
  unfold qS4W at hz
  exact band_left (band_left (band_left (band_left (band_left
    (band_left hz)))))

/-- The root iff transferred from a covered reference key. -/
theorem root_iff_of_covered_ref {P : Shape} (_h3 : P.m = 3)
    (k1 k2 k3 k4 k5 : Nat)
    (h : m3RefRows.any (fun r => rowKey r == (k1, k2, k3, k4, k5)) = true)
    (hker : ∀ R : Shape, R.m = 3 → R.e11 = k1 → R.e12 = k2 →
      R.e22 = k3 → R.t1 = k4 → R.t2 = k5 →
      sameKernelL 10 P R) :
    ∃ c : SigLit, c.wf = true ∧
      ∀ q : QC P, qS4At c P 1 q = true ↔ (q = zC P ∨ q = invC (zC P)) := by
  obtain ⟨r, hmem, hkey⟩ := row_of_any h
  have h11 : r.e11 = k1 := congrArg (fun x => x.1) hkey
  have h12 : r.e12 = k2 := congrArg (fun x => x.2.1) hkey
  have h22 : r.e22 = k3 := congrArg (fun x => x.2.2.1) hkey
  have ht1 : r.t1 = k4 := congrArg (fun x => x.2.2.2.1) hkey
  have ht2 : r.t2 = k5 := congrArg (fun x => x.2.2.2.2) hkey
  have hcheck : sigCheckRow r = true :=
    List.all_eq_true.mp m3RefRows_cert r hmem
  cases hshape : rowShape? r with
  | none =>
    exfalso
    have h := hcheck
    unfold sigCheckRow at h
    rw [hshape] at h
    cases h
  | some R =>
    have hRdata : R.e11 = r.e11 ∧ R.e12 = r.e12 ∧ R.e22 = r.e22
        ∧ R.m = 3 ∧ R.t1 = r.t1 ∧ R.t2 = r.t2 := by
      have hs := hshape
      unfold rowShape? at hs
      split at hs
      · injection hs with hR
        rw [← hR]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases hs
    obtain ⟨hR11, hR12, hR22, hRm, hRt1, hRt2⟩ := hRdata
    have hkerR := hker R hRm (by rw [hR11, h11]) (by rw [hR12, h12])
      (by rw [hR22, h22]) (by rw [hRt1, ht1]) (by rw [hRt2, ht2])
    have hwf := wf_of_check hshape hcheck
    exact ⟨r.lit, hwf, root_iff_of_transfer hkerR hwf
      (fun q => sigCheckRow_spec r hshape hcheck q)⟩

/-! ### Dispatch -/

/-- Box-1 coverage of a bounded shape's own key. -/
theorem any_of_box1 (P : Shape) (h3 : P.m = 3)
    (h11 : P.e11 ≤ 12) (h22 : P.e22 ≤ 12) :
    m3RefRows.any (fun r =>
      rowKey r == (P.e11, P.e12, P.e22, P.t1, P.t2)) = true := by
  have hd11 : 3 ∣ P.e11 := by have h := P.dvd11; rw [h3] at h; exact h
  have hd12 : 3 ∣ P.e12 := by have h := P.dvd12; rw [h3] at h; exact h
  have hp11 := P.pos11
  have hp22 := P.pos22
  have hd22 : 3 ∣ P.e22 := by have h := P.dvd22; rw [h3] at h; exact h
  have he11 : P.e11 = 3 ∨ P.e11 = 6 ∨ P.e11 = 9 ∨ P.e11 = 12 := by linOmega
  have he22 : P.e22 = 3 ∨ P.e22 = 6 ∨ P.e22 = 9 ∨ P.e22 = 12 := by linOmega
  have hmem11 : P.e11 ∈ [3, 6, 9, 12] := by
    rcases he11 with h | h | h | h <;> (rw [h]; decide)
  have hmem22 : P.e22 ∈ [3, 6, 9, 12] := by
    rcases he22 with h | h | h | h <;> (rw [h]; decide)
  have hb := box1_cert
  unfold box1Check at hb
  have h1 := List.all_eq_true.mp hb P.e11 hmem11
  have h2 := List.all_eq_true.mp h1 P.e22 hmem22
  have h3' := List.all_eq_true.mp h2 P.e12
    (List.mem_range.mpr P.e12_lt)
  have hmod : P.e12 % 3 = 0 := Nat.mod_eq_zero_of_dvd hd12
  have hg : (!(P.e12 % 3 == 0)) = false := by
    rw [hmod]
    rfl
  have h4 : ([0, 1, 2].all fun s => [0, 1, 2].all fun u =>
      m3RefRows.any (fun r =>
        rowKey r == (P.e11, P.e12, P.e22, s, u))) = true := by
    cases hcase : ([0, 1, 2].all fun s => [0, 1, 2].all fun u =>
        m3RefRows.any (fun r =>
          rowKey r == (P.e11, P.e12, P.e22, s, u))) with
    | true => rfl
    | false =>
      exfalso
      rw [hg, hcase] at h3'
      cases h3'
  have hmt1 : P.t1 ∈ [0, 1, 2] := by
    have ht := P.t1_lt
    rw [h3] at ht
    have : P.t1 = 0 ∨ P.t1 = 1 ∨ P.t1 = 2 := by linOmega
    rcases this with h | h | h <;> (rw [h]; decide)
  have hmt2 : P.t2 ∈ [0, 1, 2] := by
    have ht := P.t2_lt
    rw [h3] at ht
    have : P.t2 = 0 ∨ P.t2 = 1 ∨ P.t2 = 2 := by linOmega
    rcases this with h | h | h <;> (rw [h]; decide)
  exact List.all_eq_true.mp (List.all_eq_true.mp h4 P.t1 hmt1) P.t2 hmt2

/-- Box-2 coverage (`e11 = 3`, `e22 ∈ {15..27}`). -/
theorem any_of_box2 (P : Shape) (h3 : P.m = 3) (h11 : P.e11 = 3)
    (h22lo : 15 ≤ P.e22) (h22hi : P.e22 ≤ 27) :
    m3RefRows.any (fun r =>
      rowKey r == (P.e11, P.e12, P.e22, P.t1, P.t2)) = true := by
  have hd12 : 3 ∣ P.e12 := by have h := P.dvd12; rw [h3] at h; exact h
  have hd22 : 3 ∣ P.e22 := by have h := P.dvd22; rw [h3] at h; exact h
  have he22 : P.e22 = 15 ∨ P.e22 = 18 ∨ P.e22 = 21 ∨ P.e22 = 24
      ∨ P.e22 = 27 := by linOmega
  have hmem22 : P.e22 ∈ [15, 18, 21, 24, 27] := by
    rcases he22 with h | h | h | h | h <;> (rw [h]; decide)
  have hb := box2_cert
  unfold box2Check at hb
  have h2 := List.all_eq_true.mp hb P.e22 hmem22
  have h3' := List.all_eq_true.mp h2 P.e12 (List.mem_range.mpr P.e12_lt)
  have hmod : P.e12 % 3 = 0 := Nat.mod_eq_zero_of_dvd hd12
  have hg : (!(P.e12 % 3 == 0)) = false := by
    rw [hmod]
    rfl
  have h4 : ([0, 1, 2].all fun s => [0, 1, 2].all fun u =>
      m3RefRows.any (fun r =>
        rowKey r == (3, P.e12, P.e22, s, u))) = true := by
    cases hcase : ([0, 1, 2].all fun s => [0, 1, 2].all fun u =>
        m3RefRows.any (fun r =>
          rowKey r == (3, P.e12, P.e22, s, u))) with
    | true => rfl
    | false =>
      exfalso
      rw [hg, hcase] at h3'
      cases h3'
  have hmt1 : P.t1 ∈ [0, 1, 2] := by
    have ht := P.t1_lt
    have : P.t1 = 0 ∨ P.t1 = 1 ∨ P.t1 = 2 := by linOmega
    rcases this with h | h | h <;> (rw [h]; decide)
  have hmt2 : P.t2 ∈ [0, 1, 2] := by
    have ht := P.t2_lt
    have : P.t2 = 0 ∨ P.t2 = 1 ∨ P.t2 = 2 := by linOmega
    rcases this with h | h | h <;> (rw [h]; decide)
  rw [h11]
  exact List.all_eq_true.mp (List.all_eq_true.mp h4 P.t1 hmt1) P.t2 hmt2

/-- Representative-key coverage. -/
theorem any_of_reps (P : Shape) (_h3 : P.m = 3) (e11 e12 e22 : Nat)
    (hmem : (e11, e12, e22) ∈
      ([(3, 0, 30), (3, 3, 30), (3, 6, 30), (3, 24, 30), (3, 27, 30),
        (3, 15, 30), (3, 15, 33), (3, 18, 33), (3, 12, 36), (3, 24, 36),
        (6, 0, 15), (6, 3, 15), (6, 12, 15), (9, 0, 15),
        (15, 0, 3), (15, 0, 6), (15, 3, 6), (15, 0, 9), (15, 3, 9),
        (15, 6, 9), (15, 0, 15)] : List (Nat × Nat × Nat))) :
    m3RefRows.any (fun r =>
      rowKey r == (e11, e12, e22, P.t1, P.t2)) = true := by
  have hb := reps_cert
  unfold repsCheck at hb
  have h1 := List.all_eq_true.mp hb (e11, e12, e22) hmem
  have hmt1 : P.t1 ∈ [0, 1, 2] := by
    have ht := P.t1_lt
    rw [_h3] at ht
    have : P.t1 = 0 ∨ P.t1 = 1 ∨ P.t1 = 2 := by linOmega
    rcases this with h | h | h <;> (rw [h]; decide)
  have hmt2 : P.t2 ∈ [0, 1, 2] := by
    have ht := P.t2_lt
    rw [_h3] at ht
    have : P.t2 = 0 ∨ P.t2 = 1 ∨ P.t2 = 2 := by linOmega
    rcases this with h | h | h <;> (rw [h]; decide)
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 P.t1 hmt1) P.t2 hmt2

/-! ### Assembly -/

/-- **The m = 3 root iff**: every census shape with `m = 3` carries a
well-formed literal whose detector set at the root is exactly the
central pair. -/
theorem qS4_root_iff_m3 (P : Shape) (h3 : P.m = 3) :
    ∃ c : SigLit, c.wf = true ∧
      ∀ q : QC P, qS4At c P 1 q = true ↔ (q = zC P ∨ q = invC (zC P)) := by
  have hd11 : 3 ∣ P.e11 := by have h := P.dvd11; rw [h3] at h; exact h
  have hd12 : 3 ∣ P.e12 := by have h := P.dvd12; rw [h3] at h; exact h
  have hd22 : 3 ∣ P.e22 := by have h := P.dvd22; rw [h3] at h; exact h
  have hp11 := P.pos11
  have hp22 := P.pos22
  have h1222 := P.e12_lt
  -- bounded box 1
  rcases Decidable.em (P.e11 ≤ 12 ∧ P.e22 ≤ 12) with hbox1 | hbox1
  · exact root_iff_of_covered h3 (any_of_box1 P h3 hbox1.1 hbox1.2)
  -- e22 small but e11 big: the row-free column
  rcases Decidable.em (P.e22 ≤ 9) with h22s | h22s
  · have h11b : 15 ≤ P.e11 := by linOmega
    have he22 : P.e22 = 3 ∨ P.e22 = 6 ∨ P.e22 = 9 := by linOmega
    have hrep : ((15 : Nat), P.e12, P.e22) ∈
        ([(3, 0, 30), (3, 3, 30), (3, 6, 30), (3, 24, 30), (3, 27, 30),
          (3, 15, 30), (3, 15, 33), (3, 18, 33), (3, 12, 36), (3, 24, 36),
          (6, 0, 15), (6, 3, 15), (6, 12, 15), (9, 0, 15),
          (15, 0, 3), (15, 0, 6), (15, 3, 6), (15, 0, 9), (15, 3, 9),
          (15, 6, 9), (15, 0, 15)] : List (Nat × Nat × Nat)) := by
      have he12 : P.e12 = 0 ∨ P.e12 = 3 ∨ P.e12 = 6 := by linOmega
      rcases he22 with h22 | h22 | h22 <;> rcases he12 with h12 | h12 | h12 <;>
        (try (rw [h22, h12]; decide)) <;> linOmega
    refine root_iff_of_covered_ref h3 15 P.e12 P.e22 P.t1 P.t2
      (any_of_reps P h3 15 P.e12 P.e22 hrep) ?_
    intro R hRm hR11 hR12 hR22 hRt1 hRt2
    exact sameKernelL_col h3 hRm hRt1 hRt2 hR22 (by linOmega) (by linOmega)
  -- now P.e22 ≥ 12; e11 big and e22 big: generic
  rcases Decidable.em (12 ≤ P.e11) with h11b | h11b
  · have h22b : 12 ≤ P.e22 := by linOmega
    refine root_iff_of_covered_ref h3 15 0 15 P.t1 P.t2
      (any_of_reps P h3 15 0 15 (by decide)) ?_
    intro R hRm hR11 hR12 hR22 hRt1 hRt2
    exact sameKernelL_gen h3 hRm hRt1 hRt2
      (genforce_big h11b h22b)
      (genforce_big (by linOmega) (by linOmega))
  -- e11 ∈ {3, 6, 9} from here, and e22 ≥ 15 (e22 = 12 was box 1)
  have h11s : P.e11 = 3 ∨ P.e11 = 6 ∨ P.e11 = 9 := by linOmega
  have h22b : 15 ≤ P.e22 := by linOmega
  rcases h11s with h11v | h11v | h11v
  -- ───────────── e11 = 3 ─────────────
  · rcases Decidable.em (P.e22 ≤ 27) with h27 | h27
    · exact root_iff_of_covered h3 (any_of_box2 P h3 h11v h22b h27)
    have h30 : 30 ≤ P.e22 := by linOmega
    -- S1: e12 ≤ 6
    rcases Decidable.em (P.e12 ≤ 6) with hS1 | hS1
    · have he12 : P.e12 = 0 ∨ P.e12 = 3 ∨ P.e12 = 6 := by linOmega
      rcases he12 with h12v | h12v | h12v
      · -- axis
        refine root_iff_of_covered_ref h3 3 0 30 P.t1 P.t2
          (any_of_reps P h3 3 0 30 (by decide)) ?_
        intro R hRm hR11 hR12 hR22 hRt1 hRt2
        exact sameKernelL_axis h3 hRm hRt1 hRt2 (by linOmega) h12v hR12
          h22b (by linOmega)
      · refine root_iff_of_covered_ref h3 3 3 30 P.t1 P.t2
          (any_of_reps P h3 3 3 30 (by decide)) ?_
        intro R hRm hR11 hR12 hR22 hRt1 hRt2
        exact sameKernelL_of_rowforce h3 hRm hRt1 hRt2
          (rowforce_S1nz (Or.inl rfl) h11v h30 h12v hR11 (by linOmega) hR12)
          (rowforce_S1nz (Or.inl rfl) hR11 (by linOmega) hR12 h11v h30 h12v)
          (by linOmega)
      · refine root_iff_of_covered_ref h3 3 6 30 P.t1 P.t2
          (any_of_reps P h3 3 6 30 (by decide)) ?_
        intro R hRm hR11 hR12 hR22 hRt1 hRt2
        exact sameKernelL_of_rowforce h3 hRm hRt1 hRt2
          (rowforce_S1nz (Or.inr rfl) h11v h30 h12v hR11 (by linOmega) hR12)
          (rowforce_S1nz (Or.inr rfl) hR11 (by linOmega) hR12 h11v h30 h12v)
          (by linOmega)
    -- S2: e12 ≥ e22 − 6
    rcases Decidable.em (P.e22 ≤ P.e12 + 6) with hS2 | hS2
    · have he12 : P.e12 + 3 = P.e22 ∨ P.e12 + 6 = P.e22 := by linOmega
      rcases he12 with h12v | h12v
      · refine root_iff_of_covered_ref h3 3 27 30 P.t1 P.t2
          (any_of_reps P h3 3 27 30 (by decide)) ?_
        intro R hRm hR11 hR12 hR22 hRt1 hRt2
        exact sameKernelL_of_rowforce h3 hRm hRt1 hRt2
          (rowforce_S2 (Or.inl rfl) h11v h30 h12v hR11 (by linOmega) (by linOmega))
          (rowforce_S2 (Or.inl rfl) hR11 (by linOmega) (by linOmega) h11v h30 h12v)
          (by linOmega)
      · refine root_iff_of_covered_ref h3 3 24 30 P.t1 P.t2
          (any_of_reps P h3 3 24 30 (by decide)) ?_
        intro R hRm hR11 hR12 hR22 hRt1 hRt2
        exact sameKernelL_of_rowforce h3 hRm hRt1 hRt2
          (rowforce_S2 (Or.inr rfl) h11v h30 h12v hR11 (by linOmega) (by linOmega))
          (rowforce_S2 (Or.inr rfl) hR11 (by linOmega) (by linOmega) h11v h30 h12v)
          (by linOmega)
    -- S3: |2e12 − e22| ≤ 4 ⟺ 2e12 ∈ {e22−3, e22, e22+3}
    rcases Decidable.em (2 * P.e12 + 4 ≥ P.e22 ∧ 2 * P.e12 ≤ P.e22 + 4)
      with hS3 | hS3
    · have hδ : 2 * P.e12 + 3 = P.e22 ∨ 2 * P.e12 = P.e22
          ∨ 2 * P.e12 = P.e22 + 3 := by linOmega
      rcases hδ with hδv | hδv | hδv
      · refine root_iff_of_covered_ref h3 3 15 33 P.t1 P.t2
          (any_of_reps P h3 3 15 33 (by decide)) ?_
        intro R hRm hR11 hR12 hR22 hRt1 hRt2
        refine sameKernelL_S3 h3 hRm hRt1 hRt2 (δ := -3)
          (Or.inl rfl) h11v h30 (by linOmega) hR11 (by linOmega) (by linOmega)
      · refine root_iff_of_covered_ref h3 3 15 30 P.t1 P.t2
          (any_of_reps P h3 3 15 30 (by decide)) ?_
        intro R hRm hR11 hR12 hR22 hRt1 hRt2
        refine sameKernelL_S3 h3 hRm hRt1 hRt2 (δ := 0)
          (Or.inr (Or.inl rfl)) h11v h30 (by linOmega) hR11 (by linOmega) (by linOmega)
      · refine root_iff_of_covered_ref h3 3 18 33 P.t1 P.t2
          (any_of_reps P h3 3 18 33 (by decide)) ?_
        intro R hRm hR11 hR12 hR22 hRt1 hRt2
        refine sameKernelL_S3 h3 hRm hRt1 hRt2 (δ := 3)
          (Or.inr (Or.inr rfl)) h11v h30 (by linOmega) hR11 (by linOmega) (by linOmega)
    -- S4: 3e12 ∈ {e22, 2e22}
    rcases Decidable.em (3 * P.e12 = P.e22) with hS4a | hS4a
    · refine root_iff_of_covered_ref h3 3 12 36 P.t1 P.t2
        (any_of_reps P h3 3 12 36 (by decide)) ?_
      intro R hRm hR11 hR12 hR22 hRt1 hRt2
      refine sameKernelL_S4 h3 hRm hRt1 hRt2 (b₀ := 1)
        (Or.inl rfl) h11v h30 (by linOmega) hR11 (by linOmega) (by linOmega)
    rcases Decidable.em (3 * P.e12 = 2 * P.e22) with hS4b | hS4b
    · refine root_iff_of_covered_ref h3 3 24 36 P.t1 P.t2
        (any_of_reps P h3 3 24 36 (by decide)) ?_
      intro R hRm hR11 hR12 hR22 hRt1 hRt2
      refine sameKernelL_S4 h3 hRm hRt1 hRt2 (b₀ := 2)
        (Or.inr rfl) h11v h30 (by linOmega) hR11 (by linOmega) (by linOmega)
    -- S5: generic
    · refine root_iff_of_covered_ref h3 15 0 15 P.t1 P.t2
        (any_of_reps P h3 15 0 15 (by decide)) ?_
      intro R hRm hR11 hR12 hR22 hRt1 hRt2
      refine sameKernelL_gen h3 hRm hRt1 hRt2
        (genforce_S5 h11v h30 hd22 (by linOmega) (by linOmega) (by linOmega)
          (by linOmega) (by linOmega))
        (genforce_big (by linOmega) (by linOmega))
  -- ───────────── e11 = 6 ─────────────
  · rcases Decidable.em (P.e12 = 0) with h12v | h12v
    · refine root_iff_of_covered_ref h3 6 0 15 P.t1 P.t2
        (any_of_reps P h3 6 0 15 (by decide)) ?_
      intro R hRm hR11 hR12 hR22 hRt1 hRt2
      exact sameKernelL_axis h3 hRm hRt1 hRt2 (by linOmega) h12v hR12
        h22b (by linOmega)
    rcases Decidable.em (P.e12 = 3) with h12v3 | h12v3
    · refine root_iff_of_covered_ref h3 6 3 15 P.t1 P.t2
        (any_of_reps P h3 6 3 15 (by decide)) ?_
      intro R hRm hR11 hR12 hR22 hRt1 hRt2
      exact sameKernelL_of_rowforce h3 hRm hRt1 hRt2
        (rowforce_col6straight h11v h22b h12v3 hR11 (by linOmega) hR12)
        (rowforce_col6straight hR11 (by linOmega) hR12 h11v h22b h12v3)
        (by linOmega)
    rcases Decidable.em (P.e12 + 3 = P.e22) with h12vc | h12vc
    · refine root_iff_of_covered_ref h3 6 12 15 P.t1 P.t2
        (any_of_reps P h3 6 12 15 (by decide)) ?_
      intro R hRm hR11 hR12 hR22 hRt1 hRt2
      exact sameKernelL_of_rowforce h3 hRm hRt1 hRt2
        (rowforce_col6 h11v h22b h12vc hR11 (by linOmega) (by linOmega))
        (rowforce_col6 hR11 (by linOmega) (by linOmega) h11v h22b h12vc)
        (by linOmega)
    · refine root_iff_of_covered_ref h3 15 0 15 P.t1 P.t2
        (any_of_reps P h3 15 0 15 (by decide)) ?_
      intro R hRm hR11 hR12 hR22 hRt1 hRt2
      refine sameKernelL_gen h3 hRm hRt1 hRt2
        (genforce_mid (by linOmega) (by linOmega) (by linOmega) (by linOmega) (by linOmega))
        (genforce_big (by linOmega) (by linOmega))
  -- ───────────── e11 = 9 ─────────────
  · rcases Decidable.em (P.e12 = 0) with h12v | h12v
    · refine root_iff_of_covered_ref h3 9 0 15 P.t1 P.t2
        (any_of_reps P h3 9 0 15 (by decide)) ?_
      intro R hRm hR11 hR12 hR22 hRt1 hRt2
      exact sameKernelL_axis h3 hRm hRt1 hRt2 (by linOmega) h12v hR12
        h22b (by linOmega)
    · refine root_iff_of_covered_ref h3 15 0 15 P.t1 P.t2
        (any_of_reps P h3 15 0 15 (by decide)) ?_
      intro R hRm hR11 hR12 hR22 hRt1 hRt2
      refine sameKernelL_gen h3 hRm hRt1 hRt2
        (genforce_mid (by linOmega) (by linOmega) (by linOmega) (by linOmega) (by linOmega))
        (genforce_big (by linOmega) (by linOmega))

/-- The based m = 3 iff (mirror of `qRedPredAt_iff_central5`'s
derivation). -/
theorem qS4_based_iff_m3 (P : Shape) (h3 : P.m = 3) :
    ∃ c : SigLit, ∀ p q : QC P,
      qS4At c P p q = true ↔ (q = p * zC P ∨ q = p * invC (zC P)) := by
  obtain ⟨c, _, hroot⟩ := qS4_root_iff_m3 P h3
  refine ⟨c, fun p q => ?_⟩
  rw [qS4At_root_transport h3 c p q, hroot (invC p * q)]
  constructor
  · rintro (h | h)
    · exact Or.inl ((mul_eq_iff_eq_invC_mul p (zC P) q).mpr h.symm).symm
    · exact Or.inr
        ((mul_eq_iff_eq_invC_mul p (invC (zC P)) q).mpr h.symm).symm
  · rintro (rfl | rfl)
    · exact Or.inl ((mul_eq_iff_eq_invC_mul p (zC P) _).mp rfl).symm
    · exact Or.inr ((mul_eq_iff_eq_invC_mul p (invC (zC P)) _).mp rfl).symm

/-- **The m = 3 fiber preservation** (the analogue of `fiber_pres`,
G1 finding 11 packaging: the literal never appears in the statement). -/
theorem fiber_pres_m3 (P : Shape) (h3 : P.m = 3) (φ : BlackAutC P)
    (p : QC P) (k : Int) :
    ∃ j : Int, φ.toFun (p * zPowC P k) = φ.toFun p * zPowC P j := by
  obtain ⟨c, hbased⟩ := qS4_based_iff_m3 P h3
  have hnat : ∀ n : Nat, ∃ j : Int,
      φ.toFun (p * zPowC P (n : Int)) = φ.toFun p * zPowC P j := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      show φ.toFun (p * zPowC P 0) = φ.toFun p * zPowC P 0
      rw [zPowC_zero, mul_one', mul_one']
    | succ n ih =>
      obtain ⟨j, hj⟩ := ih
      have hcast : p * zPowC P ((n + 1 : Nat) : Int)
          = p * zPowC P ((n : Int) + 1) :=
        congrArg (fun t => p * zPowC P t) (by linOmega)
      rw [hcast, ← mul_zPowC_succ]
      have hred : qS4At c P (p * zPowC P (n : Int))
          ((p * zPowC P (n : Int)) * zC P) = true :=
        (hbased _ _).mpr (Or.inl rfl)
      have hred' : qS4At c P (φ.toFun (p * zPowC P (n : Int)))
          (φ.toFun ((p * zPowC P (n : Int)) * zC P)) = true := by
        rw [maps_qS4At_iff h3 c φ]
        exact hred
      rcases (hbased _ _).mp hred' with h5 | h5
      · exact ⟨j + 1, by rw [h5, hj, mul_zPowC_succ]⟩
      · exact ⟨j - 1, by rw [h5, hj, mul_zPowC_pred]⟩
  have hneg : ∀ n : Nat, ∃ j : Int,
      φ.toFun (p * zPowC P (-(n : Int))) = φ.toFun p * zPowC P j := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      show φ.toFun (p * zPowC P 0) = φ.toFun p * zPowC P 0
      rw [zPowC_zero, mul_one', mul_one']
    | succ n ih =>
      obtain ⟨j, hj⟩ := ih
      have hcast : p * zPowC P (-((n + 1 : Nat) : Int))
          = p * zPowC P ((-(n : Int)) - 1) :=
        congrArg (fun t => p * zPowC P t) (by linOmega)
      rw [hcast, ← mul_zPowC_pred]
      have hred : qS4At c P (p * zPowC P (-(n : Int)))
          ((p * zPowC P (-(n : Int))) * invC (zC P)) = true :=
        (hbased _ _).mpr (Or.inr rfl)
      have hred' : qS4At c P (φ.toFun (p * zPowC P (-(n : Int))))
          (φ.toFun ((p * zPowC P (-(n : Int))) * invC (zC P))) = true := by
        rw [maps_qS4At_iff h3 c φ]
        exact hred
      rcases (hbased _ _).mp hred' with h5 | h5
      · exact ⟨j + 1, by rw [h5, hj, mul_zPowC_succ]⟩
      · exact ⟨j - 1, by rw [h5, hj, mul_zPowC_pred]⟩
  rcases Decidable.em (0 ≤ k) with hk | hk
  · have hcast : p * zPowC P k = p * zPowC P ((k.toNat : Nat) : Int) :=
      congrArg (fun t => p * zPowC P t) (by linOmega)
    rw [hcast]
    exact hnat k.toNat
  · have hcast : p * zPowC P k = p * zPowC P (-(((-k).toNat : Nat) : Int)) :=
      congrArg (fun t => p * zPowC P t) (by linOmega)
    rw [hcast]
    exact hneg (-k).toNat

end QC

end Census
