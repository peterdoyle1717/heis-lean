/-
# Census.Red5 — red soundness for ALL census shapes with m ≥ 5 (packet P4b)

Implements the G1-APPROVED P4b design (consult `20260611-p4b-thin-g1-*`):
the thin classes at 5 ≤ m ≤ 8 close the red layer.  Components:

  * `kernelTrivial_TAgen` — generic-e12 thin-a shapes have trivial
    ≤8-kernel (the a = ±1 classes do not complete), so the existing
    Red17 chain applies;
  * the two-quotient transfer: `sameKernel8 P P'` (the shapes agree on
    lattice membership over the `|i|, |j| ≤ 8` box) transports the
    word-equality relation, the `Bool` distance predicates, and the
    root sink characterisation between shapes;
  * six class normal forms (DT/TC/TA0/TAm2m/TAmBig/TAd), each proved
    ⟺ `memN` on the box for the wild shape AND its reference (with the
    central congruence first-class per finding 2);
  * the reference certificates of Census/RedThinCert.lean;
  * the ASSEMBLY: `qRootRedPred_iff_central5` — for EVERY census shape
    with m ≥ 5 the root distance-4 sink set is exactly {zC, invC zC} —
    and its based corollary.  This completes the campaign's red layer
    for T1a.
-/

import Census.Red17
import Census.RedThinCert

namespace Census

open Heisenberg

namespace QC

/-! ### Small-integer helpers -/

/-- `x·n` small in absolute value forces `x ∈ {0, ±1}`. -/
theorem int_mem_pm_one_of_natAbs_mul {x : Int} {n : Nat} (_hn : 0 < n)
    (h : (x * (n : Int)).natAbs < 2 * n) : x = 0 ∨ x = 1 ∨ x = -1 := by
  have h1 : x.natAbs * n < 2 * n := by
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h
  have h2 : x.natAbs < 2 := by
    rcases Nat.lt_or_ge x.natAbs 2 with h2 | h2
    · exact h2
    · exfalso
      have h3 := Nat.mul_le_mul_right n h2
      omega
  omega

/-- An `n`-divisible integer of absolute value `< 2n` is `0` or `±n`. -/
theorem int_dvd_small {x : Int} {n : Nat} (_hn : 0 < n)
    (hd : (n : Int) ∣ x) (hb : x.natAbs < 2 * n) :
    x = 0 ∨ x = (n : Int) ∨ x = -(n : Int) := by
  obtain ⟨c, rfl⟩ := hd
  have hb' : n * c.natAbs < 2 * n := by
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hb
    exact hb
  have h2 : c.natAbs < 2 := by
    rcases Nat.lt_or_ge c.natAbs 2 with h | h
    · exact h
    · exfalso
      have h3 := Nat.mul_le_mul_left n h
      omega
  have hc : c = 0 ∨ c = 1 ∨ c = -1 := by omega
  rcases hc with rfl | rfl | rfl
  · left; exact Int.mul_zero _
  · right; left; exact Int.mul_one _
  · right; right; rw [Int.mul_neg, Int.mul_one]

/-- A positive multiple of `m` that is `≤ 8 < 2m` equals `m`. -/
theorem mult_eq_m_of_le8 (P : Shape) {x : Nat} (hdvd : P.m ∣ x)
    (hpos : 0 < x) (hle : x ≤ 8) (hm5 : 5 ≤ P.m) : x = P.m := by
  obtain ⟨c, rfl⟩ := hdvd
  rcases c with _ | _ | c
  · omega
  · omega
  · exfalso
    have : P.m * 2 ≤ P.m * (c + 1 + 1) := Nat.mul_le_mul_left P.m (by omega)
    omega

/-- A multiple of `m` strictly below `m` is `0`. -/
theorem mult_lt_m_eq_zero (P : Shape) {x : Nat} (hdvd : P.m ∣ x)
    (hlt : x < P.m) : x = 0 := by
  obtain ⟨c, rfl⟩ := hdvd
  rcases c with _ | c
  · omega
  · exfalso
    have : P.m * 1 ≤ P.m * (c + 1) := Nat.mul_le_mul_left P.m (by omega)
    omega

/-- A multiple of `m ≤ 8` exceeding 8 is `2m` or `≥ 3m`. -/
theorem mult_gt8_cases (P : Shape) {x : Nat} (hdvd : P.m ∣ x)
    (hgt : 8 < x) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8) :
    x = 2 * P.m ∨ 3 * P.m ≤ x := by
  obtain ⟨c, rfl⟩ := hdvd
  rcases c with _ | _ | _ | c
  · omega
  · omega
  · left; omega
  · right
    have : P.m * 3 ≤ P.m * (c + 1 + 1 + 1) := Nat.mul_le_mul_left P.m (by omega)
    omega

/-- A multiple of `m` exceeding `m` is at least `2m`. -/
theorem mult_gt_m_ge_2m (P : Shape) {x : Nat} (hdvd : P.m ∣ x)
    (hgt : P.m < x) : 2 * P.m ≤ x := by
  obtain ⟨c, rfl⟩ := hdvd
  rcases c with _ | _ | c
  · omega
  · omega
  · have : P.m * 2 ≤ P.m * (c + 1 + 1) := Nat.mul_le_mul_left P.m (by omega)
    omega

/-! ### TAgen: generic-e12 thin-a shapes are kernel-trivial -/

/-- **Kernel triviality for generic thin-a shapes** (`e11 = m ≤ 8`,
`e22 > 8`, `e12 ∉ {0, m, e22 − m}`): no `a = ±1` kernel class
completes, so the kernel is central and the closed-loop certificate
kills it. -/
theorem kernelTrivial_TAgen (P : Shape) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8)
    (h11 : P.e11 = P.m) (h22 : 8 < P.e22)
    (h0 : P.e12 ≠ 0) (hm' : P.e12 ≠ P.m) (hd : P.e12 ≠ P.e22 - P.m) :
    kernelTrivial P := by
  intro w hw h
  obtain ⟨a, b, hi, hj, hk⟩ := h
  have hib : (evalWordH w).i.natAbs ≤ 8 :=
    Nat.le_trans (evalWordH_i_natAbs_le w)
      (Nat.le_trans (aCount_le_length w) hw)
  have hjb : (evalWordH w).j.natAbs ≤ 8 :=
    Nat.le_trans (evalWordH_j_natAbs_le w)
      (Nat.le_trans (cCount_le_length w) hw)
  have hdvdj : (P.m : Int) ∣ (evalWordH w).j := by
    rw [hj]
    exact Int.dvd_add (dvd_mul_left' (dvdI_e12 P) a)
      (dvd_mul_left' (dvdI_e22 P) b)
  have hjval : (evalWordH w).j = 0 ∨ (evalWordH w).j = (P.m : Int)
      ∨ (evalWordH w).j = -(P.m : Int) :=
    int_dvd_small (by omega) hdvdj (by omega)
  have ha : a = 0 ∨ a = 1 ∨ a = -1 := by
    apply int_mem_pm_one_of_natAbs_mul (n := P.m) (by omega)
    rw [h11] at hi
    rw [← hi]
    omega
  have h12lt := P.e12_lt
  rcases ha with rfl | rfl | rfl
  · -- a = 0: central kernel
    have hj' : (evalWordH w).j = b * (P.e22 : Int) := by
      rw [hj, Int.zero_mul, Int.zero_add]
    have hj0 : (evalWordH w).j = 0 := by
      refine int_eq_zero_of_dvd_of_natAbs_lt (m := P.e22) ?_ (by omega)
      rw [hj']; exact Int.dvd_mul_left _ _
    have hb0 : b = 0 := by
      rw [hj0] at hj'
      rcases Int.mul_eq_zero.mp hj'.symm with h' | h'
      · exact h'
      · exact absurd h' (ne22I P)
    have hi0 : (evalWordH w).i = 0 := by rw [hi, Int.zero_mul]
    have hk0 : (evalWordH w).k = 0 := by
      refine int_eq_zero_of_dvd_of_natAbs_lt (m := P.m) ?_ ?_
      · have hkk := hk
        rw [hb0, Int.zero_mul, Int.zero_mul, Int.add_zero,
          Int.sub_zero] at hkk
        exact hkk
      · have := evalWordH_k_natAbs_le_four hw hi0 hj0
        omega
    ext
    · rw [hi0]; rfl
    · rw [hj0]; rfl
    · rw [hk0]; rfl
  · -- a = 1: contradiction
    exfalso
    have hb3 : b = 0 ∨ b = 1 ∨ b = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := P.e22) (by omega)
      have hbe : b * (P.e22 : Int)
          = (evalWordH w).j - 1 * (P.e12 : Int) := by
        rw [hj]; omega
      rw [hbe]
      omega
    rcases hb3 with rfl | rfl | rfl <;>
      rcases hjval with hjv | hjv | hjv <;> omega
  · -- a = -1: contradiction
    exfalso
    have hb3 : b = 0 ∨ b = 1 ∨ b = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := P.e22) (by omega)
      have hbe : b * (P.e22 : Int)
          = (evalWordH w).j - (-1) * (P.e12 : Int) := by
        rw [hj]; omega
      rw [hbe]
      omega
    rcases hb3 with rfl | rfl | rfl <;>
      rcases hjval with hjv | hjv | hjv <;> omega

/-! ### The two-quotient transfer -/

/-- Two shapes agree on lattice membership over the `|i|, |j| ≤ 8`
box (the reach of length-≤8 word differences). -/
def sameKernel8 (P P' : Shape) : Prop :=
  ∀ d : H, d.i.natAbs ≤ 8 → d.j.natAbs ≤ 8 → (memN P d ↔ memN P' d)

/-- Word-equality transfers along `sameKernel8` on combined length ≤ 8. -/
theorem evalWordC_eq_transfer {P P' : Shape} (h : sameKernel8 P P')
    {u v : Word} (hsum : u.length + v.length ≤ 8) :
    (evalWordC P u = evalWordC P v) ↔ (evalWordC P' u = evalWordC P' v) := by
  rw [evalWordC_eq_iff_memN, evalWordC_eq_iff_memN]
  apply h
  · have h1 := evalWordH_i_natAbs_le u
    have h2 := evalWordH_i_natAbs_le v
    have h3 := aCount_le_length u
    have h4 := aCount_le_length v
    show ((evalWordH u).i + -(evalWordH v).i).natAbs ≤ 8
    omega
  · have h1 := evalWordH_j_natAbs_le u
    have h2 := evalWordH_j_natAbs_le v
    have h3 := cCount_le_length u
    have h4 := cCount_le_length v
    show ((evalWordH u).j + -(evalWordH v).j).natAbs ≤ 8
    omega

/-- Root distance (≤ r) transfers along `sameKernel8`. -/
theorem qDistLe_transfer2 {P P' : Shape} (h : sameKernel8 P P')
    (u : Word) (r : Nat) (hlen : u.length + r ≤ 8) :
    qDistLe P r (evalWordC P u) = qDistLe P' r (evalWordC P' u) := by
  rw [Bool.eq_iff_iff, qDistLe_iff, qDistLe_iff]
  constructor
  · rintro ⟨w, hw, hwq⟩
    refine ⟨w, hw, ?_⟩
    have hwlen := length_le_of_mem_wordsUpToLength hw
    exact (evalWordC_eq_transfer h (by omega)).mp hwq
  · rintro ⟨w, hw, hwq⟩
    refine ⟨w, hw, ?_⟩
    have hwlen := length_le_of_mem_wordsUpToLength hw
    exact (evalWordC_eq_transfer h (by omega)).mpr hwq

/-- Root distance (= r) transfers along `sameKernel8`. -/
theorem qDistEq_transfer2 {P P' : Shape} (h : sameKernel8 P P')
    (u : Word) (r : Nat) (hlen : u.length + r ≤ 8) :
    qDistEq P r (evalWordC P u) = qDistEq P' r (evalWordC P' u) := by
  unfold qDistEq
  rw [qDistLe_transfer2 h u r hlen, qDistLe_transfer2 h u (r - 1) (by omega)]

/-- Per-neighbour transfer at a length-4 word. -/
theorem neighbor_dist2 {P P' : Shape} (h : sameKernel8 P P')
    (u : Word) (hu : u.length = 4) (s : Step) :
    qDistEq P 3 (evalWordC P u * evalStepC P s)
      = qDistEq P' 3 (evalWordC P' u * evalStepC P' s) := by
  rw [← evalWordC_append_step, ← evalWordC_append_step]
  exact qDistEq_transfer2 h (u ++ [s]) 3
    (by rw [List.length_append]; simp; omega)

/-- Root sink predicate transfers along `sameKernel8` at length-4
words. -/
theorem qRootRedPred_transfer2 {P P' : Shape} (h : sameKernel8 P P')
    (u : Word) (hu : u.length = 4) :
    qRootRedPred P (evalWordC P u) = qRootRedPred P' (evalWordC P' u) := by
  unfold qRootRedPred
  rw [qDistEq_transfer2 h u 4 (by omega)]
  congr 1
  unfold qBlackNeighbors
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [← evalStepC_Am P, ← evalStepC_Cm P, ← evalStepC_Ap P, ← evalStepC_Cp P,
    ← evalStepC_Am P', ← evalStepC_Cm P', ← evalStepC_Ap P', ← evalStepC_Cp P',
    neighbor_dist2 h u hu .Ap, neighbor_dist2 h u hu .Am,
    neighbor_dist2 h u hu .Cp, neighbor_dist2 h u hu .Cm]

theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  rw [Bool.and_eq_true] at h; exact h.1

theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  rw [Bool.and_eq_true] at h; exact h.2

/-- The two `sameSet` copies are the same function. -/
theorem sameSetT_eq_sameSet :
    @sameSetT = @sameSet := rfl

/-- Unpacking a `sinkCheck` certificate into the sink
characterisation on that shape. -/
theorem sinkCheck_spec (P : Shape) (hc : sinkCheck P = true) (q : QC P) :
    qRootRedPred P q = true ↔ q = zC P ∨ q = invC (zC P) := by
  unfold sinkCheck at hc
  rw [sameSetT_eq_sameSet] at hc
  have hpair := mem_of_sameSet_pair
    ((qEndpointsUpTo P 4).eraseDups.filter fun q => qRootRedPred P q)
    (zC P) (invC (zC P)) q hc
  constructor
  · intro h
    have hd4 : qDistEq P 4 q = true := band_left h
    have hle4 : qDistLe P 4 q = true := band_left hd4
    obtain ⟨u, hu_mem, hu_eval⟩ := (qDistLe_iff P 4 q).mp hle4
    have hqmem : q ∈ (qEndpointsUpTo P 4).eraseDups :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨u, hu_mem, hu_eval⟩)
    exact hpair.mp (List.mem_filter.mpr ⟨hqmem, h⟩)
  · intro h
    have hq : q ∈ (qEndpointsUpTo P 4).eraseDups.filter
        fun q => qRootRedPred P q := hpair.mpr h
    exact (List.mem_filter.mp hq).2

/-- **Sink characterisation by transfer to a certified reference.** -/
theorem qRootRedPred_iff_central_ofTransfer {P P' : Shape}
    (h : sameKernel8 P P') (hc : sinkCheck P' = true) (q : QC P) :
    qRootRedPred P q = true ↔ q = zC P ∨ q = invC (zC P) := by
  have spec' := sinkCheck_spec P' hc
  constructor
  · intro hq
    have hd4 : qDistEq P 4 q = true := band_left hq
    have hle4 : qDistLe P 4 q = true := band_left hd4
    obtain ⟨u, hu_mem, hu_eval⟩ := (qDistLe_iff P 4 q).mp hle4
    have hu4 : u.length = 4 :=
      length_eq_four_of_qDistEq4 P hu_mem (by rw [hu_eval]; exact hd4)
    have hP' : qRootRedPred P' (evalWordC P' u) = true := by
      rw [← qRootRedPred_transfer2 h u hu4, hu_eval]
      exact hq
    rcases (spec' (evalWordC P' u)).mp hP' with hZ | hZi
    · left
      have hz' : evalWordC P' u = evalWordC P' [.Ap, .Cp, .Am, .Cm] := by
        rw [hZ, evalWordC_eq, evalWordH_wordZ]
        rfl
      have hz : evalWordC P u = evalWordC P [.Ap, .Cp, .Am, .Cm] :=
        (evalWordC_eq_transfer h (by show u.length + 4 ≤ 8; omega)).mpr hz'
      rw [← hu_eval, hz, evalWordC_eq, evalWordH_wordZ]
      rfl
    · right
      have hz' : evalWordC P' u = evalWordC P' [.Cp, .Ap, .Cm, .Am] := by
        rw [hZi, evalWordC_eq, evalWordH_wordZinv, ← invC_zC_eq]
      have hz : evalWordC P u = evalWordC P [.Cp, .Ap, .Cm, .Am] :=
        (evalWordC_eq_transfer h (by show u.length + 4 ≤ 8; omega)).mpr hz'
      rw [← hu_eval, hz, evalWordC_eq, evalWordH_wordZinv, ← invC_zC_eq]
  · intro hq
    rcases hq with rfl | rfl
    · have he : evalWordC P [.Ap, .Cp, .Am, .Cm] = zC P := by
        rw [evalWordC_eq, evalWordH_wordZ]
        rfl
      rw [← he, qRootRedPred_transfer2 h _ rfl]
      have he' : evalWordC P' [.Ap, .Cp, .Am, .Cm] = zC P' := by
        rw [evalWordC_eq, evalWordH_wordZ]
        rfl
      rw [he']
      exact (spec' (zC P')).mpr (Or.inl rfl)
    · have he : evalWordC P [.Cp, .Ap, .Cm, .Am] = invC (zC P) := by
        rw [evalWordC_eq, evalWordH_wordZinv, ← invC_zC_eq]
      rw [← he, qRootRedPred_transfer2 h _ rfl]
      have he' : evalWordC P' [.Cp, .Ap, .Cm, .Am] = invC (zC P') := by
        rw [evalWordC_eq, evalWordH_wordZinv, ← invC_zC_eq]
      rw [he']
      exact (spec' (invC (zC P'))).mpr (Or.inr rfl)

/-! ### Class normal forms

Each form carries the witness-range disjunction and the central
congruence first-class (P4b finding 2).  All coordinate equations are
closed per witness-literal by `omega`. -/

/-- DT (`e11 = e22 = m`, `e12 = 0`). -/
def formDT (M T1 T2 : Nat) (d : H) : Prop :=
  ∃ a b : Int, (a = 0 ∨ a = 1 ∨ a = -1) ∧ (b = 0 ∨ b = 1 ∨ b = -1)
    ∧ d.i = a * (M : Int) ∧ d.j = b * (M : Int)
    ∧ (M : Int) ∣ (d.k - (a * (T1 : Int) + b * (T2 : Int)))

/-- TC (`e22 = m`, `e11 > 8`, `e12 = 0`). -/
def formTC (M T2 : Nat) (d : H) : Prop :=
  ∃ b : Int, (b = 0 ∨ b = 1 ∨ b = -1)
    ∧ d.i = 0 ∧ d.j = b * (M : Int)
    ∧ (M : Int) ∣ (d.k - b * (T2 : Int))

/-- TA0 (`e11 = m`, `e12 = 0`, `e22 > 8`). -/
def formTA0 (M T1 : Nat) (d : H) : Prop :=
  ∃ a : Int, (a = 0 ∨ a = 1 ∨ a = -1)
    ∧ d.i = a * (M : Int) ∧ d.j = 0
    ∧ (M : Int) ∣ (d.k - a * (T1 : Int))

/-- TAm2m (`e11 = e12 = m`, `e22 = 2m`). -/
def formTAm2m (M T1 T2 : Nat) (d : H) : Prop :=
  ∃ a b : Int,
    ((a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0)
      ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1))
    ∧ d.i = a * (M : Int) ∧ d.j = a * (M : Int) + b * (2 * M : Nat)
    ∧ (M : Int) ∣ (d.k - (a * (T1 : Int) + b * (T2 : Int)))

/-- TAmBig (`e11 = e12 = m`, `e22 ≥ 3m`). -/
def formTAmBig (M T1 : Nat) (d : H) : Prop :=
  ∃ a : Int, (a = 0 ∨ a = 1 ∨ a = -1)
    ∧ d.i = a * (M : Int) ∧ d.j = a * (M : Int)
    ∧ (M : Int) ∣ (d.k - a * (T1 : Int))

/-- TAd (`e11 = m`, `e12 = e22 − m ∉ {0, m}`). -/
def formTAd (M T1 T2 : Nat) (d : H) : Prop :=
  ∃ a : Int, (a = 0 ∨ a = 1 ∨ a = -1)
    ∧ d.i = a * (M : Int) ∧ d.j = -a * (M : Int)
    ∧ (M : Int) ∣ (d.k - (a * (T1 : Int) + -a * (T2 : Int)))

/-! ### memN ⟺ form, per class -/

theorem memN_iff_formDT (P : Shape) (hm5 : 5 ≤ P.m)
    (h11 : P.e11 = P.m) (h12 : P.e12 = 0) (h22 : P.e22 = P.m)
    {d : H} (hi8 : d.i.natAbs ≤ 8) (hj8 : d.j.natAbs ≤ 8) :
    memN P d ↔ formDT P.m P.t1 P.t2 d := by
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    rw [h11] at hi
    rw [h12, h22, Int.natCast_zero, Int.mul_zero, Int.zero_add] at hj
    have ha : a = 0 ∨ a = 1 ∨ a = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := P.m) (by omega)
      rw [← hi]; omega
    have hb : b = 0 ∨ b = 1 ∨ b = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := P.m) (by omega)
      rw [← hj]; omega
    exact ⟨a, b, ha, hb, hi, hj, hk⟩
  · rintro ⟨a, b, ha, hb, hi, hj, hk⟩
    refine ⟨a, b, ?_, ?_, hk⟩
    · rw [hi, h11]
    · rw [hj, h12, h22, Int.natCast_zero, Int.mul_zero, Int.zero_add]

theorem memN_iff_formTC (P : Shape) (hm5 : 5 ≤ P.m)
    (h11 : 8 < P.e11) (h12 : P.e12 = 0) (h22 : P.e22 = P.m)
    {d : H} (hi8 : d.i.natAbs ≤ 8) (hj8 : d.j.natAbs ≤ 8) :
    memN P d ↔ formTC P.m P.t2 d := by
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    rw [h12, h22, Int.natCast_zero, Int.mul_zero, Int.zero_add] at hj
    have hi0 : d.i = 0 := by
      refine int_eq_zero_of_dvd_of_natAbs_lt (m := P.e11) ?_ (by omega)
      rw [hi]; exact Int.dvd_mul_left _ _
    have ha0 : a = 0 := by
      rw [hi0] at hi
      rcases Int.mul_eq_zero.mp hi.symm with h' | h'
      · exact h'
      · exact absurd h' (ne11I P)
    have hb : b = 0 ∨ b = 1 ∨ b = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := P.m) (by omega)
      rw [← hj]; omega
    refine ⟨b, hb, hi0, hj, ?_⟩
    have hkk := hk
    rw [ha0, Int.zero_mul, Int.zero_add] at hkk
    exact hkk
  · rintro ⟨b, hb, hi0, hj, hk⟩
    refine ⟨0, b, ?_, ?_, ?_⟩
    · rw [hi0, Int.zero_mul]
    · rw [hj, h12, h22, Int.natCast_zero, Int.mul_zero, Int.zero_add]
    · rw [Int.zero_mul, Int.zero_add]; exact hk

theorem memN_iff_formTA0 (P : Shape) (hm5 : 5 ≤ P.m)
    (h11 : P.e11 = P.m) (h12 : P.e12 = 0) (h22 : 8 < P.e22)
    {d : H} (hi8 : d.i.natAbs ≤ 8) (hj8 : d.j.natAbs ≤ 8) :
    memN P d ↔ formTA0 P.m P.t1 d := by
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    rw [h11] at hi
    rw [h12, Int.natCast_zero, Int.mul_zero, Int.zero_add] at hj
    have ha : a = 0 ∨ a = 1 ∨ a = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := P.m) (by omega)
      rw [← hi]; omega
    have hj0 : d.j = 0 := by
      refine int_eq_zero_of_dvd_of_natAbs_lt (m := P.e22) ?_ (by omega)
      rw [hj]; exact Int.dvd_mul_left _ _
    have hb0 : b = 0 := by
      rw [hj0] at hj
      rcases Int.mul_eq_zero.mp hj.symm with h' | h'
      · exact h'
      · exact absurd h' (ne22I P)
    refine ⟨a, ha, hi, hj0, ?_⟩
    have hkk := hk
    rw [hb0, Int.zero_mul, Int.add_zero] at hkk
    exact hkk
  · rintro ⟨a, ha, hi, hj0, hk⟩
    refine ⟨a, 0, ?_, ?_, ?_⟩
    · rw [hi, h11]
    · rw [hj0, h12, Int.natCast_zero, Int.mul_zero, Int.zero_mul,
        Int.add_zero]
    · rw [Int.zero_mul, Int.add_zero]; exact hk

theorem memN_iff_formTAm2m (P : Shape) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8)
    (h11 : P.e11 = P.m) (h12 : P.e12 = P.m) (h22 : P.e22 = 2 * P.m)
    {d : H} (hi8 : d.i.natAbs ≤ 8) (hj8 : d.j.natAbs ≤ 8) :
    memN P d ↔ formTAm2m P.m P.t1 P.t2 d := by
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    rw [h11] at hi
    rw [h12, h22] at hj
    have ha : a = 0 ∨ a = 1 ∨ a = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := P.m) (by omega)
      rw [← hi]; omega
    have hcast : ((2 * P.m : Nat) : Int) = 2 * (P.m : Int) := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := 2 * P.m) (by omega)
      have hbe : b * ((2 * P.m : Nat) : Int)
          = d.j - a * (P.m : Int) := by
        rw [hj]; omega
      rw [hbe]
      rcases ha with rfl | rfl | rfl <;> omega
    refine ⟨a, b, ?_, hi, hj, hk⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
        | (left; exact ⟨rfl, rfl⟩)
        | (right; left; exact ⟨rfl, rfl⟩)
        | (right; right; left; exact ⟨rfl, rfl⟩)
        | (right; right; right; left; exact ⟨rfl, rfl⟩)
        | (right; right; right; right; exact ⟨rfl, rfl⟩)
        | (exfalso; omega)
  · rintro ⟨a, b, hab, hi, hj, hk⟩
    refine ⟨a, b, ?_, ?_, hk⟩
    · rw [hi, h11]
    · rw [hj, h12, h22]

theorem memN_iff_formTAmBig (P : Shape) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8)
    (h11 : P.e11 = P.m) (h12 : P.e12 = P.m) (h22 : 3 * P.m ≤ P.e22)
    {d : H} (hi8 : d.i.natAbs ≤ 8) (hj8 : d.j.natAbs ≤ 8) :
    memN P d ↔ formTAmBig P.m P.t1 d := by
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    rw [h11] at hi
    rw [h12] at hj
    have ha : a = 0 ∨ a = 1 ∨ a = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := P.m) (by omega)
      rw [← hi]; omega
    have hb : b = 0 ∨ b = 1 ∨ b = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := P.e22) (by omega)
      have hbe : b * (P.e22 : Int) = d.j - a * (P.m : Int) := by
        rw [hj]; omega
      rw [hbe]
      rcases ha with rfl | rfl | rfl <;> omega
    have hb0 : b = 0 := by
      rcases hb with rfl | rfl | rfl
      · rfl
      · exfalso; rcases ha with rfl | rfl | rfl <;> omega
      · exfalso; rcases ha with rfl | rfl | rfl <;> omega
    refine ⟨a, ha, hi, ?_, ?_⟩
    · rw [hj, hb0, Int.zero_mul, Int.add_zero]
    · have hkk := hk
      rw [hb0, Int.zero_mul, Int.add_zero] at hkk
      exact hkk
  · rintro ⟨a, ha, hi, hj, hk⟩
    refine ⟨a, 0, ?_, ?_, ?_⟩
    · rw [hi, h11]
    · rw [h12, Int.zero_mul, Int.add_zero, ← hj]
    · rw [Int.zero_mul, Int.add_zero]; exact hk

theorem memN_iff_formTAd (P : Shape) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8)
    (h11 : P.e11 = P.m) (h12 : P.e12 = P.e22 - P.m) (h22 : 8 < P.e22)
    (h12m : 2 * P.m ≤ P.e12)
    {d : H} (hi8 : d.i.natAbs ≤ 8) (hj8 : d.j.natAbs ≤ 8) :
    memN P d ↔ formTAd P.m P.t1 P.t2 d := by
  have hsub : (P.e12 : Int) = (P.e22 : Int) - (P.m : Int) := by
    have h1 : P.m ≤ P.e22 := by omega
    omega
  constructor
  · rintro ⟨a, b, hi, hj, hk⟩
    rw [h11] at hi
    have ha : a = 0 ∨ a = 1 ∨ a = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := P.m) (by omega)
      rw [← hi]; omega
    have hb : b = 0 ∨ b = 1 ∨ b = -1 := by
      apply int_mem_pm_one_of_natAbs_mul (n := P.e22) (by omega)
      have hbe : b * (P.e22 : Int) = d.j - a * (P.e12 : Int) := by
        rw [hj]; omega
      rw [hbe, hsub]
      rcases ha with rfl | rfl | rfl <;> omega
    have hba : b = -a := by
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
          | rfl
          | (exfalso; rw [hsub] at hj; omega)
    refine ⟨a, ha, hi, ?_, ?_⟩
    · rw [hj, hba, hsub]
      rcases ha with rfl | rfl | rfl <;> omega
    · have hkk := hk
      rw [hba] at hkk
      exact hkk
  · rintro ⟨a, ha, hi, hj, hk⟩
    refine ⟨a, -a, ?_, ?_, hk⟩
    · rw [hi, h11]
    · rw [hj, hsub]
      rcases ha with rfl | rfl | rfl <;> omega

/-! ### References and sameKernel8 instances -/

section Refs

variable (P : Shape) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8)

/-- Reference index for the `m`-stratum. -/
def refIdx : Fin 4 := ⟨P.m - 5, by omega⟩

theorem refIdx_val : (refIdx P hm5 hm8).val + 5 = P.m := by
  show P.m - 5 + 5 = P.m
  omega

/-- `t1` as a `Fin` over the reference modulus. -/
def refT1 : Fin ((refIdx P hm5 hm8).val + 5) :=
  ⟨P.t1, by have := P.t1_lt; show P.t1 < P.m - 5 + 5; omega⟩

/-- `t2` as a `Fin` over the reference modulus. -/
def refT2 : Fin ((refIdx P hm5 hm8).val + 5) :=
  ⟨P.t2, by have := P.t2_lt; show P.t2 < P.m - 5 + 5; omega⟩

/-- `0` as a `Fin` over the reference modulus. -/
def refT0 : Fin ((refIdx P hm5 hm8).val + 5) :=
  ⟨0, by show 0 < P.m - 5 + 5; omega⟩

end Refs

theorem sameKernel8_DT (P : Shape) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8)
    (h11 : P.e11 = P.m) (h12 : P.e12 = 0) (h22 : P.e22 = P.m) :
    sameKernel8 P (mkDT (refIdx P hm5 hm8) (refT1 P hm5 hm8) (refT2 P hm5 hm8)) := by
  intro d hi8 hj8
  rw [memN_iff_formDT P hm5 h11 h12 h22 hi8 hj8,
    memN_iff_formDT (mkDT (refIdx P hm5 hm8) (refT1 P hm5 hm8) (refT2 P hm5 hm8))
      (by show 5 ≤ P.m - 5 + 5; omega) rfl rfl rfl hi8 hj8]
  show formDT P.m P.t1 P.t2 d ↔ formDT (P.m - 5 + 5) P.t1 P.t2 d
  rw [show P.m - 5 + 5 = P.m from by omega]

theorem sameKernel8_TC (P : Shape) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8)
    (h11 : 8 < P.e11) (h12 : P.e12 = 0) (h22 : P.e22 = P.m) :
    sameKernel8 P (mkTC (refIdx P hm5 hm8) (refT2 P hm5 hm8)) := by
  intro d hi8 hj8
  rw [memN_iff_formTC P hm5 h11 h12 h22 hi8 hj8,
    memN_iff_formTC (mkTC (refIdx P hm5 hm8) (refT2 P hm5 hm8))
      (by show 5 ≤ P.m - 5 + 5; omega)
      (by show 8 < 2 * (P.m - 5 + 5); omega) rfl rfl hi8 hj8]
  show formTC P.m P.t2 d ↔ formTC (P.m - 5 + 5) P.t2 d
  rw [show P.m - 5 + 5 = P.m from by omega]

theorem sameKernel8_TA0 (P : Shape) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8)
    (h11 : P.e11 = P.m) (h12 : P.e12 = 0) (h22 : 8 < P.e22) :
    sameKernel8 P (mkTA0 (refIdx P hm5 hm8) (refT1 P hm5 hm8)) := by
  intro d hi8 hj8
  rw [memN_iff_formTA0 P hm5 h11 h12 h22 hi8 hj8,
    memN_iff_formTA0 (mkTA0 (refIdx P hm5 hm8) (refT1 P hm5 hm8))
      (by show 5 ≤ P.m - 5 + 5; omega) rfl rfl
      (by show 8 < 2 * (P.m - 5 + 5); omega) hi8 hj8]
  show formTA0 P.m P.t1 d ↔ formTA0 (P.m - 5 + 5) P.t1 d
  rw [show P.m - 5 + 5 = P.m from by omega]

theorem sameKernel8_TAm2m (P : Shape) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8)
    (h11 : P.e11 = P.m) (h12 : P.e12 = P.m) (h22 : P.e22 = 2 * P.m) :
    sameKernel8 P (mkTAm2m (refIdx P hm5 hm8) (refT1 P hm5 hm8) (refT2 P hm5 hm8)) := by
  intro d hi8 hj8
  rw [memN_iff_formTAm2m P hm5 hm8 h11 h12 h22 hi8 hj8,
    memN_iff_formTAm2m (mkTAm2m (refIdx P hm5 hm8) (refT1 P hm5 hm8) (refT2 P hm5 hm8))
      (by show 5 ≤ P.m - 5 + 5; omega) (by show P.m - 5 + 5 ≤ 8; omega)
      rfl rfl rfl hi8 hj8]
  show formTAm2m P.m P.t1 P.t2 d ↔ formTAm2m (P.m - 5 + 5) P.t1 P.t2 d
  rw [show P.m - 5 + 5 = P.m from by omega]

theorem sameKernel8_TAmBig (P : Shape) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8)
    (h11 : P.e11 = P.m) (h12 : P.e12 = P.m) (h22 : 3 * P.m ≤ P.e22) :
    sameKernel8 P (mkTAmBig (refIdx P hm5 hm8) (refT1 P hm5 hm8)) := by
  intro d hi8 hj8
  rw [memN_iff_formTAmBig P hm5 hm8 h11 h12 h22 hi8 hj8,
    memN_iff_formTAmBig (mkTAmBig (refIdx P hm5 hm8) (refT1 P hm5 hm8))
      (by show 5 ≤ P.m - 5 + 5; omega) (by show P.m - 5 + 5 ≤ 8; omega)
      rfl rfl (by show 3 * (P.m - 5 + 5) ≤ 3 * (P.m - 5 + 5); omega)
      hi8 hj8]
  show formTAmBig P.m P.t1 d ↔ formTAmBig (P.m - 5 + 5) P.t1 d
  rw [show P.m - 5 + 5 = P.m from by omega]

theorem sameKernel8_TAd (P : Shape) (hm5 : 5 ≤ P.m) (hm8 : P.m ≤ 8)
    (h11 : P.e11 = P.m) (h12 : P.e12 = P.e22 - P.m) (h22 : 8 < P.e22)
    (h12m : 2 * P.m ≤ P.e12) :
    sameKernel8 P (mkTAd (refIdx P hm5 hm8) (refT1 P hm5 hm8) (refT2 P hm5 hm8)) := by
  intro d hi8 hj8
  rw [memN_iff_formTAd P hm5 hm8 h11 h12 h22 h12m hi8 hj8,
    memN_iff_formTAd (mkTAd (refIdx P hm5 hm8) (refT1 P hm5 hm8) (refT2 P hm5 hm8))
      (by show 5 ≤ P.m - 5 + 5; omega) (by show P.m - 5 + 5 ≤ 8; omega)
      rfl (by show 2 * (P.m - 5 + 5) = 3 * (P.m - 5 + 5) - (P.m - 5 + 5); omega)
      (by show 8 < 3 * (P.m - 5 + 5); omega)
      (by show 2 * (P.m - 5 + 5) ≤ 2 * (P.m - 5 + 5); omega) hi8 hj8]
  show formTAd P.m P.t1 P.t2 d ↔ formTAd (P.m - 5 + 5) P.t1 P.t2 d
  rw [show P.m - 5 + 5 = P.m from by omega]

/-! ### ASSEMBLY: the complete m ≥ 5 red layer -/

/-- **P4b HEADLINE — red soundness for EVERY census shape with
`m ≥ 5`.**  The root distance-4 sink set is exactly the central pair.
This closes the campaign's red layer for T1a. -/
theorem qRootRedPred_iff_central5 (P : Shape) (hm : 5 ≤ P.m) (q : QC P) :
    qRootRedPred P q = true ↔ q = zC P ∨ q = invC (zC P) := by
  rcases Nat.lt_or_ge P.m 9 with hm9' | hm9
  case inr => exact qRootRedPred_iff_central9 P hm9 q
  have hm8 : P.m ≤ 8 := by omega
  rcases Nat.lt_or_ge 8 P.e11 with h11 | h11'
  · rcases Nat.lt_or_ge 8 P.e22 with h22 | h22'
    · exact qRootRedPred_iff_central_nonthin P hm h11 h22 q
    · -- thin-c
      have he22 : P.e22 = P.m :=
        mult_eq_m_of_le8 P P.dvd22 P.pos22 (by omega) hm
      have he12 : P.e12 = 0 :=
        mult_lt_m_eq_zero P P.dvd12 (by have := P.e12_lt; omega)
      exact qRootRedPred_iff_central_ofTransfer
        (sameKernel8_TC P hm hm8 h11 he12 he22)
        (sinkCheck_TC (refIdx P hm hm8) (refT2 P hm hm8)) q
  · have he11 : P.e11 = P.m :=
      mult_eq_m_of_le8 P P.dvd11 P.pos11 (by omega) hm
    rcases Nat.lt_or_ge 8 P.e22 with h22 | h22'
    · -- thin-a strict
      rcases Nat.eq_zero_or_pos P.e12 with h12z | h12p
      · exact qRootRedPred_iff_central_ofTransfer
          (sameKernel8_TA0 P hm hm8 he11 h12z h22)
          (sinkCheck_TA0 (refIdx P hm hm8) (refT1 P hm hm8)) q
      · rcases Nat.lt_trichotomy P.e12 P.m with hlt | heq | hgt
        · exfalso
          have := mult_lt_m_eq_zero P P.dvd12 hlt
          omega
        · -- e12 = m: e22 = 2m or ≥ 3m
          rcases mult_gt8_cases P P.dvd22 h22 hm hm8 with h2m | h3m
          · exact qRootRedPred_iff_central_ofTransfer
              (sameKernel8_TAm2m P hm hm8 he11 heq h2m)
              (sinkCheck_TAm2m (refIdx P hm hm8) (refT1 P hm hm8)
                (refT2 P hm hm8)) q
          · exact qRootRedPred_iff_central_ofTransfer
              (sameKernel8_TAmBig P hm hm8 he11 heq h3m)
              (sinkCheck_TAmBig (refIdx P hm hm8) (refT1 P hm hm8)) q
        · -- e12 > m
          rcases Nat.decEq P.e12 (P.e22 - P.m) with hd | hd
          · -- generic e12: kernel-trivial chain
            exact qRootRedPred_iff_central_ofKer P
              (kernelTrivial_TAgen P hm hm8 he11 h22
                (by omega) (by omega) hd) q
          · -- e12 = e22 − m
            exact qRootRedPred_iff_central_ofTransfer
              (sameKernel8_TAd P hm hm8 he11 hd h22
                (mult_gt_m_ge_2m P P.dvd12 hgt))
              (sinkCheck_TAd (refIdx P hm hm8) (refT1 P hm hm8)
                (refT2 P hm hm8)) q
    · -- double-thin
      have he22 : P.e22 = P.m :=
        mult_eq_m_of_le8 P P.dvd22 P.pos22 (by omega) hm
      have he12 : P.e12 = 0 :=
        mult_lt_m_eq_zero P P.dvd12 (by have := P.e12_lt; omega)
      exact qRootRedPred_iff_central_ofTransfer
        (sameKernel8_DT P hm hm8 he11 he12 he22)
        (sinkCheck_DT (refIdx P hm hm8) (refT1 P hm hm8)
          (refT2 P hm hm8)) q

/-- **Based corollary for every `m ≥ 5`** (via the P2 transport). -/
theorem qRedPredAt_iff_central5 (P : Shape) (hm : 5 ≤ P.m) (p q : QC P) :
    qRedPredAt P p q = true ↔ q = p * zC P ∨ q = p * invC (zC P) := by
  rw [qRedPredAt_transport, qRootRedPred_iff_central5 P hm]
  constructor
  · rintro (h | h)
    · exact Or.inl ((mul_eq_iff_eq_invC_mul p (zC P) q).mpr h.symm).symm
    · exact Or.inr
        ((mul_eq_iff_eq_invC_mul p (invC (zC P)) q).mpr h.symm).symm
  · rintro (rfl | rfl)
    · exact Or.inl ((mul_eq_iff_eq_invC_mul p (zC P) _).mp rfl).symm
    · exact Or.inr ((mul_eq_iff_eq_invC_mul p (invC (zC P)) _).mp rfl).symm

end QC

end Census
