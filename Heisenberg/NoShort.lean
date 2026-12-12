/-
# Heisenberg.NoShort — no short relation transfers from `H` to `Q n` (n ≥ 8)

Self-contained.  No Mathlib.  Core Lean 4 only.  The general-`n` theorems here
are proved structurally (no kernel-evaluation tactic).  The underlying finite
facts about short word endpoints in `H` already carry their finite certificates
in `Heisenberg.ShortWords`; this file does the *structural* transfer.

Two results:

  * `reduce_eq_one_coords` — pure arithmetic: if `reduce n x = one n` then the
    three Euclidean-residue facts `x.i % n = 0`, `x.j % n = 0`,
    `(x.k + x.i / n - x.j / n) % n = 0` hold.
  * `no_short_relation_nge8` — for `n ≥ 8`, any black word of length `≤ 8`
    that evaluates to the identity in `Q n` already evaluated to the identity
    in `H`.  Proof transfers the finite endpoint facts of `ShortWords` along
    `reduce`.
-/

import Heisenberg.Reduce
import Heisenberg.ShortWords

namespace Heisenberg

namespace Q

variable {n : Nat}

/-! ### Item (i) — coordinates of a kernel element -/

/-- If `reduce n x = one n`, the three defining Euclidean residues vanish. -/
theorem reduce_eq_one_coords (n : Nat) [NeZero n] (x : H)
    (h : reduce n x = one n) :
    x.i.emod n = 0 ∧ x.j.emod n = 0 ∧
      (x.k + x.i.ediv n - x.j.ediv n).emod n = 0 := by
  -- From `h`, each coordinate of `reduce n x` equals the corresponding
  -- coordinate of `one n = ⟨0,0,0⟩`.
  have hi : intToFin n x.i = (0 : Fin n) := by
    have := congrArg Q.i h
    rwa [reduce_i] at this
  have hj : intToFin n x.j = (0 : Fin n) := by
    have := congrArg Q.j h
    rwa [reduce_j] at this
  have hk : intToFin n (x.k + x.i.ediv n - x.j.ediv n) = (0 : Fin n) := by
    have := congrArg Q.k h
    rwa [reduce_k] at this
  -- Take `.val`, cast to `Int`, and use `intToFin_val_int`.
  refine ⟨?_, ?_, ?_⟩
  · have hval : (intToFin n x.i).val = (0 : Fin n).val := congrArg Fin.val hi
    have : ((intToFin n x.i).val : Int) = ((0 : Fin n).val : Int) := by
      exact_mod_cast hval
    rw [intToFin_val_int] at this
    simpa using this
  · have hval : (intToFin n x.j).val = (0 : Fin n).val := congrArg Fin.val hj
    have : ((intToFin n x.j).val : Int) = ((0 : Fin n).val : Int) := by
      exact_mod_cast hval
    rw [intToFin_val_int] at this
    simpa using this
  · have hval : (intToFin n (x.k + x.i.ediv n - x.j.ediv n)).val = (0 : Fin n).val :=
      congrArg Fin.val hk
    have : ((intToFin n (x.k + x.i.ediv n - x.j.ediv n)).val : Int)
        = ((0 : Fin n).val : Int) := by exact_mod_cast hval
    rw [intToFin_val_int] at this
    simpa using this

/-! ### Item (ii) — helper lemmas -/

/-- A multiple of `n` strictly between `-n` and `n` is zero. -/
theorem dvd_eq_zero_of_abs_lt {n : Nat} {m : Int} (hd : (n : Int) ∣ m)
    (hlo : -(n : Int) < m) (hhi : m < n) : m = 0 := by
  rcases (show m < 0 ∨ m = 0 ∨ 0 < m by omega) with hneg | hz | hpos
  · -- m < 0: n ∣ (-m), -m > 0 ⟹ n ≤ -m ⟹ m ≤ -n, contradicting -n < m.
    have hdneg : (n : Int) ∣ (-m) := (Int.dvd_neg).mpr hd
    have hpos' : (0 : Int) < -m := by omega
    have := Int.le_of_dvd hpos' hdneg
    omega
  · exact hz
  · -- m > 0: n ∣ m, m > 0 ⟹ n ≤ m, contradicting m < n.
    have := Int.le_of_dvd hpos hd
    omega

end Q

namespace H

/-- Every step symbol is in the alphabet list `allSteps`. -/
theorem mem_allSteps (s : Step) : s ∈ allSteps := by
  cases s <;> simp [allSteps]

/-- Every word is enumerated by `wordsOfLength` at its own length. -/
theorem wordsOfLength_complete (w : Word) : w ∈ wordsOfLength w.length := by
  induction w with
  | nil => simp [wordsOfLength]
  | cons s ss ih =>
    show (s :: ss) ∈ wordsOfLength (ss.length + 1)
    -- `wordsOfLength (ss.length + 1)
    --   = (wordsOfLength ss.length).flatMap (fun w => allSteps.map (s :: ·))`
    rw [wordsOfLength, List.mem_flatMap]
    refine ⟨ss, ih, ?_⟩
    rw [List.mem_map]
    exact ⟨s, mem_allSteps s, rfl⟩

/-- A word of length `≤ r` is in `wordsUpToLength r`. -/
theorem mem_wordsUpToLength {r : Nat} (w : Word) (hw : w.length ≤ r) :
    w ∈ Heisenberg.wordsUpToLength r := by
  rw [Heisenberg.wordsUpToLength, List.mem_flatMap]
  exact ⟨w.length, List.mem_range.mpr (by omega), wordsOfLength_complete w⟩

/-- The endpoint of a length-`≤8` word is in `shortEndpoints`. -/
theorem mem_shortEndpoints {w : Word} (hw : w.length ≤ 8) :
    evalWord w ∈ shortEndpoints := by
  rw [shortEndpoints, List.mem_map]
  exact ⟨w, mem_wordsUpToLength w hw, rfl⟩

/-! ### Item (ii) — per-endpoint facts extracted from the finite Bool checks -/

/-- Coordinate bounds for a length-`≤8` endpoint, from `checkCoordBoundsLe8`. -/
theorem coord_bounds_of_mem {x : H} (hx : x ∈ shortEndpoints) :
    -8 ≤ x.i ∧ x.i ≤ 8 ∧ -8 ≤ x.j ∧ x.j ≤ 8 := by
  have h := shortWords_le8_coord_bounds
  rw [checkCoordBoundsLe8, List.all_eq_true] at h
  exact of_decide_eq_true (h x hx)

/-- Central `k`-bound for a closed length-`≤8` endpoint, from
`checkCentralKBoundLe8`. -/
theorem central_k_bound_of_mem {x : H} (hx : x ∈ shortEndpoints)
    (hi : x.i = 0) (hj : x.j = 0) : -4 ≤ x.k ∧ x.k ≤ 4 := by
  have h := shortWords_le8_central_k_bound
  rw [checkCentralKBoundLe8, List.all_eq_true] at h
  have hx' := h x hx
  rw [if_pos ⟨hi, hj⟩] at hx'
  exact of_decide_eq_true hx'

/-- A length-`≤8` endpoint in the `n = 8` kernel lattice is the identity, from
`checkNoKernel8ExceptOne`. -/
theorem eq_one_of_inKernel8_of_mem {x : H} (hx : x ∈ shortEndpoints)
    (hk : inKernel8 x = true) : x = 1 := by
  have h := shortWords_le8_no_kernel8_except_one
  rw [checkNoKernel8ExceptOne, List.all_eq_true] at h
  have hx' := h x hx
  rw [hk] at hx'
  simp only [Bool.not_true, Bool.false_or] at hx'
  exact of_decide_eq_true hx'

end H

namespace Q

/-! ### Item (ii) — the structural transfer (general `n ≥ 8`) -/

/-- For `n ≥ 8`, any black word of length `≤ 8` that evaluates to the identity
in the finite quotient `Q n` already evaluated to the identity in the infinite
cover `H`.  Structural in `n` (no kernel-evaluation tactic). -/
theorem no_short_relation_nge8 (n : Nat) [NeZero n] (hn : 8 ≤ n)
    (w : H.Word) (hw : w.length ≤ 8) (hQ : Q.evalWord w = one n) :
    H.evalWord w = 1 := by
  -- Transfer the relation to `reduce`, and record membership, *before*
  -- abbreviating `x := H.evalWord w` (no Mathlib `set` available).
  have hred0 : reduce n (H.evalWord w) = one n :=
    (reduce_evalWord n w).symm.trans hQ
  have hmem0 : H.evalWord w ∈ Heisenberg.H.shortEndpoints :=
    Heisenberg.H.mem_shortEndpoints hw
  generalize hxg : H.evalWord w = x at hred0 hmem0 ⊢
  obtain ⟨h1, h2, h3⟩ := reduce_eq_one_coords n x hred0
  -- The three per-endpoint facts.
  obtain ⟨hi1, hi2, hj1, hj2⟩ := Heisenberg.H.coord_bounds_of_mem hmem0
  have hkb := fun (hi : x.i = 0) (hj : x.j = 0) =>
    Heisenberg.H.central_k_bound_of_mem hmem0 hi hj
  -- Split on `n = 8` vs `n ≥ 9`.
  rcases Nat.lt_or_ge n 9 with h8 | h9
  · -- n = 8: build `inKernel8 x` directly from the three residue facts.
    have hn8 : n = 8 := by omega
    subst hn8
    have c8 : (((8 : Nat)) : Int) = (8 : Int) := by norm_cast
    rw [c8] at h1 h2 h3
    have hker : Heisenberg.H.inKernel8 x = true := by
      unfold Heisenberg.H.inKernel8
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨h1, h2⟩, h3⟩
    exact Heisenberg.H.eq_one_of_inKernel8_of_mem hmem0 hker
  · -- n ≥ 9: each coordinate is a multiple of `n` with `|·| < n`, hence 0.
    have hnI : (9 : Int) ≤ (n : Int) := by exact_mod_cast h9
    have hdi : (n : Int) ∣ x.i := Int.dvd_of_emod_eq_zero h1
    have hxi : x.i = 0 := dvd_eq_zero_of_abs_lt hdi (by omega) (by omega)
    have hdj : (n : Int) ∣ x.j := Int.dvd_of_emod_eq_zero h2
    have hxj : x.j = 0 := dvd_eq_zero_of_abs_lt hdj (by omega) (by omega)
    rw [hxi, hxj] at h3
    have hz : Int.ediv (0 : Int) (n : Int) = 0 := Int.zero_ediv _
    rw [hz, Int.sub_zero, Int.add_zero] at h3
    have hdk : (n : Int) ∣ x.k := Int.dvd_of_emod_eq_zero h3
    have hkbound := hkb hxi hxj
    have hxk : x.k = 0 := dvd_eq_zero_of_abs_lt hdk (by omega) (by omega)
    -- x = ⟨0,0,0⟩ = 1
    apply H.ext <;> simp [hxi, hxj, hxk]

end Q

end Heisenberg
