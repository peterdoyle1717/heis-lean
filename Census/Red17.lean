/-
# Census.Red17 — red soundness for non-thin shapes, m ≥ 5 (packets P3+P4a)

Implements the G1-APPROVED P3 design (consult `20260611-p3-red17-g1-*`)
upgraded in place by the G1-APPROVED P4a design (consult
`20260611-p4a-nonthin-g1-*`; the filename "Red17" is historical — the
P3 boundary was m ≥ 17, weakened here to non-thin m ≥ 5): structural
transfer of the distance-4-sink characterisation from the infinite
cover to EVERY census quotient with `5 ≤ m`, `8 < e11`, `8 < e22`
("non-thin"; automatic for m ≥ 9), over the TWO `m`-independent cover
certificates of Census/RedInfCert.lean.

Route: coordinate potential bounds on cover word evaluation (|i| ≤
aCount ≤ len, |j| ≤ cCount ≤ len; for plane-closed short words
|k| ≤ 4 by the closedKBound certificate) ⟹ kernel triviality on
non-thin shapes (a length-≤8 word evaluating into the lattice is
trivial: plane parts are e11/e22-divisible and ≤ 8 < e11, e22; the
central part is m-divisible and ≤ 4 < 5 ≤ m) ⟹ `evalWordC`-injectivity
on length-sum ≤ 8 ⟹ the `Bool` distance and sink predicates transfer
verbatim between `QC P` and `H` on the 4-ball ⟹ the HEADLINE

    qRootRedPred P q = true  ↔  q = zC P ∨ q = invC (zC P)
    (5 ≤ m, 8 < e11, 8 < e22; unconditionally for m ≥ 9)

and its based corollary via the P2 transport.  The rank-1 bounds are
ports of Extraspecial/RedLargeTransfer.lean Steps 1/3′; the transfer
chain ports Heisenberg/Transfer.lean; the word-inverse layer ports
Heisenberg/Words.lean — all re-proved here over the Census alphabet
(frozen files untouched).
-/

import Census.RedInfCert

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### Word-letter counts and the cover potential bounds -/

/-- Number of `a`-letters (either sign). -/
def aCount : Word → Nat
  | [] => 0
  | .Ap :: w => aCount w + 1
  | .Am :: w => aCount w + 1
  | .Cp :: w => aCount w
  | .Cm :: w => aCount w

/-- Number of `c`-letters (either sign). -/
def cCount : Word → Nat
  | [] => 0
  | .Ap :: w => cCount w
  | .Am :: w => cCount w
  | .Cp :: w => cCount w + 1
  | .Cm :: w => cCount w + 1

theorem aCount_add_cCount (w : Word) : aCount w + cCount w = w.length := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | Ap => show (aCount w + 1) + cCount w = w.length + 1; omega
    | Am => show (aCount w + 1) + cCount w = w.length + 1; omega
    | Cp => show aCount w + (cCount w + 1) = w.length + 1; omega
    | Cm => show aCount w + (cCount w + 1) = w.length + 1; omega

theorem aCount_le_length (w : Word) : aCount w ≤ w.length := by
  have := aCount_add_cCount w; omega

theorem cCount_le_length (w : Word) : cCount w ≤ w.length := by
  have := aCount_add_cCount w; omega

/-- `|i| ≤ aCount` along cover evaluation. -/
theorem evalWordH_i_natAbs_le (w : Word) :
    (evalWordH w).i.natAbs ≤ aCount w := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons s w ih =>
    cases s with
    | Ap =>
      show ((1 : Int) + (evalWordH w).i).natAbs ≤ aCount w + 1
      have h := Int.natAbs_add_le (1 : Int) (evalWordH w).i
      have h1 : (1 : Int).natAbs = 1 := rfl
      omega
    | Am =>
      show ((-1 : Int) + (evalWordH w).i).natAbs ≤ aCount w + 1
      have h := Int.natAbs_add_le (-1 : Int) (evalWordH w).i
      have h1 : (-1 : Int).natAbs = 1 := rfl
      omega
    | Cp =>
      show ((0 : Int) + (evalWordH w).i).natAbs ≤ aCount w
      rw [Int.zero_add]
      exact ih
    | Cm =>
      show ((0 : Int) + (evalWordH w).i).natAbs ≤ aCount w
      rw [Int.zero_add]
      exact ih

/-- `|j| ≤ cCount` along cover evaluation. -/
theorem evalWordH_j_natAbs_le (w : Word) :
    (evalWordH w).j.natAbs ≤ cCount w := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons s w ih =>
    cases s with
    | Ap =>
      show ((0 : Int) + (evalWordH w).j).natAbs ≤ cCount w
      rw [Int.zero_add]; exact ih
    | Am =>
      show ((0 : Int) + (evalWordH w).j).natAbs ≤ cCount w
      rw [Int.zero_add]; exact ih
    | Cp =>
      show ((1 : Int) + (evalWordH w).j).natAbs ≤ cCount w + 1
      have h := Int.natAbs_add_le (1 : Int) (evalWordH w).j
      have h1 : (1 : Int).natAbs = 1 := rfl
      omega
    | Cm =>
      show ((-1 : Int) + (evalWordH w).j).natAbs ≤ cCount w + 1
      have h := Int.natAbs_add_le (-1 : Int) (evalWordH w).j
      have h1 : (-1 : Int).natAbs = 1 := rfl
      omega

/-- The area bound: `|k| ≤ aCount · cCount` along cover evaluation. -/
theorem evalWordH_k_natAbs_le (w : Word) :
    (evalWordH w).k.natAbs ≤ aCount w * cCount w := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons s w ih =>
    have hj := evalWordH_j_natAbs_le w
    cases s with
    | Ap =>
      show ((0 : Int) + (evalWordH w).k + 1 * (evalWordH w).j).natAbs
          ≤ (aCount w + 1) * cCount w
      rw [Int.zero_add, Int.one_mul, Nat.succ_mul]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih hj)
    | Am =>
      show ((0 : Int) + (evalWordH w).k + -1 * (evalWordH w).j).natAbs
          ≤ (aCount w + 1) * cCount w
      rw [Int.zero_add, Int.neg_one_mul, Nat.succ_mul]
      have h := Int.natAbs_add_le (evalWordH w).k (-(evalWordH w).j)
      rw [Int.natAbs_neg] at h
      exact Nat.le_trans h (Nat.add_le_add ih hj)
    | Cp =>
      show ((0 : Int) + (evalWordH w).k + 0 * (evalWordH w).j).natAbs
          ≤ aCount w * (cCount w + 1)
      rw [Int.zero_add, Int.zero_mul, Int.add_zero, Nat.mul_succ]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
    | Cm =>
      show ((0 : Int) + (evalWordH w).k + 0 * (evalWordH w).j).natAbs
          ≤ aCount w * (cCount w + 1)
      rw [Int.zero_add, Int.zero_mul, Int.add_zero, Nat.mul_succ]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- `a·c ≤ 16` when `a + c ≤ 8` (finite case split keeps `omega`
linear: each branch has a literal coefficient). -/
theorem mul_le_sixteen : ∀ (a c : Nat), a + c ≤ 8 → a * c ≤ 16
  | 0, c, h => by omega
  | 1, c, h => by omega
  | 2, c, h => by omega
  | 3, c, h => by omega
  | 4, c, h => by omega
  | 5, c, h => by omega
  | 6, c, h => by omega
  | 7, c, h => by omega
  | 8, c, h => by omega
  | (n + 9), c, h => by omega

/-- Central potential bound for short words: `|k| ≤ 16`. -/
theorem evalWordH_k_natAbs_le_16 {w : Word} (hw : w.length ≤ 8) :
    (evalWordH w).k.natAbs ≤ 16 := by
  have h1 := evalWordH_k_natAbs_le w
  have h2 := aCount_add_cCount w
  exact Nat.le_trans h1 (mul_le_sixteen _ _ (by omega))

/-! ### Word-list length facts (NoShort/Transfer ports) -/

theorem mem_allSteps (s : Step) : s ∈ allSteps := by
  cases s <;> simp [allSteps]

theorem wordsOfLength_complete (w : Word) : w ∈ wordsOfLength w.length := by
  induction w with
  | nil => simp [wordsOfLength]
  | cons s ss ih =>
    show (s :: ss) ∈ wordsOfLength (ss.length + 1)
    rw [wordsOfLength, List.mem_flatMap]
    refine ⟨ss, ih, ?_⟩
    rw [List.mem_map]
    exact ⟨s, mem_allSteps s, rfl⟩

theorem mem_wordsUpToLength {r : Nat} (w : Word) (hw : w.length ≤ r) :
    w ∈ wordsUpToLength r := by
  rw [wordsUpToLength, List.mem_flatMap]
  exact ⟨w.length, List.mem_range.mpr (by omega), wordsOfLength_complete w⟩

theorem wordsOfLength_length_eq {k : Nat} {v : Word}
    (h : v ∈ wordsOfLength k) : v.length = k := by
  induction k generalizing v with
  | zero =>
    rw [show wordsOfLength 0 = [[]] from rfl, List.mem_singleton] at h
    rw [h]; rfl
  | succ m ih =>
    rw [show wordsOfLength (m + 1)
          = (wordsOfLength m).flatMap (fun w => allSteps.map (fun s => s :: w))
        from rfl, List.mem_flatMap] at h
    obtain ⟨w, hw, hv⟩ := h
    rw [List.mem_map] at hv
    obtain ⟨s, _, rfl⟩ := hv
    rw [List.length_cons, ih hw]

theorem length_le_of_mem_wordsUpToLength {r : Nat} {w : Word}
    (h : w ∈ wordsUpToLength r) : w.length ≤ r := by
  rw [wordsUpToLength, List.mem_flatMap] at h
  obtain ⟨k, hk, hw⟩ := h
  rw [List.mem_range] at hk
  rw [wordsOfLength_length_eq hw]
  omega

/-- Closed-loop central bound, consumed from the second cover
certificate: a plane-closed short word has `|k| ≤ 4`. -/
theorem evalWordH_k_natAbs_le_four {w : Word} (hw : w.length ≤ 8)
    (hi : (evalWordH w).i = 0) (hj : (evalWordH w).j = 0) :
    (evalWordH w).k.natAbs ≤ 4 := by
  have hmem : evalWordH w ∈ (wordsUpToLength 8).map evalWordH :=
    List.mem_map.mpr ⟨w, mem_wordsUpToLength w hw, rfl⟩
  have hall := closedKBound
  rw [List.all_eq_true] at hall
  have h := hall (evalWordH w) hmem
  simp only [hi, hj] at h
  simp at h
  omega

/-! ### Kernel triviality on non-thin shapes -/

/-- An `m`-divisible integer of absolute value `< m` is zero. -/
theorem int_eq_zero_of_dvd_of_natAbs_lt {m : Nat} {x : Int}
    (hd : (m : Int) ∣ x) (hb : x.natAbs < m) : x = 0 := by
  have hnat : m ∣ x.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hd
    rwa [Int.natAbs_natCast] at h
  rcases Nat.eq_zero_or_pos x.natAbs with hz | hp
  · exact Int.natAbs_eq_zero.mp hz
  · have := Nat.le_of_dvd hp hnat
    omega

/-- The kernel-triviality interface for the transfer chain
(P4b refactor, consult `20260611-p4b-thin-g1-*`): no nontrivial
length-≤8 word evaluates into the lattice. -/
def kernelTrivial (P : Shape) : Prop :=
  ∀ w : Word, w.length ≤ 8 → memN P (evalWordH w) → evalWordH w = 1

/-- **Kernel triviality on non-thin shapes.**  At `m ≥ 5` with
`e11, e22 > 8`, a black word of length ≤ 8 whose cover evaluation
lies in the census lattice evaluates to `1`. -/
theorem kernelTrivial_nonthin (P : Shape) (hm5 : 5 ≤ P.m)
    (h11 : 8 < P.e11) (h22 : 8 < P.e22) : kernelTrivial P := by
  intro w hw h
  obtain ⟨a, b, hi, hj, hk⟩ := h
  -- i = 0 (e11 ∣ i, |i| ≤ 8 < e11)
  have hi0 : (evalWordH w).i = 0 := by
    refine int_eq_zero_of_dvd_of_natAbs_lt (m := P.e11) ?_ ?_
    · rw [hi]; exact Int.dvd_mul_left _ _
    · have := Nat.le_trans (evalWordH_i_natAbs_le w)
        (Nat.le_trans (aCount_le_length w) hw)
      omega
  have ha0 : a = 0 := by
    rw [hi0] at hi
    rcases Int.mul_eq_zero.mp hi.symm with h0 | h0
    · exact h0
    · exact absurd h0 (ne11I P)
  -- j = 0 (e22 ∣ j after a = 0, |j| ≤ 8 < e22)
  have hj0 : (evalWordH w).j = 0 := by
    refine int_eq_zero_of_dvd_of_natAbs_lt (m := P.e22) ?_ ?_
    · rw [hj, ha0, Int.zero_mul, Int.zero_add]
      exact Int.dvd_mul_left _ _
    · have := Nat.le_trans (evalWordH_j_natAbs_le w)
        (Nat.le_trans (cCount_le_length w) hw)
      omega
  -- b = 0
  have hb0 : b = 0 := by
    have hjj := hj
    rw [hj0, ha0, Int.zero_mul, Int.zero_add] at hjj
    rcases Int.mul_eq_zero.mp hjj.symm with h0 | h0
    · exact h0
    · exact absurd h0 (ne22I P)
  -- k = 0 (m ∣ k, |k| ≤ 4 < 5 ≤ m by the closed-loop certificate)
  have hk0 : (evalWordH w).k = 0 := by
    refine int_eq_zero_of_dvd_of_natAbs_lt (m := P.m) ?_ ?_
    · have hkk := hk
      rw [ha0, hb0, Int.zero_mul, Int.zero_mul, Int.add_zero,
        Int.sub_zero] at hkk
      exact hkk
    · have := evalWordH_k_natAbs_le_four hw hi0 hj0
      omega
  ext
  · rw [hi0]; rfl
  · rw [hj0]; rfl
  · rw [hk0]; rfl

/-! ### Word inverses (Words.lean ports over the Census alphabet) -/

/-- Formal step inverse. -/
def Step.inv : Step → Step
  | .Ap => .Am
  | .Am => .Ap
  | .Cp => .Cm
  | .Cm => .Cp

/-- Formal word inverse: reverse, inverting each letter. -/
def reverseInvWord (w : Word) : Word := (w.map Step.inv).reverse

theorem reverseInvWord_length (w : Word) :
    (reverseInvWord w).length = w.length := by
  unfold reverseInvWord
  rw [List.length_reverse, List.length_map]

theorem evalStepH_inv (s : Step) : evalStepH s.inv = (evalStepH s)⁻¹ := by
  cases s with
  | Ap => rfl
  | Am => show H.A = H.A⁻¹⁻¹; rw [H_inv_inv]
  | Cp => rfl
  | Cm => show H.C = H.C⁻¹⁻¹; rw [H_inv_inv]

theorem evalWordH_append (u v : Word) :
    evalWordH (u ++ v) = evalWordH u * evalWordH v := by
  induction u with
  | nil =>
    show evalWordH v = (1 : H) * evalWordH v
    rw [H.one_mul']
  | cons s ss ih =>
    show evalStepH s * evalWordH (ss ++ v)
        = evalStepH s * evalWordH ss * evalWordH v
    rw [ih, H.mul_assoc']

theorem evalWordH_reverseInv (w : Word) :
    evalWordH (reverseInvWord w) = (evalWordH w)⁻¹ := by
  induction w with
  | nil =>
    show (1 : H) = (1 : H)⁻¹
    ext <;> simp
  | cons s ss ih =>
    have hrev : reverseInvWord (s :: ss) = reverseInvWord ss ++ [s.inv] := by
      unfold reverseInvWord
      rw [List.map_cons, List.reverse_cons]
    rw [hrev, evalWordH_append, ih]
    show (evalWordH ss)⁻¹ * (evalStepH s.inv * 1)
        = (evalStepH s * evalWordH ss)⁻¹
    rw [H.mul_one', evalStepH_inv, H_inv_mul_rev]

/-! ### The quotient-equality bridge and injectivity transfer -/

/-- **Quotient equality ⟺ lattice membership of the difference**
(P4b finding 1): two word evaluations agree in `QC P` exactly when
the cover difference lies in the census lattice. -/
theorem evalWordC_eq_iff_memN (P : Shape) (u v : Word) :
    evalWordC P u = evalWordC P v
      ↔ memN P (evalWordH u * (evalWordH v)⁻¹) := by
  constructor
  · intro h
    have hred : reduceC P (evalWordH u) = reduceC P (evalWordH v) := by
      rw [← evalWordC_eq, ← evalWordC_eq]; exact h
    have heq : evalWordH u * (evalWordH v)⁻¹
        = cosetWitness P (evalWordH u) * (cosetWitness P (evalWordH v))⁻¹ := by
      calc evalWordH u * (evalWordH v)⁻¹
          = (cosetWitness P (evalWordH u) * liftC (reduceC P (evalWordH u)))
            * (cosetWitness P (evalWordH v) * liftC (reduceC P (evalWordH v)))⁻¹ := by
            rw [cosetWitness_mul, cosetWitness_mul]
        _ = (cosetWitness P (evalWordH u) * liftC (reduceC P (evalWordH v)))
            * (cosetWitness P (evalWordH v) * liftC (reduceC P (evalWordH v)))⁻¹ := by
            rw [hred]
        _ = (cosetWitness P (evalWordH u) * liftC (reduceC P (evalWordH v)))
            * ((liftC (reduceC P (evalWordH v)))⁻¹ * (cosetWitness P (evalWordH v))⁻¹) := by
            rw [H_inv_mul_rev]
        _ = cosetWitness P (evalWordH u)
            * (liftC (reduceC P (evalWordH v))
              * ((liftC (reduceC P (evalWordH v)))⁻¹ * (cosetWitness P (evalWordH v))⁻¹)) :=
            H.mul_assoc' _ _ _
        _ = cosetWitness P (evalWordH u)
            * ((liftC (reduceC P (evalWordH v)) * (liftC (reduceC P (evalWordH v)))⁻¹)
              * (cosetWitness P (evalWordH v))⁻¹) := by
            rw [H.mul_assoc' (liftC (reduceC P (evalWordH v)))]
        _ = cosetWitness P (evalWordH u)
            * (1 * (cosetWitness P (evalWordH v))⁻¹) := by
            rw [H.mul_inv_self']
        _ = cosetWitness P (evalWordH u) * (cosetWitness P (evalWordH v))⁻¹ := by
            rw [H.one_mul']
    rw [heq]
    exact memN_mul (memN_cosetWitness P _) (memN_inv (memN_cosetWitness P _))
  · intro h
    have hback : evalWordH u
        = (evalWordH u * (evalWordH v)⁻¹) * evalWordH v := by
      calc evalWordH u
          = evalWordH u * 1 := (H.mul_one' _).symm
        _ = evalWordH u * ((evalWordH v)⁻¹ * evalWordH v) := by
            rw [H.inv_mul_self']
        _ = (evalWordH u * (evalWordH v)⁻¹) * evalWordH v :=
            (H.mul_assoc' _ _ _).symm
    rw [evalWordC_eq, evalWordC_eq, hback,
      reduceC_left_coset P h (evalWordH v)]

/-- **`evalWordC`-injectivity** over a kernel-trivial shape, on
combined length ≤ 8: quotient-equal short evaluations are
cover-equal. -/
theorem evalWordC_injective (P : Shape) (hker : kernelTrivial P) {u v : Word}
    (hlen : u.length + v.length ≤ 8)
    (h : evalWordC P u = evalWordC P v) : evalWordH u = evalWordH v := by
  have hmem : memN P (evalWordH u * (evalWordH v)⁻¹) :=
    (evalWordC_eq_iff_memN P u v).mp h
  -- realize the difference as a short word and kill it
  have hword : evalWordH (u ++ reverseInvWord v)
      = evalWordH u * (evalWordH v)⁻¹ := by
    rw [evalWordH_append, evalWordH_reverseInv]
  have hlen8 : (u ++ reverseInvWord v).length ≤ 8 := by
    rw [List.length_append, reverseInvWord_length]; omega
  have htriv : evalWordH u * (evalWordH v)⁻¹ = 1 := by
    rw [← hword]
    refine hker _ hlen8 ?_
    rw [hword]; exact hmem
  calc evalWordH u
      = evalWordH u * 1 := (H.mul_one' _).symm
    _ = evalWordH u * ((evalWordH v)⁻¹ * evalWordH v) := by rw [H.inv_mul_self']
    _ = (evalWordH u * (evalWordH v)⁻¹) * evalWordH v := (H.mul_assoc' _ _ _).symm
    _ = 1 * evalWordH v := by rw [htriv]
    _ = evalWordH v := H.one_mul' _

/-! ### The distance transfer chain -/

theorem qDistLe_iff (P : Shape) (r : Nat) (x : QC P) :
    qDistLe P r x = true ↔
      ∃ w, w ∈ wordsUpToLength r ∧ evalWordC P w = x := by
  unfold qDistLe qEndpointsUpTo
  rw [List.contains_eq_mem, decide_eq_true_iff, List.mem_map]

theorem hDistLe_iff (r : Nat) (x : H) :
    hDistLe r x = true ↔
      ∃ w, w ∈ wordsUpToLength r ∧ evalWordH w = x := by
  unfold hDistLe hEndpointsUpTo
  rw [List.contains_eq_mem, decide_eq_true_iff, List.mem_map]

/-- **Distance transfer (≤ r)** at `m ≥ 17`, on the short range. -/
theorem qDistLe_transfer (P : Shape) (hker : kernelTrivial P) (u : Word) (r : Nat)
    (hlen : u.length + r ≤ 8) :
    qDistLe P r (evalWordC P u) = hDistLe r (evalWordH u) := by
  rw [Bool.eq_iff_iff, qDistLe_iff, hDistLe_iff]
  constructor
  · rintro ⟨w, hw, hwq⟩
    refine ⟨w, hw, ?_⟩
    have hwlen : w.length ≤ r := length_le_of_mem_wordsUpToLength hw
    exact evalWordC_injective P hker (by omega) hwq
  · rintro ⟨w, hw, hwh⟩
    refine ⟨w, hw, ?_⟩
    rw [evalWordC_eq, hwh, ← evalWordC_eq]

/-- **Distance transfer (= r)**. -/
theorem qDistEq_transfer (P : Shape) (hker : kernelTrivial P) (u : Word) (r : Nat)
    (hlen : u.length + r ≤ 8) :
    qDistEq P r (evalWordC P u) = hDistEq r (evalWordH u) := by
  unfold qDistEq hDistEq
  rw [qDistLe_transfer P hker u r hlen, qDistLe_transfer P hker u (r - 1) (by omega)]

/-! ### Neighbour and root transfer -/

theorem evalStepC_Ap (P : Shape) : evalStepC P .Ap = aC P := rfl
theorem evalStepC_Cp (P : Shape) : evalStepC P .Cp = cC P := rfl

theorem evalStepC_Am (P : Shape) : evalStepC P .Am = invC (aC P) := by
  show reduceC P H.A⁻¹ = invC (aC P)
  rw [reduceC_inv]
  rfl

theorem evalStepC_Cm (P : Shape) : evalStepC P .Cm = invC (cC P) := by
  show reduceC P H.C⁻¹ = invC (cC P)
  rw [reduceC_inv]
  rfl

theorem evalWordC_append_step (P : Shape) (u : Word) (s : Step) :
    evalWordC P (u ++ [s]) = evalWordC P u * evalStepC P s := by
  have h1 : evalWordH [s] = evalStepH s := by
    show evalStepH s * 1 = evalStepH s
    exact H.mul_one' _
  rw [evalWordC_eq P (u ++ [s]), evalWordH_append, h1, reduceC_mul,
    ← evalWordC_eq]
  rfl

theorem evalWordH_append_step (u : Word) (s : Step) :
    evalWordH (u ++ [s]) = evalWordH u * evalStepH s := by
  have h1 : evalWordH [s] = evalStepH s := by
    show evalStepH s * 1 = evalStepH s
    exact H.mul_one' _
  rw [evalWordH_append, h1]

/-- Per-neighbour transfer at a distance-4 basepoint word. -/
theorem neighbor_dist (P : Shape) (hker : kernelTrivial P) (u : Word)
    (hu : u.length = 4) (s : Step) :
    qDistEq P 3 (evalWordC P u * evalStepC P s)
      = hDistEq 3 (evalWordH u * evalStepH s) := by
  rw [← evalWordC_append_step, ← evalWordH_append_step]
  exact qDistEq_transfer P hker (u ++ [s]) 3
    (by rw [List.length_append]; simp; omega)

/-- **Root red transfer** at length-4 words, `m ≥ 17`. -/
theorem qRootRedPred_transfer (P : Shape) (hker : kernelTrivial P) (u : Word)
    (hu : u.length = 4) :
    qRootRedPred P (evalWordC P u) = hRootRedPred (evalWordH u) := by
  unfold qRootRedPred hRootRedPred
  rw [qDistEq_transfer P hker u 4 (by omega)]
  congr 1
  unfold qBlackNeighbors hBlackNeighbors
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [← evalStepC_Am P, ← evalStepC_Cm P, ← evalStepC_Ap P, ← evalStepC_Cp P,
    show (H.A⁻¹ : H) = evalStepH .Am from rfl,
    show (H.C⁻¹ : H) = evalStepH .Cm from rfl,
    show (H.A : H) = evalStepH .Ap from rfl,
    show (H.C : H) = evalStepH .Cp from rfl,
    neighbor_dist P hker u hu .Ap, neighbor_dist P hker u hu .Am,
    neighbor_dist P hker u hu .Cp, neighbor_dist P hker u hu .Cm]

/-- A word realizing quotient distance exactly 4 has length exactly 4. -/
theorem length_eq_four_of_qDistEq4 (P : Shape) {w : Word}
    (hw : w ∈ wordsUpToLength 4)
    (hd : qDistEq P 4 (evalWordC P w) = true) : w.length = 4 := by
  have hle4 : w.length ≤ 4 := length_le_of_mem_wordsUpToLength hw
  rcases Nat.lt_or_ge w.length 4 with hlt | hge
  · have h3 : w.length ≤ 3 := by omega
    have hle3 : qDistLe P 3 (evalWordC P w) = true :=
      (qDistLe_iff P 3 (evalWordC P w)).mpr
        ⟨w, mem_wordsUpToLength w h3, rfl⟩
    have hsplit : (qDistLe P 4 (evalWordC P w)
        && ! qDistLe P 3 (evalWordC P w)) = true := hd
    rw [Bool.and_eq_true, hle3] at hsplit
    simp at hsplit
  · omega

/-! ### The headline -/

/-- The canonical word for `Z` and its evaluation. -/
theorem evalWordH_wordZ : evalWordH [.Ap, .Cp, .Am, .Cm] = H.Z := by decide

/-- The canonical word for `Z⁻¹` and its evaluation. -/
theorem evalWordH_wordZinv : evalWordH [.Cp, .Ap, .Cm, .Am] = H.Z⁻¹ := by
  decide

theorem invC_zC_eq (P : Shape) : invC (zC P) = reduceC P H.Z⁻¹ :=
  (reduceC_inv P H.Z).symm

/-- **The transfer-chain headline over a kernel-trivial shape.**  The
distance-4 sink predicate at the root identifies exactly the central
pair, by structural transfer over the two `m`-independent cover
certificates `redCandidatesInf_eq` and `closedKBound`. -/
theorem qRootRedPred_iff_central_ofKer (P : Shape) (hker : kernelTrivial P) (q : QC P) :
    qRootRedPred P q = true ↔ q = zC P ∨ q = invC (zC P) := by
  constructor
  · intro h
    have hd4 : qDistEq P 4 q = true := by
      have hsplit : (qDistEq P 4 q
          && (qBlackNeighbors P q).all fun r => qDistEq P 3 r) = true := h
      rw [Bool.and_eq_true] at hsplit
      exact hsplit.1
    have hle4 : qDistLe P 4 q = true := by
      have hsplit : (qDistLe P 4 q && ! qDistLe P 3 q) = true := hd4
      rw [Bool.and_eq_true] at hsplit
      exact hsplit.1
    obtain ⟨u, hu_mem, hu_eval⟩ := (qDistLe_iff P 4 q).mp hle4
    have hu4 : u.length = 4 :=
      length_eq_four_of_qDistEq4 P hu_mem (by rw [hu_eval]; exact hd4)
    have hH : hRootRedPred (evalWordH u) = true := by
      rw [← qRootRedPred_transfer P hker u hu4, hu_eval]
      exact h
    have hmem_cand : evalWordH u ∈ redCandidatesInf := by
      have hmem_e : evalWordH u ∈ hEndpointsUpTo 4 :=
        List.mem_map.mpr ⟨u, hu_mem, rfl⟩
      have hmem_d : evalWordH u ∈ (hEndpointsUpTo 4).eraseDups :=
        List.mem_eraseDups.mpr hmem_e
      have hsplit : (hDistEq 4 (evalWordH u)
          && (hBlackNeighbors (evalWordH u)).all fun r => hDistEq 3 r)
          = true := hH
      rw [Bool.and_eq_true] at hsplit
      unfold redCandidatesInf
      rw [List.mem_filter, List.mem_filter]
      exact ⟨⟨hmem_d, hsplit.1⟩, hsplit.2⟩
    rcases (mem_of_sameSet_pair redCandidatesInf H.Z H.Z⁻¹ (evalWordH u)
        redCandidatesInf_eq).mp hmem_cand with hZ | hZi
    · left
      rw [← hu_eval, evalWordC_eq, hZ]
      rfl
    · right
      rw [← hu_eval, evalWordC_eq, hZi, ← invC_zC_eq]
  · intro h
    have hback : ∀ (wz : Word), wz.length = 4 → evalWordC P wz = q →
        hRootRedPred (evalWordH wz) = true → qRootRedPred P q = true := by
      intro wz hlen heval hpred
      rw [← heval, qRootRedPred_transfer P hker wz hlen]
      exact hpred
    have hpred_of_mem : ∀ x : H, x ∈ redCandidatesInf →
        hRootRedPred x = true := by
      intro x hx
      unfold redCandidatesInf at hx
      rw [List.mem_filter, List.mem_filter] at hx
      have : (hDistEq 4 x && (hBlackNeighbors x).all fun r => hDistEq 3 r)
          = true := by
        rw [Bool.and_eq_true]
        exact ⟨hx.1.2, hx.2⟩
      exact this
    rcases h with rfl | rfl
    · refine hback [.Ap, .Cp, .Am, .Cm] rfl ?_ ?_
      · rw [evalWordC_eq, evalWordH_wordZ]; rfl
      · rw [evalWordH_wordZ]
        exact hpred_of_mem H.Z
          ((mem_of_sameSet_pair _ H.Z H.Z⁻¹ H.Z redCandidatesInf_eq).mpr
            (Or.inl rfl))
    · refine hback [.Cp, .Ap, .Cm, .Am] rfl ?_ ?_
      · rw [evalWordC_eq, evalWordH_wordZinv, ← invC_zC_eq]
      · rw [evalWordH_wordZinv]
        exact hpred_of_mem H.Z⁻¹
          ((mem_of_sameSet_pair _ H.Z H.Z⁻¹ H.Z⁻¹ redCandidatesInf_eq).mpr
            (Or.inr rfl))

/-- **Based corollary** over a kernel-trivial shape (P2 transport). -/
theorem qRedPredAt_iff_central_ofKer (P : Shape) (hker : kernelTrivial P) (p q : QC P) :
    qRedPredAt P p q = true ↔ q = p * zC P ∨ q = p * invC (zC P) := by
  rw [qRedPredAt_transport, qRootRedPred_iff_central_ofKer P hker]
  constructor
  · rintro (h | h)
    · exact Or.inl ((mul_eq_iff_eq_invC_mul p (zC P) q).mpr h.symm).symm
    · exact Or.inr
        ((mul_eq_iff_eq_invC_mul p (invC (zC P)) q).mpr h.symm).symm
  · rintro (rfl | rfl)
    · exact Or.inl ((mul_eq_iff_eq_invC_mul p (zC P) _).mp rfl).symm
    · exact Or.inr ((mul_eq_iff_eq_invC_mul p (invC (zC P)) _).mp rfl).symm

/-- **Red soundness on non-thin shapes** (`5 ≤ m`, `8 < e11`,
`8 < e22`). -/
theorem qRootRedPred_iff_central_nonthin (P : Shape) (hm5 : 5 ≤ P.m)
    (h11 : 8 < P.e11) (h22 : 8 < P.e22) (q : QC P) :
    qRootRedPred P q = true ↔ q = zC P ∨ q = invC (zC P) :=
  qRootRedPred_iff_central_ofKer P (kernelTrivial_nonthin P hm5 h11 h22) q

/-- **Based red soundness on non-thin shapes**. -/
theorem qRedPredAt_iff_central_nonthin (P : Shape) (hm5 : 5 ≤ P.m)
    (h11 : 8 < P.e11) (h22 : 8 < P.e22) (p q : QC P) :
    qRedPredAt P p q = true ↔ q = p * zC P ∨ q = p * invC (zC P) :=
  qRedPredAt_iff_central_ofKer P (kernelTrivial_nonthin P hm5 h11 h22) p q

/-- A positive multiple of `m ≥ 9` exceeds 8: `m ≥ 9` shapes are
automatically non-thin. -/
theorem nonthin_of_m9 (P : Shape) (hm : 9 ≤ P.m) :
    8 < P.e11 ∧ 8 < P.e22 := by
  obtain ⟨c1, hc1⟩ := P.dvd11
  obtain ⟨c2, hc2⟩ := P.dvd22
  have h1 := P.pos11
  have h2 := P.pos22
  constructor
  · rcases Nat.eq_zero_or_pos c1 with rfl | hc
    · omega
    · have := Nat.le_mul_of_pos_right P.m hc
      omega
  · rcases Nat.eq_zero_or_pos c2 with rfl | hc
    · omega
    · have := Nat.le_mul_of_pos_right P.m hc
      omega

/-- **Red soundness for all `m ≥ 9`** (no side conditions). -/
theorem qRootRedPred_iff_central9 (P : Shape) (hm : 9 ≤ P.m) (q : QC P) :
    qRootRedPred P q = true ↔ q = zC P ∨ q = invC (zC P) := by
  obtain ⟨h11, h22⟩ := nonthin_of_m9 P hm
  exact qRootRedPred_iff_central_nonthin P (by omega) h11 h22 q

/-- **Based red soundness for all `m ≥ 9`**. -/
theorem qRedPredAt_iff_central9 (P : Shape) (hm : 9 ≤ P.m) (p q : QC P) :
    qRedPredAt P p q = true ↔ q = p * zC P ∨ q = p * invC (zC P) := by
  obtain ⟨h11, h22⟩ := nonthin_of_m9 P hm
  exact qRedPredAt_iff_central_nonthin P (by omega) h11 h22 p q

end QC

end Census
