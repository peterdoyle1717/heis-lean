/-
# Heisenberg.Transfer — injectivity bridge `Q n → H` on short words (n ≥ 8)

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n`
(no kernel-evaluation tactic).

Two results:

  * `H.reverseInvWord_length` — the reverse-inverse word has the same length
    as the original.
  * `evalWord_injective_of_len_sum_le8` — for `n ≥ 8`, if two black words whose
    lengths sum to `≤ 8` evaluate to the same element of `Q n`, then they
    already evaluated to the same element of `H`.  Proof: the concatenation
    `reverseInvWord u ++ v` is a length-`≤8` word whose `Q`-evaluation is the
    identity, so `no_short_relation_nge8` forces its `H`-evaluation to be the
    identity, i.e. `(evalWord u)⁻¹ * evalWord v = 1`.
-/

import Heisenberg.NoShort

namespace Heisenberg

/-! ### (A) Length of the reverse-inverse word -/

/-- `reverseInvWord` preserves length. -/
theorem H.reverseInvWord_length (w : H.Word) :
    (H.reverseInvWord w).length = w.length := by
  unfold H.reverseInvWord
  rw [List.length_reverse, List.length_map]

namespace Q

variable {n : Nat}

/-! ### (B) The injectivity bridge -/

/-- For `n ≥ 8`, if two black words whose lengths sum to `≤ 8` reduce to the
same element of the finite quotient `Q n`, then they already evaluated to the
same element of the infinite cover `H`. -/
theorem evalWord_injective_of_len_sum_le8 (n : Nat) [NeZero n] (hn : 8 ≤ n)
    {u v : H.Word} (hlen : u.length + v.length ≤ 8)
    (h : Q.evalWord (n := n) u = Q.evalWord (n := n) v) :
    H.evalWord u = H.evalWord v := by
  -- The witness word `word := reverseInvWord u ++ v` (no Mathlib `set`).
  -- Length: `word.length = u.length + v.length ≤ 8`.
  have hlen8 : (H.reverseInvWord u ++ v).length ≤ 8 := by
    rw [List.length_append, H.reverseInvWord_length]
    exact hlen
  -- Cover eval: `H.evalWord word = (H.evalWord u)⁻¹ * H.evalWord v`.
  have hcover : H.evalWord (H.reverseInvWord u ++ v)
      = (H.evalWord u)⁻¹ * H.evalWord v := by
    rw [H.evalWord_append, H.evalWord_reverseInvWord]
  -- `reduce n (H.evalWord v) = reduce n (H.evalWord u)` from the `Q`-hypothesis.
  have hredeq : reduce n (H.evalWord v) = reduce n (H.evalWord u) := by
    calc reduce n (H.evalWord v)
        = Q.evalWord (n := n) v := (reduce_evalWord n v).symm
      _ = Q.evalWord (n := n) u := h.symm
      _ = reduce n (H.evalWord u) := reduce_evalWord n u
  -- `Q.evalWord word = one n`.
  have hQword : Q.evalWord (H.reverseInvWord u ++ v) = one n := by
    rw [reduce_evalWord n (H.reverseInvWord u ++ v), hcover, reduce_mul, hredeq,
        ← reduce_mul, H.inv_mul_self', reduce_one]
  -- Apply the no-short-relation theorem.
  have hHword : H.evalWord (H.reverseInvWord u ++ v) = 1 :=
    no_short_relation_nge8 n hn (H.reverseInvWord u ++ v) hlen8 hQword
  -- So `(H.evalWord u)⁻¹ * H.evalWord v = 1`; conclude by group algebra.
  rw [hcover] at hHword
  -- Left-multiply by `H.evalWord u`.
  have hstep : H.evalWord u * ((H.evalWord u)⁻¹ * H.evalWord v) = H.evalWord u * 1 := by
    rw [hHword]
  rw [← H.mul_assoc', H.mul_inv_self', H.one_mul', H.mul_one'] at hstep
  -- `hstep : H.evalWord v = H.evalWord u`
  exact hstep.symm

/-! ### (C) Distance-agreement machinery (Phase 4B, step 4b)

We bridge the `Bool`-valued word-distance predicates `Q.qDistLe`/`Q.qDistEq`
(in the finite quotient) and `H.hDistLe`/`H.hDistEq` (in the infinite cover),
for short words.  The key input is `evalWord_injective_of_len_sum_le8` above. -/

/-- Reducing a single step's `H`-evaluation gives its `Q`-evaluation. -/
theorem reduce_stepEval (n : Nat) [NeZero n] (s : H.Step) :
    reduce n (H.Step.eval s) = Q.evalStep s := by
  cases s with
  | Ap => show reduce n H.A = a n; exact reduce_A n
  | Am => show reduce n H.A⁻¹ = inv (a n); exact reduce_Ainv n
  | Cp => show reduce n H.C = c n; exact reduce_C n
  | Cm => show reduce n H.C⁻¹ = inv (c n); exact reduce_Cinv n

/-- Snoc compatibility of `Q.evalWord` with `Q.evalStep` (no `Q`-associativity
or right-identity needed: the `reduce_stepEval` route avoids both). -/
theorem q_evalWord_append_step (n : Nat) [NeZero n] (u : H.Word) (s : H.Step) :
    Q.evalWord (n := n) (u ++ [s]) = Q.evalWord (n := n) u * Q.evalStep s := by
  have hstep : reduce n (H.evalWord [s]) = Q.evalStep s := by
    have hev : H.evalWord [s] = H.Step.eval s := by
      show H.Step.eval s * H.evalWord ([] : H.Word) = H.Step.eval s
      rw [H.evalWord_nil, H.mul_one']
    rw [hev, reduce_stepEval]
  calc Q.evalWord (n := n) (u ++ [s])
      = reduce n (H.evalWord (u ++ [s])) := reduce_evalWord n (u ++ [s])
    _ = reduce n (H.evalWord u * H.evalWord [s]) := by rw [H.evalWord_append]
    _ = reduce n (H.evalWord u) * reduce n (H.evalWord [s]) := reduce_mul n _ _
    _ = Q.evalWord (n := n) u * reduce n (H.evalWord [s]) := by
          rw [← reduce_evalWord n u]
    _ = Q.evalWord (n := n) u * Q.evalStep s := by rw [hstep]

/-- Unpacking the `Q`-side distance predicate into an existential over words. -/
theorem qDistLe_iff (n : Nat) [NeZero n] (r : Nat) (x : Q n) :
    Q.qDistLe n r x = true ↔
      ∃ w, w ∈ Heisenberg.wordsUpToLength r ∧ Q.evalWord (n := n) w = x := by
  unfold Q.qDistLe Q.qEndpointsUpTo
  rw [List.contains_eq_mem, decide_eq_true_iff, List.mem_map]

end Q

namespace H

/-- Unpacking the `H`-side distance predicate into an existential over words. -/
theorem hDistLe_iff (r : Nat) (x : H) :
    H.hDistLe r x = true ↔
      ∃ w, w ∈ Heisenberg.wordsUpToLength r ∧ H.evalWord w = x := by
  unfold H.hDistLe H.hEndpointsUpTo
  rw [List.contains_eq_mem, decide_eq_true_iff, List.mem_map]

end H

/-! ### Length facts for `wordsUpToLength` -/

/-- Every word in `H.wordsOfLength k` has length exactly `k`. -/
theorem wordsOfLength_length_eq {k : Nat} {v : H.Word}
    (h : v ∈ H.wordsOfLength k) : v.length = k := by
  induction k generalizing v with
  | zero =>
    -- `wordsOfLength 0 = [[]]`
    rw [show H.wordsOfLength 0 = [[]] from rfl, List.mem_singleton] at h
    subst h
    rfl
  | succ m ih =>
    rw [show H.wordsOfLength (m + 1)
          = (H.wordsOfLength m).flatMap (fun w => H.allSteps.map (fun s => s :: w))
        from rfl, List.mem_flatMap] at h
    obtain ⟨w, hw, hv⟩ := h
    rw [List.mem_map] at hv
    obtain ⟨s, _, hsv⟩ := hv
    rw [← hsv, List.length_cons, ih hw]

/-- Every word in `wordsUpToLength r` has length `≤ r`. -/
theorem length_le_of_mem_wordsUpToLength {r : Nat} {w : H.Word}
    (h : w ∈ wordsUpToLength r) : w.length ≤ r := by
  unfold wordsUpToLength at h
  rw [List.mem_flatMap] at h
  obtain ⟨k, hk, hw⟩ := h
  rw [List.mem_range] at hk
  rw [wordsOfLength_length_eq hw]
  omega

namespace Q

/-- **Distance agreement (≤ r), `Bool` equality.**  For `n ≥ 8` and a word `u`
with `u.length + r ≤ 8`, the `Q`-side reachability of `reduce n (H.evalWord u)`
within radius `r` agrees with the `H`-side reachability of `H.evalWord u`. -/
theorem qDistLe_reduce_evalWord_iff_hDistLe (n : Nat) [NeZero n] (hn : 8 ≤ n)
    (u : H.Word) (r : Nat) (hlen : u.length + r ≤ 8) :
    Q.qDistLe n r (reduce n (H.evalWord u)) = H.hDistLe r (H.evalWord u) := by
  -- Rewrite the `Q`-argument as `Q.evalWord u`.
  rw [← reduce_evalWord n u]
  -- Reduce Bool equality to an iff of the two `= true` conditions.
  rw [Bool.eq_iff_iff, qDistLe_iff, H.hDistLe_iff]
  constructor
  · -- (⟹) Q-side existential ⇒ H-side existential (uses injectivity bridge).
    rintro ⟨w, hw, hwq⟩
    refine ⟨w, hw, ?_⟩
    have hwlen : w.length ≤ r := length_le_of_mem_wordsUpToLength hw
    have hsum : w.length + u.length ≤ 8 := by omega
    exact evalWord_injective_of_len_sum_le8 n hn hsum hwq
  · -- (⟸) H-side existential ⇒ Q-side existential (no `hn` needed).
    rintro ⟨w, hw, hwh⟩
    refine ⟨w, hw, ?_⟩
    rw [reduce_evalWord n w, hwh, ← reduce_evalWord n u]

/-- **Distance agreement (= r), `Bool` equality.**  Same hypotheses as
`qDistLe_reduce_evalWord_iff_hDistLe`; transports the "exactly `r`" predicate. -/
theorem qDistEq_reduce_evalWord_iff_hDistEq (n : Nat) [NeZero n] (hn : 8 ≤ n)
    (u : H.Word) (r : Nat) (hlen : u.length + r ≤ 8) :
    Q.qDistEq n r (reduce n (H.evalWord u)) = H.hDistEq r (H.evalWord u) := by
  unfold Q.qDistEq H.hDistEq
  have hlen' : u.length + (r - 1) ≤ 8 := by omega
  rw [qDistLe_reduce_evalWord_iff_hDistLe n hn u r hlen,
      qDistLe_reduce_evalWord_iff_hDistLe n hn u (r - 1) hlen']

end Q

/-! ### (D) Root-red predicate transfer (Phase 4B, step 4b — predicate level)

The `Bool`-valued root-red predicate `qRootRedPred`/`hRootRedPred` packages the
two distance facts that define a root red candidate: the point is at distance
exactly 4 from the identity, and all four of its black neighbours are at distance
exactly 3.  For a length-4 word `u`, the `Q`-side predicate at `reduce n
(H.evalWord u)` agrees with the `H`-side predicate at `H.evalWord u`. -/

namespace Q

/-- Word-based root red predicate in the finite quotient `Q n`: distance exactly
4 from the identity, with all four black neighbours at distance exactly 3. -/
def qRootRedPred (n : Nat) [NeZero n] (q : Q n) : Bool :=
  qDistEq n 4 q && (qBlackNeighbors q).all (fun r => qDistEq n 3 r)

end Q

namespace H

/-- Word-based root red predicate in the infinite cover `H`: distance exactly 4
from the identity, with all four black neighbours at distance exactly 3. -/
def hRootRedPred (x : H) : Bool :=
  hDistEq 4 x && (hBlackNeighbors x).all (fun r => hDistEq 3 r)

end H

namespace Q

/-- Per-step neighbour distance agreement: for `n ≥ 8` and a length-4 word `u`,
the radius-3 reachability of the `Q`-side neighbour `reduce n (H.evalWord u) *
Q.evalStep s` agrees with the radius-3 reachability of the `H`-side neighbour
`H.evalWord u * H.Step.eval s`.  This is the per-step instance of
`qDistEq_reduce_evalWord_iff_hDistEq` applied to the snoc word `u ++ [s]`. -/
theorem neighbor_dist (n : Nat) [NeZero n] (hn : 8 ≤ n) (u : H.Word)
    (hu : u.length = 4) (s : H.Step) :
    Q.qDistEq n 3 (reduce n (H.evalWord u) * Q.evalStep s)
      = H.hDistEq 3 (H.evalWord u * H.Step.eval s) := by
  -- Rewrite the `Q`-side neighbour as `reduce n (H.evalWord (u ++ [s]))`.
  have hQarg : reduce n (H.evalWord u) * Q.evalStep s
      = reduce n (H.evalWord (u ++ [s])) := by
    rw [← reduce_evalWord n u, ← q_evalWord_append_step, reduce_evalWord n (u ++ [s])]
  -- Rewrite the `H`-side neighbour as `H.evalWord (u ++ [s])`.
  have hHarg : H.evalWord u * H.Step.eval s = H.evalWord (u ++ [s]) := by
    have hev : H.evalWord [s] = H.Step.eval s := by
      show H.Step.eval s * H.evalWord ([] : H.Word) = H.Step.eval s
      rw [H.evalWord_nil, H.mul_one']
    rw [H.evalWord_append, hev]
  rw [hQarg, hHarg]
  -- Length side condition: `(u ++ [s]).length + 3 = 5 + 3 = 8 ≤ 8`.
  have hlen : (u ++ [s]).length + 3 ≤ 8 := by
    rw [List.length_append, hu]; simp
  exact qDistEq_reduce_evalWord_iff_hDistEq n hn (u ++ [s]) 3 hlen

/-- **Root-red predicate transfer.**  For `n ≥ 8` and a length-4 word `u`, the
finite-quotient root-red predicate at `reduce n (H.evalWord u)` agrees with the
infinite-cover root-red predicate at `H.evalWord u`. -/
theorem rootRedPred_reduce_evalWord_iff (n : Nat) [NeZero n] (hn : 8 ≤ n)
    (u : H.Word) (hu : u.length = 4) :
    Q.qRootRedPred n (reduce n (H.evalWord u)) = H.hRootRedPred (H.evalWord u) := by
  unfold Q.qRootRedPred H.hRootRedPred
  -- The distance-4 conjunct agrees by the (= r) distance transfer.
  have hA : Q.qDistEq n 4 (reduce n (H.evalWord u)) = H.hDistEq 4 (H.evalWord u) := by
    have hlen : u.length + 4 ≤ 8 := by rw [hu]; omega
    exact qDistEq_reduce_evalWord_iff_hDistEq n hn u 4 hlen
  rw [hA]
  -- It remains to match the neighbour `.all` conjuncts.
  -- Rewrite the `Q`-side argument as `Q.evalWord u` so `qBlackNeighbors` unfolds
  -- to products with the generators `a n`, `inv (a n)`, `c n`, `inv (c n)`.
  rw [← reduce_evalWord n u]
  -- Unfold both 4-element neighbour lists and the `.all` over them.
  show (H.hDistEq 4 (H.evalWord u) &&
      (qBlackNeighbors (Q.evalWord (n := n) u)).all (fun r => qDistEq n 3 r))
    = (H.hDistEq 4 (H.evalWord u) &&
      (H.hBlackNeighbors (H.evalWord u)).all (fun r => H.hDistEq 3 r))
  unfold Q.qBlackNeighbors H.hBlackNeighbors
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  -- Put the `Q`-side neighbour list back into `reduce n (H.evalWord u) * _` form
  -- so `neighbor_dist` applies.  The four generators are the four `evalStep s`.
  rw [reduce_evalWord n u]
  -- Match the four entries pairwise:
  --   Ap ↔ x*A, Am ↔ x*A⁻¹, Cp ↔ x*C, Cm ↔ x*C⁻¹.
  -- `Q.evalStep Ap = a n`, `Am = inv (a n)`, `Cp = c n`, `Cm = inv (c n)` (rfl);
  -- `H.Step.eval Ap = A`, `Am = A⁻¹`, `Cp = C`, `Cm = C⁻¹` (rfl).  Rewriting each
  -- generator into its `evalStep`/`Step.eval` form lets the four per-step
  -- agreements `neighbor_dist … s` fire under the leading `H.hDistEq 4` conjunct.
  -- Rewrite inverse generators (`inv (a n)`, `inv (c n)`, `A⁻¹`, `C⁻¹`) BEFORE
  -- the bare generators: rewriting `a n → evalStep Ap` first would also rewrite
  -- the `a n` inside `inv (a n)`, leaving no match for `inv (a n)`.  Likewise on
  -- the `H` side `A⁻¹` contains `A`.
  rw [show (inv (a n) : Q n) = Q.evalStep H.Step.Am from rfl,
      show (inv (c n) : Q n) = Q.evalStep H.Step.Cm from rfl,
      show (a n : Q n) = Q.evalStep H.Step.Ap from rfl,
      show (c n : Q n) = Q.evalStep H.Step.Cp from rfl,
      show (H.A⁻¹ : H) = H.Step.eval H.Step.Am from rfl,
      show (H.C⁻¹ : H) = H.Step.eval H.Step.Cm from rfl,
      show (H.A : H) = H.Step.eval H.Step.Ap from rfl,
      show (H.C : H) = H.Step.eval H.Step.Cp from rfl,
      neighbor_dist n hn u hu H.Step.Ap,
      neighbor_dist n hn u hu H.Step.Am,
      neighbor_dist n hn u hu H.Step.Cp,
      neighbor_dist n hn u hu H.Step.Cm]

/-! ### (E) Root-red candidate-set ↔ predicate, and the `Q`/`H` correspondence -/

/-- **Membership in `rootRedCandidates` as a predicate.**  A point lies in the
finite-quotient root-red candidate list iff it is a length-≤4 word endpoint
(modulo dedup) satisfying the packaged root-red predicate `qRootRedPred`. -/
theorem mem_rootRedCandidates_iff (n : Nat) [NeZero n] (q : Q n) :
    q ∈ Q.rootRedCandidates n ↔
      q ∈ (Q.qEndpointsUpTo n 4).eraseDups ∧ Q.qRootRedPred n q = true := by
  unfold Q.rootRedCandidates Q.qRootRedPred
  rw [List.mem_filter, List.mem_filter, Bool.and_eq_true]
  -- Goal: (q ∈ eraseDups ∧ qDistEq … = true) ∧ (all … = true)
  --   ↔  q ∈ eraseDups ∧ (qDistEq … = true ∧ all … = true)
  constructor
  · rintro ⟨⟨hmem, hd⟩, hall⟩; exact ⟨hmem, hd, hall⟩
  · rintro ⟨hmem, hd, hall⟩; exact ⟨⟨hmem, hd⟩, hall⟩

end Q

namespace H

/-- **Membership in `redCandidatesInf` as a predicate.**  Analogue of
`Q.mem_rootRedCandidates_iff` in the infinite cover `H`. -/
theorem mem_redCandidatesInf_iff (x : H) :
    x ∈ H.redCandidatesInf ↔
      x ∈ (H.hEndpointsUpTo 4).eraseDups ∧ H.hRootRedPred x = true := by
  unfold H.redCandidatesInf H.hRootRedPred
  rw [List.mem_filter, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hmem, hd⟩, hall⟩; exact ⟨hmem, hd, hall⟩
  · rintro ⟨hmem, hd, hall⟩; exact ⟨⟨hmem, hd⟩, hall⟩

end H

namespace Q

/-- A length-≤4 word whose `Q`-endpoint is at distance *exactly* 4 from the
identity must have length exactly 4: distance exactly 4 rules out reachability
within radius 3, while membership in `wordsUpToLength 4` caps the length at 4. -/
theorem length_eq_four_of_qDistEq4 (n : Nat) [NeZero n] {w : H.Word}
    (hw : w ∈ Heisenberg.wordsUpToLength 4)
    (hd : Q.qDistEq n 4 (Q.evalWord (n := n) w) = true) : w.length = 4 := by
  have hle4 : w.length ≤ 4 := length_le_of_mem_wordsUpToLength hw
  -- Suppose `w.length ≤ 3`; derive `qDistLe n 3 (evalWord w) = true`,
  -- contradicting the `! qDistLe n 3 …` factor of `qDistEq n 4 …`.
  have hnot3 : ¬ (w.length ≤ 3) := by
    intro h3
    have hw3 : w ∈ Heisenberg.wordsUpToLength 3 := H.mem_wordsUpToLength w h3
    have hle3 : Q.qDistLe n 3 (Q.evalWord (n := n) w) = true :=
      (qDistLe_iff n 3 (Q.evalWord (n := n) w)).mpr ⟨w, hw3, rfl⟩
    -- `qDistEq n 4 = qDistLe n 4 && ! qDistLe n 3`; from `hd` the `!` factor is true.
    have : (Q.qDistLe n 4 (Q.evalWord (n := n) w)
            && ! Q.qDistLe n 3 (Q.evalWord (n := n) w)) = true := hd
    rw [Bool.and_eq_true] at this
    rw [hle3] at this
    simp at this
  omega

end Q

namespace H

/-- Infinite-cover analogue of `Q.length_eq_four_of_qDistEq4`. -/
theorem length_eq_four_of_hDistEq4 {w : H.Word}
    (hw : w ∈ Heisenberg.wordsUpToLength 4)
    (hd : H.hDistEq 4 (H.evalWord w) = true) : w.length = 4 := by
  have hle4 : w.length ≤ 4 := length_le_of_mem_wordsUpToLength hw
  have hnot3 : ¬ (w.length ≤ 3) := by
    intro h3
    have hw3 : w ∈ Heisenberg.wordsUpToLength 3 := H.mem_wordsUpToLength w h3
    have hle3 : H.hDistLe 3 (H.evalWord w) = true :=
      (H.hDistLe_iff 3 (H.evalWord w)).mpr ⟨w, hw3, rfl⟩
    have : (H.hDistLe 4 (H.evalWord w) && ! H.hDistLe 3 (H.evalWord w)) = true := hd
    rw [Bool.and_eq_true] at this
    rw [hle3] at this
    simp at this
  omega

end H

namespace Q

/-- **Root-red candidate correspondence (`n ≥ 8`).**  A point of the finite
quotient `Q n` is a root-red candidate iff it is the `reduce`-image of some
root-red candidate of the infinite cover `H`.  The bridge is the length-4
word `w` witnessing the candidate on each side, transported by
`rootRedPred_reduce_evalWord_iff` and `reduce_evalWord`. -/
theorem rootRedCandidates_correspond_nge8 (n : Nat) [NeZero n] (hn : 8 ≤ n)
    (q : Q n) :
    q ∈ Q.rootRedCandidates n ↔ ∃ x, x ∈ H.redCandidatesInf ∧ reduce n x = q := by
  constructor
  · -- (⟹)
    intro hq
    rw [mem_rootRedCandidates_iff] at hq
    obtain ⟨hmem, hpred⟩ := hq
    -- Membership in the deduped endpoint list ⇒ a length-≤4 word `w` with
    -- `Q.evalWord w = q`.
    rw [List.mem_eraseDups] at hmem
    unfold Q.qEndpointsUpTo at hmem
    rw [List.mem_map] at hmem
    obtain ⟨w, hw, hwq⟩ := hmem
    -- The distance-4 conjunct of `qRootRedPred` forces `w.length = 4`.
    have hd4 : Q.qDistEq n 4 q = true := by
      unfold Q.qRootRedPred at hpred
      rw [Bool.and_eq_true] at hpred; exact hpred.1
    have hwlen : w.length = 4 := by
      apply length_eq_four_of_qDistEq4 n hw
      rw [hwq]; exact hd4
    -- Build the cover witness `x := H.evalWord w`.
    refine ⟨H.evalWord w, ?_, ?_⟩
    · -- `H.evalWord w ∈ redCandidatesInf`.
      rw [H.mem_redCandidatesInf_iff]
      refine ⟨?_, ?_⟩
      · rw [List.mem_eraseDups]
        unfold H.hEndpointsUpTo
        rw [List.mem_map]; exact ⟨w, hw, rfl⟩
      · -- `hRootRedPred (H.evalWord w) = qRootRedPred n (reduce n (H.evalWord w)) = qRootRedPred n q`.
        rw [← rootRedPred_reduce_evalWord_iff n hn w hwlen,
            ← reduce_evalWord n w, hwq]
        exact hpred
    · -- `reduce n (H.evalWord w) = q`.
      rw [reduce_evalWord n w] at *
      exact hwq
  · -- (⟸)
    rintro ⟨x, hx, hxq⟩
    rw [H.mem_redCandidatesInf_iff] at hx
    obtain ⟨hmem, hpred⟩ := hx
    rw [List.mem_eraseDups] at hmem
    unfold H.hEndpointsUpTo at hmem
    rw [List.mem_map] at hmem
    obtain ⟨w, hw, hwx⟩ := hmem
    -- The distance-4 conjunct of `hRootRedPred` forces `w.length = 4`.
    have hd4 : H.hDistEq 4 x = true := by
      unfold H.hRootRedPred at hpred
      rw [Bool.and_eq_true] at hpred; exact hpred.1
    have hwlen : w.length = 4 := by
      apply H.length_eq_four_of_hDistEq4 hw
      rw [hwx]; exact hd4
    -- `q = reduce n x = reduce n (H.evalWord w) = Q.evalWord w`.
    have hqval : q = Q.evalWord (n := n) w := by
      rw [← hxq, ← hwx, reduce_evalWord n w]
    rw [mem_rootRedCandidates_iff]
    refine ⟨?_, ?_⟩
    · rw [List.mem_eraseDups]
      unfold Q.qEndpointsUpTo
      rw [List.mem_map]; exact ⟨w, hw, hqval.symm⟩
    · -- `qRootRedPred n q = qRootRedPred n (reduce n (H.evalWord w)) = hRootRedPred (H.evalWord w) = hRootRedPred x`.
      rw [hqval, reduce_evalWord n w, rootRedPred_reduce_evalWord_iff n hn w hwlen, hwx]
      exact hpred

end Q

/-! ### (F) `reduce` on the central generator `Z` and its inverse

The eval bridge handles the black generators `A, C` (and their inverses) via
`reduce_A`/`reduce_C`/`reduce_Ainv`/`reduce_Cinv` in `Reduce.lean`.  The central
generator `Z` is reduced here: `reduce n Z = z n`, and `reduce n Z⁻¹ = inv (z n)`
(the search-based inverse).  As in the `A`/`C` case, the inverse identity is
pinned down by left cancellation by `z n` (no `Q`-associativity assumed). -/

namespace Q

variable {n : Nat}

/-- `reduce n Z = z n`. -/
theorem reduce_Z (n : Nat) [NeZero n] : reduce n H.Z = Q.z n := by
  refine Q_ext ?_ ?_ ?_
  · show intToFin n H.Z.i = (Q.z n).i
    rw [H.Z_i]; exact intToFin_zero n
  · show intToFin n H.Z.j = (Q.z n).j
    rw [H.Z_j]; exact intToFin_zero n
  · show intToFin n (H.Z.k + H.Z.i / n - H.Z.j / n) = (Q.z n).k
    rw [H.Z_i, H.Z_j, H.Z_k, Int.zero_ediv, Int.add_zero, Int.sub_zero]
    show intToFin n 1 = (1 : Fin n)
    exact intToFin_one n

/-- Left cancellation by `z n`.  Mirrors `a_left_cancel`/`c_left_cancel`. -/
theorem z_left_cancel (n : Nat) [NeZero n] (x y : Q n) (h : Q.z n * x = Q.z n * y) :
    x = y := by
  have hn := pos_of_neZero n
  have ei : (Q.z n * x).i.val = (Q.z n * y).i.val := by rw [h]
  have ej : (Q.z n * x).j.val = (Q.z n * y).j.val := by rw [h]
  have ek : (Q.z n * x).k.val = (Q.z n * y).k.val := by rw [h]
  simp only [mul_i, mul_j, mul_k] at ei ej ek
  have hZi : (Q.z n).i.val = 0 := rfl
  have hZj : (Q.z n).j.val = 0 := rfl
  have hZk : (Q.z n).k.val = 1 % n := rfl
  simp only [hZi, hZj, hZk] at ei ej ek
  have hxi : x.i.val = y.i.val := mod_add_cancel n _ _ _ x.i.isLt y.i.isLt ei
  have hxj : x.j.val = y.j.val := mod_add_cancel n _ _ _ x.j.isLt y.j.isLt ej
  refine Q_ext (Fin.ext hxi) (Fin.ext hxj) (Fin.ext ?_)
  rw [hxi, hxj] at ek
  -- Both `i`- and `j`-carries vanish (`(z n).i = 0`), so they are `(0 + y.•)/n`.
  rw [Nat.div_eq_of_lt (show (0 + y.i.val) < n by omega),
      Nat.div_eq_of_lt (show (0 + y.j.val) < n by omega)] at ek
  rw [Nat.zero_mul] at ek
  -- `ek : (1 % n + x.k.val + 0 + 0 + n - 0) % n = (1 % n + y.k.val + 0 + 0 + n - 0) % n`
  have hL : (1 % n + x.k.val + 0 + 0 + n - 0) = (1 % n + n) + x.k.val := by omega
  have hR : (1 % n + y.k.val + 0 + 0 + n - 0) = (1 % n + n) + y.k.val := by omega
  rw [hL, hR] at ek
  exact mod_add_cancel n _ _ _ x.k.isLt y.k.isLt ek

/-- If `g` admits left cancellation and `x` is a right inverse of `g`, then the
search-based inverse `inv g` equals `x`.  Mirrors the extraction in
`reduce_Ainv`. -/
theorem inv_eq_of_left_cancel (n : Nat) [NeZero n] (g x : Q n)
    (hcancel : ∀ y z, g * y = g * z → y = z) (hx : g * x = Q.one n) :
    Q.inv g = x := by
  have hbeq : (g * x == one n) = true := by
    simp only [BEq.beq]; rw [hx]; exact decide_eq_true rfl
  have hne : inv? g ≠ none := by
    intro hnone
    unfold inv? at hnone
    rw [List.find?_eq_none] at hnone
    exact absurd hbeq (by have := hnone _ (mem_allQ n x); simp_all)
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hne
  have hpred : (g * r == one n) = true := by
    unfold inv? at hr
    exact List.find?_some (p := fun y => g * y == one n) (l := allQ n) hr
  have hr_eq : g * r = one n := by
    have := hpred; simp only [BEq.beq] at this; exact of_decide_eq_true this
  have hinv : inv g = r := by unfold inv; rw [hr]; rfl
  rw [hinv]
  exact hcancel r x (by rw [hr_eq, hx])

/-- `reduce n Z⁻¹` is the search-computed inverse `inv (z n)`. -/
theorem reduce_Zinv (n : Nat) [NeZero n] : reduce n H.Z⁻¹ = Q.inv (Q.z n) := by
  have hone : Q.z n * reduce n H.Z⁻¹ = one n := by
    rw [← reduce_Z, ← reduce_mul, H.mul_inv_self', reduce_one]
  exact (inv_eq_of_left_cancel n (Q.z n) (reduce n H.Z⁻¹) (z_left_cancel n) hone).symm

end Q

/-! ### (G) `n ≥ 5` root-red candidate gate

The finite root-red candidate set in `Q n` equals `{z n, (z n)⁻¹}` for every
`n ≥ 5`.  For `n ≥ 8` this is the *structural* consequence of the
`Q`/`H` candidate correspondence `rootRedCandidates_correspond_nge8`, the
infinite-cover certificate `redCandidatesInf_eq`, and `reduce_Z`/`reduce_Zinv`.
For `n = 5, 6, 7` it is supplied by the committed finite certificates
`root_red_candidates_Q5/6/7`.

These proofs are structural in `n` and use no kernel-evaluation tactic; the
only such cost is inherited through the certificates
`redCandidatesInf_eq` / `root_red_candidates_Q5/6/7`. -/

/-! #### A general `sameSet`/membership helper -/

/-- `eraseDups` always produces a `Nodup` list.  Core Lean's library has
`mem_eraseDups` and `eraseDups_cons` but no `nodup_eraseDups`; we prove it by
well-founded recursion on length (the `eraseDups_cons` step recurses on a
*filtered* tail, so plain structural induction does not directly apply). -/
theorem nodup_eraseDups {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · -- The head `a` is not among the deduped, `(· ≠ a)`-filtered tail.
      intro hmem
      rw [List.mem_eraseDups, List.mem_filter] at hmem
      obtain ⟨_, hba⟩ := hmem
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hba
      exact hba rfl
    · -- The deduped tail is `Nodup` by the recursive call (length strictly drops).
      exact nodup_eraseDups (as.filter (fun b => !b == a))
  termination_by l => l.length
  decreasing_by
    simp only [List.length_cons]
    have := List.length_filter_le (fun b => !b == a) as
    omega

/-- **`sameSet` from a pair-membership characterization.**  If `a ≠ b` and the
members of `xs` are exactly `a` and `b`, then `sameSet xs [a, b]` holds.  Length
of `xs.eraseDups` is forced to be `2` via a permutation `xs.eraseDups ~ [a, b]`
(established by `perm_iff_count`, since both sides are `Nodup` with the same
membership). -/
theorem sameSet_pair_of_mem_iff {α : Type _} [BEq α] [LawfulBEq α]
    (xs : List α) (a b : α) (hab : a ≠ b)
    (hmem : ∀ x, x ∈ xs ↔ x = a ∨ x = b) : sameSet xs [a, b] = true := by
  -- `[a, b].eraseDups = [a, b]` because `a ≠ b`.
  have hba : (!b == a) = true := by
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    exact fun h => hab h.symm
  have hdedup : ([a, b] : List α).eraseDups = [a, b] := by
    rw [List.eraseDups_cons]
    have hfilt : ([b].filter (fun c => !c == a)) = [b] := by
      simp only [List.filter_cons, hba, List.filter_nil, if_true]
    rw [hfilt]
    -- `[b].eraseDups = [b]` (singleton: `eraseDups_cons` then `filter_nil`/`eraseDups_nil`).
    rw [List.eraseDups_cons, List.filter_nil, List.eraseDups_nil]
  -- The two-element target is `Nodup`.
  have hnd2 : ([a, b] : List α).Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp only [List.mem_singleton]; exact hab, by simp⟩
  -- Membership in `xs.eraseDups` matches membership in `[a, b]`.
  have hxsnd : (xs.eraseDups).Nodup := nodup_eraseDups xs
  have hmem' : ∀ x, x ∈ xs.eraseDups ↔ x ∈ ([a, b] : List α) := by
    intro x
    rw [List.mem_eraseDups, hmem, List.mem_cons, List.mem_singleton]
  -- A permutation `xs.eraseDups ~ [a, b]` via matching counts (both `Nodup`).
  have hperm : List.Perm xs.eraseDups [a, b] := by
    rw [List.perm_iff_count]
    intro x
    rw [List.Nodup.count hxsnd, List.Nodup.count hnd2]
    simp only [hmem' x]
  -- Now discharge the three `Bool` conjuncts of `sameSet`.
  unfold sameSet
  rw [hdedup]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · -- Length: `xs.eraseDups.length = [a, b].length` via the permutation.
    rw [beq_iff_eq, hperm.length_eq]
  · -- `xs.eraseDups.all ([a, b].contains ·)`.
    rw [List.all_eq_true]
    intro e he
    rw [List.contains_eq_mem, decide_eq_true_iff]
    exact (hmem' e).mp he
  · -- `[a, b].all (xs.eraseDups.contains ·)`.
    rw [List.all_eq_true]
    intro e he
    rw [List.contains_eq_mem, decide_eq_true_iff]
    exact (hmem' e).mpr he

namespace H

/-! #### (T1) Membership in `redCandidatesInf` is exactly `{Z, Z⁻¹}` -/

/-- **(T1)** The infinite-cover root-red candidate set is `{Z, Z⁻¹}`: membership
in `redCandidatesInf` is equivalent to being `Z` or `Z⁻¹`.  Extracted from the
committed `redCandidatesInf_eq` certificate via the `sameSet`/membership
unfolding. -/
theorem mem_redCandidatesInf_iff_Z (x : H) :
    x ∈ H.redCandidatesInf ↔ x = H.Z ∨ x = H.Z⁻¹ := by
  have h := H.redCandidatesInf_eq
  -- Unfold `sameSet` and split the three `Bool` conjuncts (keep `h` intact).
  unfold Heisenberg.sameSet at h
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at h
  -- `h.1.2 : redCandidatesInf.eraseDups.all ([Z, Z⁻¹].eraseDups.contains ·)`.
  -- `h.2   : [Z, Z⁻¹].eraseDups.all (redCandidatesInf.eraseDups.contains ·)`.
  have hfwd := h.1.2
  have hback := h.2
  rw [List.all_eq_true] at hfwd hback
  constructor
  · -- (⟹) membership ⇒ `= Z ∨ = Z⁻¹`.
    intro hxmem
    have hxmem' : x ∈ H.redCandidatesInf.eraseDups := List.mem_eraseDups.mpr hxmem
    have hc := hfwd x hxmem'
    rw [List.contains_eq_mem, decide_eq_true_iff, List.mem_eraseDups] at hc
    rw [List.mem_cons, List.mem_singleton] at hc
    exact hc
  · -- (⟸) `= Z ∨ = Z⁻¹` ⇒ membership.  Use the reverse-direction conjunct.
    intro hx
    have hxin : x ∈ ([Z, Z⁻¹] : List H).eraseDups := by
      rw [List.mem_eraseDups, List.mem_cons, List.mem_singleton]; exact hx
    have hc := hback x hxin
    rw [List.contains_eq_mem, decide_eq_true_iff, List.mem_eraseDups] at hc
    exact hc

end H

namespace Q

variable {n : Nat}

/-! #### (T2) `n ≥ 8` membership is exactly `{z n, (z n)⁻¹}` -/

/-- **(T2)** For `n ≥ 8`, a point of `Q n` is a root-red candidate iff it is
`z n` or `inv (z n)`.  Combines the `Q`/`H` correspondence with the infinite
cover's `{Z, Z⁻¹}` description and `reduce_Z`/`reduce_Zinv`. -/
theorem root_red_candidates_nge8_mem (n : Nat) [NeZero n] (hn : 8 ≤ n) (q : Q n) :
    q ∈ Q.rootRedCandidates n ↔ q = Q.z n ∨ q = Q.inv (Q.z n) := by
  rw [rootRedCandidates_correspond_nge8 n hn]
  constructor
  · -- (⟹) some `x ∈ redCandidatesInf` reduces to `q`.
    rintro ⟨x, hx, hxq⟩
    rw [H.mem_redCandidatesInf_iff_Z] at hx
    rcases hx with rfl | rfl
    · left; rw [← hxq, reduce_Z]
    · right; rw [← hxq, reduce_Zinv]
  · -- (⟸) provide the witness `Z` (resp. `Z⁻¹`).
    rintro (rfl | rfl)
    · exact ⟨H.Z, (H.mem_redCandidatesInf_iff_Z H.Z).mpr (Or.inl rfl), reduce_Z n⟩
    · exact ⟨H.Z⁻¹, (H.mem_redCandidatesInf_iff_Z H.Z⁻¹).mpr (Or.inr rfl), reduce_Zinv n⟩

/-! #### (T4) `z n ≠ inv (z n)` for `n ≥ 8` -/

/-- **(T4)** For `n ≥ 8`, `z n` and its inverse are distinct.  The central
coordinates differ: `(z n).k.val = 1` while `(inv (z n)).k.val = n - 1` (since
`inv (z n) = reduce n Z⁻¹` and `Z⁻¹.k = -1`, giving `(-1).emod n = n - 1`).  If
they were equal we would get `1 = n - 1`, i.e. `n = 2`, contradicting `n ≥ 8`. -/
theorem z_ne_zinv_nge8 (n : Nat) [NeZero n] (hn : 8 ≤ n) : Q.z n ≠ Q.inv (Q.z n) := by
  intro heq
  -- The `.k` values must agree (via `congrArg`; a `rw [heq]` would also rewrite
  -- the `z n` *inside* `inv (z n)`).
  have hk : (Q.z n).k.val = (Q.inv (Q.z n)).k.val :=
    congrArg (fun w => w.k.val) heq
  -- LHS `= 1`: `(z n).k = (1 : Fin n)`, `(1 : Fin n).val = 1 % n`, and `1 % n = 1`
  -- since `1 < n` (omega does not reduce `%` with a *variable* modulus, so use
  -- `Nat.mod_eq_of_lt`).
  have hL : (Q.z n).k.val = 1 := by
    show (1 % n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  -- RHS `= n - 1`: rewrite `inv (z n)` as `reduce n Z⁻¹`.
  have h1n : (1 : Int) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  have hR : (Q.inv (Q.z n)).k.val = n - 1 := by
    rw [← reduce_Zinv n]
    -- `(reduce n Z⁻¹).k = intToFin n (Z⁻¹.k + Z⁻¹.i.ediv n - Z⁻¹.j.ediv n)`.
    show (intToFin n (H.Z⁻¹.k + H.Z⁻¹.i.ediv n - H.Z⁻¹.j.ediv n)).val = n - 1
    -- `Z⁻¹.i = 0`, `Z⁻¹.j = 0`, `Z⁻¹.k = -1 + 0*0 = -1`.
    have hZi : H.Z⁻¹.i = 0 := by rw [H.inv_i, H.Z_i]; rfl
    have hZj : H.Z⁻¹.j = 0 := by rw [H.inv_j, H.Z_j]; rfl
    have hZk : H.Z⁻¹.k = -1 := by rw [H.inv_k, H.Z_i, H.Z_j, H.Z_k]; rfl
    rw [hZi, hZj, hZk]
    -- The two `ediv 0 n` carries are `0` (`Int.zero_ediv`, defeq to the `.ediv`
    -- method form), so `(-1 + 0) - 0 = -1`.
    have hzed : (0 : Int).ediv (n : Int) = 0 := Int.zero_ediv (n : Int)
    rw [hzed, Int.add_zero, Int.sub_zero]
    -- `(intToFin n (-1)).val = ((-1).emod n).toNat`; show `(-1).emod n = n - 1`.
    rw [intToFin_val]
    have hemod : ((-1 : Int)).emod n = (n : Int) - 1 := by
      -- Work in `%`-notation form (`Int.emod` IS `%`); `.emod` here is defeq to `%`.
      -- `(n-1) + n*(-1) ≡ -1`, and `0 ≤ n-1 < n`, so the Euclidean remainder is `n-1`.
      have key : ((n : Int) - 1 + (n : Int) * (-1)) % (n : Int) = (n : Int) - 1 := by
        rw [Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have heq2 : ((n : Int) - 1 + (n : Int) * (-1)) = (-1 : Int) := by omega
      rw [heq2] at key
      exact key
    rw [hemod]
    -- `((n : Int) - 1).toNat = n - 1`.
    rw [show ((n : Int) - 1) = ((n - 1 : Nat) : Int) by
          rw [Int.natCast_sub (by omega)]; rfl]
    exact Int.toNat_natCast (n - 1)
  -- Combine: `hk : A = B`, `hL : A = 1`, `hR : B = n - 1` ⇒ `1 = n - 1`,
  -- contradicting `n ≥ 8`.
  omega

/-! #### (T5) `n ≥ 8` `sameSet` -/

/-- **(T5)** For `n ≥ 8`, the finite root-red candidate set equals `{z n, inv (z
n)}` (as a `sameSet`).  Assembles (T2) `root_red_candidates_nge8_mem`, (T4)
`z_ne_zinv_nge8`, and the `sameSet_pair_of_mem_iff` helper. -/
theorem root_red_candidates_nge8 (n : Nat) [NeZero n] (hn : 8 ≤ n) :
    sameSet (Q.rootRedCandidates n) [Q.z n, Q.inv (Q.z n)] = true :=
  sameSet_pair_of_mem_iff (Q.rootRedCandidates n) (Q.z n) (Q.inv (Q.z n))
    (z_ne_zinv_nge8 n hn) (root_red_candidates_nge8_mem n hn)

/-! #### (T6) `n ≥ 5` root-red candidate gate -/

/-- **(T6)** For every `n ≥ 5`, the finite root-red candidate set equals
`{z n, inv (z n)}`.  For `n ≥ 8` this is the structural `root_red_candidates_nge8`;
for `n = 5, 6, 7` it is the committed finite certificate. -/
theorem root_red_candidates_nge5 (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    sameSet (Q.rootRedCandidates n) [Q.z n, Q.inv (Q.z n)] = true := by
  by_cases h8 : 8 ≤ n
  · exact root_red_candidates_nge8 n h8
  · have hcases : n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact root_red_candidates_Q5
    · exact root_red_candidates_Q6
    · exact root_red_candidates_Q7

end Q

end Heisenberg
