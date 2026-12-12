/-
# Heisenberg.AllP — left-translated word-distance predicates on `Q n`

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` (no
kernel-evaluation tactic).

The root-level word-distance predicates of `WordMetric.lean`
(`Q.qDistLe`/`Q.qDistEq`) measure word distance *from the identity*.  Here we
left-translate them to an arbitrary basepoint `p : Q n`: a point `q` is at word
distance `≤ r` from `p` iff `q = p * e` for some endpoint `e` of a black word of
length `≤ r`.

The two transport lemmas (`qDistLeAt_transport`, `qDistEqAt_transport`) reduce
the based predicates back to the root predicates at the left-translated argument
`invQ p * q`, using only the group laws of `QAlgebra.lean` (associativity, unit,
two-sided inverse, left cancellation) — no carry arithmetic.
-/

import Heisenberg.QAlgebra
import Heisenberg.Transfer

namespace Heisenberg

namespace Q

variable {n : Nat}

/-! ### Based endpoint list -/

/-- Endpoints in `Q n` of all black words of length `≤ r`, left-translated by a
basepoint `p`: `p * evalWord w` for each black word `w` with `w.length ≤ r`. -/
def qEndpointsAt (n : Nat) [NeZero n] (p : Q n) (r : Nat) : List (Q n) :=
  (wordsUpToLength r).map (fun w => p * Q.evalWord (n := n) w)

/-- The based endpoint list is the root endpoint list left-multiplied by `p`. -/
theorem qEndpointsAt_eq_map (n : Nat) [NeZero n] (p : Q n) (r : Nat) :
    qEndpointsAt n p r = (Q.qEndpointsUpTo n r).map (fun e => p * e) := by
  unfold qEndpointsAt Q.qEndpointsUpTo
  -- RHS: `((wordsUpToLength r).map evalWord).map (p * ·)`.
  -- `map_map` folds the two maps into one with composition `(p * ·) ∘ evalWord`,
  -- which is definitionally `fun w => p * evalWord w` (LHS).
  rw [List.map_map]
  rfl

/-! ### Left-translation solve -/

/-- Solving a left-translation equation: `p * e = q` iff `e = invQ p * q`.
Both directions are pure group algebra (associativity, two-sided inverse,
unit). -/
theorem mul_eq_iff_eq_invQ_mul (n : Nat) [NeZero n] (p e q : Q n) :
    p * e = q ↔ e = Q.invQ p * q := by
  constructor
  · -- (⟹) left-multiply by `invQ p` and cancel `invQ p * p = one`.
    intro h
    calc e
        = Q.one n * e := (one_mul_Q n e).symm
      _ = (Q.invQ p * p) * e := by rw [invQ_mul_Q]
      _ = Q.invQ p * (p * e) := mul_assoc_Q n _ _ _
      _ = Q.invQ p * q := by rw [h]
  · -- (⟸) substitute and cancel `p * invQ p = one`.
    intro h
    calc p * e
        = p * (Q.invQ p * q) := by rw [h]
      _ = (p * Q.invQ p) * q := (mul_assoc_Q n _ _ _).symm
      _ = Q.one n * q := by rw [mul_invQ_Q]
      _ = q := one_mul_Q n q

/-! ### Based distance predicates -/

/-- Based word-distance predicate: `q` is reachable from `p` by a black word of
length `≤ r`. -/
def qDistLeAt (n : Nat) [NeZero n] (p : Q n) (r : Nat) (q : Q n) : Bool :=
  (qEndpointsAt n p r).contains q

/-- **Transport (≤ r).**  The based predicate at `q` equals the root predicate
at the left-translated argument `invQ p * q`. -/
theorem qDistLeAt_transport (n : Nat) [NeZero n] (p : Q n) (r : Nat) (q : Q n) :
    qDistLeAt n p r q = Q.qDistLe n r (Q.invQ p * q) := by
  -- Reduce the `Bool` equality to the iff of the two `= true` conditions.
  rw [Bool.eq_iff_iff]
  unfold qDistLeAt Q.qDistLe
  -- LHS: `q ∈ qEndpointsAt n p r`; RHS: `(invQ p * q) ∈ qEndpointsUpTo n r`.
  rw [List.contains_eq_mem, decide_eq_true_iff,
      List.contains_eq_mem, decide_eq_true_iff,
      qEndpointsAt_eq_map, List.mem_map]
  -- `q ∈ (qEndpointsUpTo n r).map (p * ·) ↔ ∃ e, e ∈ qEndpointsUpTo n r ∧ p*e = q`.
  -- Rewrite `p * e = q` as `e = invQ p * q` under the existential, then collapse.
  constructor
  · rintro ⟨e, he, hpe⟩
    -- `p * e = q` ⇒ `e = invQ p * q`, so the witness *is* `invQ p * q`.
    rw [(mul_eq_iff_eq_invQ_mul n p e q).mp hpe] at he
    exact he
  · intro hq
    -- Provide the witness `e := invQ p * q`; `p * (invQ p * q) = q`.
    exact ⟨Q.invQ p * q, hq, (mul_eq_iff_eq_invQ_mul n p (Q.invQ p * q) q).mpr rfl⟩

/-- Based "distance exactly `r`" predicate (for `r ≥ 1`): reachable from `p` in
`≤ r` but not `≤ r-1`. -/
def qDistEqAt (n : Nat) [NeZero n] (p : Q n) (r : Nat) (q : Q n) : Bool :=
  qDistLeAt n p r q && ! qDistLeAt n p (r - 1) q

/-- **Transport (= r).**  The based "exactly `r`" predicate at `q` equals the
root predicate at the left-translated argument `invQ p * q`. -/
theorem qDistEqAt_transport (n : Nat) [NeZero n] (p : Q n) (r : Nat) (q : Q n) :
    qDistEqAt n p r q = Q.qDistEq n r (Q.invQ p * q) := by
  unfold qDistEqAt Q.qDistEq
  rw [qDistLeAt_transport n p r q, qDistLeAt_transport n p (r - 1) q]

/-! ### Based root-red predicate and candidate enumeration -/

/-- Based root-red predicate at basepoint `p`: `q` is at based word distance
exactly 4 from `p`, and all four of its black neighbours are at based word
distance exactly 3 from `p`.  This is `qRootRedPred` left-translated to `p`. -/
def qRedPredAt (n : Nat) [NeZero n] (p q : Q n) : Bool :=
  qDistEqAt n p 4 q && (qBlackNeighbors q).all (fun r => qDistEqAt n p 3 r)

/-- Based root-red candidate list at basepoint `p`: the length-≤4 based endpoint
list (deduped), filtered to the based distance-4 sphere and then to those whose
four black neighbours are all at based distance exactly 3. -/
def redCandidatesAt (n : Nat) [NeZero n] (p : Q n) : List (Q n) :=
  ((qEndpointsAt n p 4).eraseDups.filter (fun q => qDistEqAt n p 4 q)).filter
    (fun q => (qBlackNeighbors q).all (fun r => qDistEqAt n p 3 r))

/-- Left-translating the four black neighbours of `q` by `invQ p` gives the four
black neighbours of `invQ p * q`.  Pure associativity, entry by entry. -/
theorem qBlackNeighbors_left_translate (n : Nat) [NeZero n] (p q : Q n) :
    (qBlackNeighbors q).map (fun r => Q.invQ p * r)
      = qBlackNeighbors (Q.invQ p * q) := by
  unfold qBlackNeighbors
  -- Both sides are explicit 4-element lists; `List.map` over `[a,b,c,d]` is `rfl`
  -- to `[f a, f b, f c, f d]`.  Each entry reassociates by `mul_assoc_Q`.
  simp only [List.map_cons, List.map_nil]
  rw [(mul_assoc_Q n (Q.invQ p) q (a n)).symm,
      (mul_assoc_Q n (Q.invQ p) q (inv (a n))).symm,
      (mul_assoc_Q n (Q.invQ p) q (c n)).symm,
      (mul_assoc_Q n (Q.invQ p) q (inv (c n))).symm]

/-- **Transport (based root-red).**  The based root-red predicate at `q` equals
the root predicate `qRootRedPred` at the left-translated argument `invQ p * q`. -/
theorem qRedPredAt_transport (n : Nat) [NeZero n] (p q : Q n) :
    qRedPredAt n p q = qRootRedPred n (Q.invQ p * q) := by
  unfold qRedPredAt qRootRedPred
  -- Distance-4 conjunct: directly by the (= r) transport.
  rw [qDistEqAt_transport n p 4 q]
  -- Neighbour `.all` conjunct: rewrite the body pointwise with the (= r)
  -- transport, fold the resulting `map` via `List.all_map`, then identify the
  -- mapped neighbour list with the neighbours of `invQ p * q`.
  congr 1
  -- Step a: rewrite `qDistEqAt n p 3 r` to `qDistEq n 3 (invQ p * r)` under the
  -- binder.  `qBlackNeighbors q` is a literal 4-element list, so unfold and
  -- expand the `.all` into the four conjuncts, applying the transport to each.
  unfold qBlackNeighbors
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    qDistEqAt_transport n p 3]
  -- Goal now (LHS): the four conjuncts with `qDistEq n 3 (invQ p * (q * gen))`.
  -- (RHS): `qBlackNeighbors (invQ p * q)` `.all (qDistEq n 3 ·)`, i.e. the four
  -- conjuncts with `qDistEq n 3 ((invQ p * q) * gen)`.  Reassociate each.
  rw [mul_assoc_Q n (Q.invQ p) q (a n),
      mul_assoc_Q n (Q.invQ p) q (inv (a n)),
      mul_assoc_Q n (Q.invQ p) q (c n),
      mul_assoc_Q n (Q.invQ p) q (inv (c n))]

/-! ### (H) Closing the all-`p` red gate

We assemble the based root-red candidate description.  At an arbitrary
basepoint `p`, the based red candidate set `redCandidatesAt n p` equals the pair
`{p * z n, p * (z n)⁻¹}` for every `n ≥ 5`.  The bridge is the based→root
transport `qRedPredAt_transport`, the root-side gate
`root_red_candidates_nge5_mem`, and the left-translation solve
`mul_eq_iff_eq_invQ_mul`.  Structural in `n`; the only kernel-evaluation cost is
inherited through the `n = 5,6,7` finite certificates / the `n ≥ 8` cover path. -/

/-- **Pair membership from `sameSet`.**  If `sameSet xs [a, b]` holds, then
membership in `xs` is exactly being `a` or `b`.  Generalizes the extraction in
`H.mem_redCandidatesInf_iff_Z` (Transfer.lean).  Does not require `a ≠ b`. -/
theorem mem_of_sameSet_pair {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (a b x : α) (h : sameSet xs [a, b] = true) :
    x ∈ xs ↔ x = a ∨ x = b := by
  -- Unfold `sameSet` and split the three `Bool` conjuncts (keep `h` intact).
  unfold Heisenberg.sameSet at h
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at h
  -- `h.1.2 : xs.eraseDups.all ([a, b].eraseDups.contains ·)`.
  -- `h.2   : [a, b].eraseDups.all (xs.eraseDups.contains ·)`.
  have hfwd := h.1.2
  have hback := h.2
  rw [List.all_eq_true] at hfwd hback
  constructor
  · -- (⟹) membership ⇒ `= a ∨ = b`.
    intro hxmem
    have hxmem' : x ∈ xs.eraseDups := List.mem_eraseDups.mpr hxmem
    have hc := hfwd x hxmem'
    rw [List.contains_eq_mem, decide_eq_true_iff, List.mem_eraseDups,
        List.mem_cons, List.mem_singleton] at hc
    exact hc
  · -- (⟸) `= a ∨ = b` ⇒ membership.  Use the reverse-direction conjunct.
    intro hx
    have hxin : x ∈ ([a, b] : List α).eraseDups := by
      rw [List.mem_eraseDups, List.mem_cons, List.mem_singleton]; exact hx
    have hc := hback x hxin
    rw [List.contains_eq_mem, decide_eq_true_iff, List.mem_eraseDups] at hc
    exact hc

/-- **`n ≥ 5` root-red membership.**  For every `n ≥ 5`, a point of `Q n` is a
root-red candidate iff it is `z n` or `inv (z n)`.  For `n ≥ 8` this is the
structural `root_red_candidates_nge8_mem`; for `n = 5, 6, 7` it is extracted from
the committed finite certificates via `mem_of_sameSet_pair`. -/
theorem root_red_candidates_nge5_mem (n : Nat) [NeZero n] (hn : 5 ≤ n) (r : Q n) :
    r ∈ Q.rootRedCandidates n ↔ r = Q.z n ∨ r = Q.inv (Q.z n) := by
  by_cases h8 : 8 ≤ n
  · exact root_red_candidates_nge8_mem n h8 r
  · have hcases : n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact mem_of_sameSet_pair (rootRedCandidates 5) (z 5) (inv (z 5)) r
        root_red_candidates_Q5
    · exact mem_of_sameSet_pair (rootRedCandidates 6) (z 6) (inv (z 6)) r
        root_red_candidates_Q6
    · exact mem_of_sameSet_pair (rootRedCandidates 7) (z 7) (inv (z 7)) r
        root_red_candidates_Q7

/-- **Root-red membership as the bare predicate.**  Membership in
`rootRedCandidates` is equivalent to `qRootRedPred` alone: the distance-4
conjunct of the predicate already forces membership in the deduped length-≤4
endpoint list, so the endpoint-membership side condition of
`mem_rootRedCandidates_iff` is redundant. -/
theorem mem_rootRedCandidates_iff_pred (n : Nat) [NeZero n] (r : Q n) :
    r ∈ Q.rootRedCandidates n ↔ Q.qRootRedPred n r = true := by
  constructor
  · -- (⟹) drop the endpoint-membership conjunct.
    intro hr
    exact ((mem_rootRedCandidates_iff n r).mp hr).2
  · -- (⟸) recover the endpoint-membership conjunct from the predicate.
    intro hpred
    -- `qRootRedPred n r = qDistEq n 4 r && …`, so `qDistEq n 4 r = true`.
    have hd4 : Q.qDistEq n 4 r = true := by
      unfold Q.qRootRedPred at hpred
      rw [Bool.and_eq_true] at hpred; exact hpred.1
    -- `qDistEq n 4 r = qDistLe n 4 r && ! …`, so `qDistLe n 4 r = true`.
    have hle4 : Q.qDistLe n 4 r = true := by
      unfold Q.qDistEq at hd4
      rw [Bool.and_eq_true] at hd4; exact hd4.1
    -- `qDistLe_iff` ⇒ a length-≤4 word `w` with `evalWord w = r`.
    obtain ⟨w, hw, hwr⟩ := (qDistLe_iff n 4 r).mp hle4
    -- So `r ∈ qEndpointsUpTo n 4` (= map evalWord), hence in its dedup.
    have hmem : r ∈ (Q.qEndpointsUpTo n 4).eraseDups := by
      rw [List.mem_eraseDups]
      unfold Q.qEndpointsUpTo
      rw [List.mem_map]
      exact ⟨w, hw, hwr⟩
    exact (mem_rootRedCandidates_iff n r).mpr ⟨hmem, hpred⟩

/-- **Membership in `redCandidatesAt` as a predicate.**  Based analogue of
`mem_rootRedCandidates_iff`: a point lies in the based red candidate list at `p`
iff it is a based length-≤4 endpoint (modulo dedup) satisfying the based
root-red predicate `qRedPredAt`. -/
theorem mem_redCandidatesAt_iff (n : Nat) [NeZero n] (p q : Q n) :
    q ∈ Q.redCandidatesAt n p ↔
      q ∈ (Q.qEndpointsAt n p 4).eraseDups ∧ Q.qRedPredAt n p q = true := by
  unfold Q.redCandidatesAt Q.qRedPredAt
  rw [List.mem_filter, List.mem_filter, Bool.and_eq_true]
  -- Goal: (q ∈ eraseDups ∧ qDistEqAt … = true) ∧ (all … = true)
  --   ↔  q ∈ eraseDups ∧ (qDistEqAt … = true ∧ all … = true)
  constructor
  · rintro ⟨⟨hmem, hd⟩, hall⟩; exact ⟨hmem, hd, hall⟩
  · rintro ⟨hmem, hd, hall⟩; exact ⟨⟨hmem, hd⟩, hall⟩

/-- **Based red membership as the bare predicate.**  Based analogue of
`mem_rootRedCandidates_iff_pred`: membership in `redCandidatesAt n p` is
equivalent to `qRedPredAt n p` alone; the distance-4 conjunct forces the based
endpoint-membership side condition. -/
theorem mem_redCandidatesAt_iff_pred (n : Nat) [NeZero n] (p q : Q n) :
    q ∈ Q.redCandidatesAt n p ↔ Q.qRedPredAt n p q = true := by
  constructor
  · -- (⟹) drop the endpoint-membership conjunct.
    intro hq
    exact ((mem_redCandidatesAt_iff n p q).mp hq).2
  · -- (⟸) recover the based endpoint-membership conjunct from the predicate.
    intro hpred
    -- `qRedPredAt n p q = qDistEqAt n p 4 q && …`, so `qDistEqAt n p 4 q = true`.
    have hd4 : Q.qDistEqAt n p 4 q = true := by
      unfold Q.qRedPredAt at hpred
      rw [Bool.and_eq_true] at hpred; exact hpred.1
    -- `qDistEqAt n p 4 q = qDistLeAt n p 4 q && ! …`, so `qDistLeAt n p 4 q = true`.
    have hle4 : Q.qDistLeAt n p 4 q = true := by
      unfold Q.qDistEqAt at hd4
      rw [Bool.and_eq_true] at hd4; exact hd4.1
    -- `qDistLeAt n p 4 q = (qEndpointsAt n p 4).contains q`, so `q ∈ qEndpointsAt n p 4`.
    have hmem : q ∈ (Q.qEndpointsAt n p 4).eraseDups := by
      rw [List.mem_eraseDups]
      have : q ∈ Q.qEndpointsAt n p 4 := by
        unfold Q.qDistLeAt at hle4
        rw [List.contains_eq_mem, decide_eq_true_iff] at hle4
        exact hle4
      exact this
    exact (mem_redCandidatesAt_iff n p q).mpr ⟨hmem, hpred⟩

/-- **All-`p` root-red gate.**  For every `n ≥ 5` and any basepoint `p`, the
based red candidate set at `p` equals the pair `{p * z n, p * (z n)⁻¹}`.  Proof
chain: based-membership ↔ based predicate ↔[transport] root predicate at
`invQ p * q` ↔ root membership at `invQ p * q` ↔[`n ≥ 5` gate] `invQ p * q ∈
{z n, inv (z n)}` ↔[left-translation solve] `q ∈ {p * z n, p * inv (z n)}`. -/
theorem redCandidatesAt_iff (n : Nat) [NeZero n] (hn : 5 ≤ n) (p q : Q n) :
    q ∈ Q.redCandidatesAt n p ↔ q = p * Q.z n ∨ q = p * Q.inv (Q.z n) := by
  -- Step 1–4: reduce based membership to a disjunction about `invQ p * q`.
  rw [mem_redCandidatesAt_iff_pred n p q, qRedPredAt_transport n p q,
      ← mem_rootRedCandidates_iff_pred n (Q.invQ p * q),
      root_red_candidates_nge5_mem n hn (Q.invQ p * q)]
  -- Goal now: `invQ p * q = z n ∨ invQ p * q = inv (z n)`
  --         ↔ `q = p * z n ∨ q = p * inv (z n)`.
  -- Per-disjunct: `invQ p * q = g ↔ q = p * g` for `g ∈ {z n, inv (z n)}`, using
  -- `mul_eq_iff_eq_invQ_mul n p g q : p * g = q ↔ g = invQ p * q` and eq-comm.
  have key : ∀ g : Q n, (Q.invQ p * q = g) ↔ (q = p * g) := by
    intro g
    rw [eq_comm (a := q) (b := p * g), mul_eq_iff_eq_invQ_mul n p g q, eq_comm]
  rw [key (Q.z n), key (Q.inv (Q.z n))]

end Q

end Heisenberg
