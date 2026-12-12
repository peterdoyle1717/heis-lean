import Extraspecial.Words

/-!
# Extraspecial.MetricAut — black-graph automorphisms preserve the word metric and red predicate

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` and `k`
(no kernel-evaluation tactic, no `native_decide`).

This is the rank-`k`, `Prop`-based analogue of the `Bool`-predicate transport
results in `Heisenberg/Aut.lean` (`maps_word_endpoint`, `maps_qDistLeAt`,
`maps_qDistEqAt_iff`, `mem_qBlackNeighbors_image_iff`, `maps_qRedPredAt_iff`).

A black-graph automorphism `φ : BlackAut k n` carries a black word path
`p → p · evalWord w` to another black path of the *same length* starting at
`φ p` (`maps_word_endpoint`).  This transports the bounded word-distance
predicate `distLe` in both directions (`maps_distLe`, `maps_distLe_iff`), hence
the exact-distance predicate `distEq` (`maps_distEq_iff`).  Combined with the
image-neighbour description (`neighbor_image_iff`), the red predicate `redPred`
transports as an iff (`maps_redPred_iff`).

The reverse direction of each iff is obtained by applying the forward lemma to
the inverse automorphism `BlackAut.inv k n φ` (whose `toFun` is `φ.invFun`,
definitionally) and cancelling `φ.invFun ∘ φ.toFun` via `φ.left_inv`.  In
particular `maps_redPred_iff` is built from a standalone forward lemma
`maps_redPred_forward` plus the inverse, so the iff is not used in its own proof.
-/

namespace Extraspecial

/-! ### Automorphisms carry word endpoints to word endpoints (same length) -/

/-- A black-graph automorphism `φ` maps a black path `p → p · evalWord w` to
another black path of the *same length* `w.length` starting at `φ p`: there is a
word `v` of equal length with `φ (p · evalWord w) = φ p · evalWord v`.  Induction
on `w`, generalizing `p`; each single step `p' → p' · evalStep s` is black, so its
`φ`-image is black and hence equals `φ p' · evalStep t` for some step `t`, which
prepends to the word built for the tail. -/
theorem BlackAut.maps_word_endpoint (k n : Nat) [NeZero n] (φ : BlackAut k n) (p : X k n)
    (w : Word k) :
    ∃ v : Word k, v.length = w.length ∧
      φ.toFun (p * evalWord k n w) = φ.toFun p * evalWord k n v := by
  induction w generalizing p with
  | nil =>
      refine ⟨[], rfl, ?_⟩
      rw [evalWord_nil, mul_one_X k n p, mul_one_X k n (φ.toFun p)]
  | cons s ss ih =>
      -- The single step `p → p * evalStep s` is black, so its `φ`-image is black.
      have hedge : blackAdjP k n p (p * evalStep s) := ⟨s, rfl⟩
      have hedge' : blackAdjP k n (φ.toFun p) (φ.toFun (p * evalStep s)) :=
        (φ.map_black p (p * evalStep s)).mp hedge
      obtain ⟨t, ht⟩ := hedge'
      -- ht : φ (p * evalStep s) = φ p * evalStep t
      obtain ⟨v', hlen', hv'⟩ := ih (p * evalStep s)
      refine ⟨t :: v', ?_, ?_⟩
      · rw [List.length_cons, List.length_cons, hlen']
      · -- p * evalWord (s :: ss) = (p * evalStep s) * evalWord ss
        have hassoc : p * evalWord k n (s :: ss) = (p * evalStep s) * evalWord k n ss := by
          rw [evalWord_cons, ← mul_assoc_X]
        rw [hassoc, hv', ht, evalWord_cons, mul_assoc_X]

/-! ### Automorphisms preserve the bounded word-distance predicate -/

/-- **Automorphisms preserve bounded word-distance (≤ r).**  If `q` is reachable
from `p` by a black word of length ≤ r, then `φ q` is reachable from `φ p` by a
black word of the same length (via `maps_word_endpoint`). -/
theorem BlackAut.maps_distLe (k n : Nat) [NeZero n] (φ : BlackAut k n) {p q : X k n} {r : Nat}
    (h : distLe k n p r q) : distLe k n (φ.toFun p) r (φ.toFun q) := by
  obtain ⟨w, hlen, rfl⟩ := h
  obtain ⟨v, hvlen, hv⟩ := φ.maps_word_endpoint k n p w
  exact ⟨v, hvlen ▸ hlen, hv⟩

/-- Distance preservation as an **iff**: the forward direction is `maps_distLe`;
the reverse direction applies `maps_distLe` to the inverse automorphism
`BlackAut.inv k n φ` (whose `toFun` is `φ.invFun`) and cancels
`φ.invFun ∘ φ.toFun` via `φ.left_inv`. -/
theorem BlackAut.maps_distLe_iff (k n : Nat) [NeZero n] (φ : BlackAut k n) {p q : X k n}
    {r : Nat} :
    distLe k n p r q ↔ distLe k n (φ.toFun p) r (φ.toFun q) := by
  constructor
  · exact φ.maps_distLe k n
  · intro h
    have hinv := (BlackAut.inv k n φ).maps_distLe k n h
    rw [show (BlackAut.inv k n φ).toFun = φ.invFun from rfl, φ.left_inv, φ.left_inv] at hinv
    exact hinv

/-! ### Automorphisms preserve the exact-distance predicate -/

/-- **Automorphisms preserve exact word-distance (= r).**  Both bounded-distance
conjuncts (`≤ r` and `≤ r-1`) transport along `φ` by `maps_distLe_iff`. -/
theorem BlackAut.maps_distEq_iff (k n : Nat) [NeZero n] (φ : BlackAut k n) {p q : X k n}
    {r : Nat} :
    distEq k n p r q ↔ distEq k n (φ.toFun p) r (φ.toFun q) := by
  unfold distEq
  rw [φ.maps_distLe_iff k n (r := r), φ.maps_distLe_iff k n (r := r - 1)]

/-! ### Automorphisms carry neighbours to image neighbours -/

/-- An element `r'` is a black neighbour of `φ q` iff it is the `φ`-image of some
black neighbour `m` of `q`.  Forward: `φ.invFun r'` is a black neighbour of `q`
(by `map_black` after `right_inv`), and `r' = φ (φ.invFun r')`.  Reverse:
`map_black` carries a neighbour of `q` to a neighbour of `φ q`. -/
theorem BlackAut.neighbor_image_iff (k n : Nat) [NeZero n] (φ : BlackAut k n) (q r' : X k n) :
    blackAdjP k n (φ.toFun q) r' ↔ ∃ m, blackAdjP k n q m ∧ r' = φ.toFun m := by
  constructor
  · intro h
    refine ⟨φ.invFun r', ?_, (φ.right_inv r').symm⟩
    have hb := (φ.map_black q (φ.invFun r')).mpr
    rw [φ.right_inv] at hb
    exact hb h
  · rintro ⟨m, hm, rfl⟩
    exact (φ.map_black q m).mp hm

/-! ### Automorphisms preserve the red predicate -/

/-- **Forward red-predicate transport.**  If `redPred p q` holds then so does
`redPred (φ p) (φ q)`.  The distance-4 gate transports by `maps_distEq_iff`; each
directed neighbour `φ q · evalStep t` of `φ q` is the `φ`-image of a neighbour
`q · evalStep s` of `q` (via `neighbor_image_iff`), whose distance-3 gate `hnbr s`
pushes forward by `maps_distEq_iff`. -/
theorem BlackAut.maps_redPred_forward (k n : Nat) [NeZero n] (φ : BlackAut k n) {p q : X k n}
    (h : redPred k n p q) : redPred k n (φ.toFun p) (φ.toFun q) := by
  obtain ⟨h4, hnbr⟩ := h
  refine ⟨(φ.maps_distEq_iff k n).mp h4, ?_⟩
  intro t
  have hadj : blackAdjP k n (φ.toFun q) (φ.toFun q * evalStep t) := ⟨t, rfl⟩
  obtain ⟨m, ⟨s, hm⟩, hmeq⟩ := (φ.neighbor_image_iff k n q (φ.toFun q * evalStep t)).mp hadj
  -- hm : m = q * evalStep s ; hmeq : φ q * evalStep t = φ.toFun m
  rw [hmeq, hm]
  exact (φ.maps_distEq_iff k n).mp (hnbr s)

/-- **Automorphisms preserve the red predicate (iff).**  Forward is
`maps_redPred_forward`; the reverse applies the forward lemma to the inverse
automorphism `BlackAut.inv k n φ` (whose `toFun` is `φ.invFun`) and cancels
`φ.invFun ∘ φ.toFun` via `φ.left_inv` — so the iff is not used in its own proof. -/
theorem BlackAut.maps_redPred_iff (k n : Nat) [NeZero n] (φ : BlackAut k n) {p q : X k n} :
    redPred k n p q ↔ redPred k n (φ.toFun p) (φ.toFun q) := by
  constructor
  · exact φ.maps_redPred_forward k n
  · intro h
    have hinv := (BlackAut.inv k n φ).maps_redPred_forward k n h
    rw [show (BlackAut.inv k n φ).toFun = φ.invFun from rfl, φ.left_inv, φ.left_inv] at hinv
    exact hinv
