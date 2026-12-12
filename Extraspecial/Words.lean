import Extraspecial.EdgeTransitive

/-!
# Extraspecial.Words — word metric on the rank-`k` black graph (Prop-based)

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` and `k`
(no kernel-evaluation tactic, no `native_decide`).

A *black word* is a list of directed black generators (`Step k`).  Evaluating a
word folds the corresponding `evalStep` elements of `X k n`.  The word metric is
expressed as a `Prop`: `distLe k n p r q` says `q` is reachable from `p` by a
black word of length `≤ r`, i.e. `q = p · evalWord w` for some `w` with
`w.length ≤ r`.  `distEq k n p r q` pins the distance to exactly `r`.  The red
predicate `redPred` records "distance exactly 4 from `p`, with all `4k` directed
black neighbours at distance exactly 3".

No finite word lists are enumerated here; everything is an existential over
`Word k`.
-/

namespace Extraspecial

/-- A black word: a list of directed black generators. -/
abbrev Word (k : Nat) := List (Step k)

/-- Evaluate a black word to its element of `X k n` (left-to-right product). -/
def evalWord (k n : Nat) [NeZero n] : Word k → X k n
  | [] => 1
  | s :: ss => evalStep s * evalWord k n ss

@[simp] theorem evalWord_nil (k n) [NeZero n] : evalWord k n ([] : Word k) = 1 := rfl

@[simp] theorem evalWord_cons (k n) [NeZero n] (s) (ss) :
    evalWord k n (s :: ss) = evalStep s * evalWord k n ss := rfl

/-- Evaluation is multiplicative under concatenation. -/
theorem evalWord_append (k n) [NeZero n] (w1 w2 : Word k) :
    evalWord k n (w1 ++ w2) = evalWord k n w1 * evalWord k n w2 := by
  induction w1 with
  | nil => rw [List.nil_append, evalWord_nil, one_mul_X]
  | cons s ss ih =>
    rw [List.cons_append, evalWord_cons, evalWord_cons, ih, ← mul_assoc_X]

/-! ### The word metric, expressed as a `Prop` -/

/-- `q` is reachable from `p` by a black word of length ≤ r. -/
def distLe (k n : Nat) [NeZero n] (p : X k n) (r : Nat) (q : X k n) : Prop :=
  ∃ w : Word k, w.length ≤ r ∧ q = p * evalWord k n w

/-- Constructor: a witnessing word of length ≤ r gives `distLe`. -/
theorem distLe_of_eq_mul_evalWord (k n) [NeZero n] {p q : X k n} {w : Word k} {r : Nat}
    (hlen : w.length ≤ r) (hq : q = p * evalWord k n w) : distLe k n p r q :=
  ⟨w, hlen, hq⟩

/-- Reflexivity: every point is at distance ≤ r from itself (empty word). -/
theorem distLe_refl (k n) [NeZero n] (p) (r) : distLe k n p r p :=
  ⟨[], Nat.zero_le r, (mul_one_X k n p).symm⟩

/-- Distance ≤ 0 holds iff the points coincide. -/
theorem distLe_zero (k n) [NeZero n] (p q : X k n) : distLe k n p 0 q ↔ q = p := by
  constructor
  · rintro ⟨w, hlen, hq⟩
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hw
    rw [evalWord_nil, mul_one_X] at hq
    exact hq
  · intro hq
    exact ⟨[], Nat.zero_le 0, by rw [evalWord_nil, mul_one_X]; exact hq⟩

/-- Monotonicity in the radius. -/
theorem distLe_mono (k n) [NeZero n] {p q : X k n} {r r' : Nat}
    (hr : r ≤ r') (h : distLe k n p r q) : distLe k n p r' q := by
  obtain ⟨w, hlen, hq⟩ := h
  exact ⟨w, Nat.le_trans hlen hr, hq⟩

/-- Append one directed generator: distance grows by at most one. -/
theorem distLe_step (k n) [NeZero n] {p q : X k n} {r : Nat}
    (h : distLe k n p r q) (s : Step k) :
    distLe k n p (r + 1) (q * evalStep s) := by
  obtain ⟨w, hlen, rfl⟩ := h
  refine ⟨w ++ [s], ?_, ?_⟩
  · rw [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [evalWord_append, evalWord_cons, evalWord_nil, mul_one_X, ← mul_assoc_X]

/-! ### Exact distance and the red predicate -/

/-- `q` is at distance exactly `r` from `p`. -/
def distEq (k n : Nat) [NeZero n] (p : X k n) (r : Nat) (q : X k n) : Prop :=
  distLe k n p r q ∧ ¬ distLe k n p (r - 1) q

/-- Red predicate: distance exactly 4, and all `4k` directed black neighbours at
distance exactly 3. -/
def redPred (k n : Nat) [NeZero n] (p q : X k n) : Prop :=
  distEq k n p 4 q ∧ ∀ s : Step k, distEq k n p 3 (q * evalStep s)

end Extraspecial
