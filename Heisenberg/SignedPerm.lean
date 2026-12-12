/-
# Heisenberg.SignedPerm — the 8-element signed-permutation type acting on the torus

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` (no
kernel-evaluation tactic).

The discrete torus `Torus n = Fin n × Fin n` carries a natural action of the
8-element signed-permutation group (the symmetry group of the square): the two
coordinate negations together with the coordinate swap.  This file ships the
scaffold only:

  * the inductive `SignedPerm` with its 8 constructors,
  * modular negation `finNeg` on `Fin n`,
  * the torus action `SignedPerm.act`,
  * the basic facts that `finNeg` fixes `0`, that `torusOrigin = (0, 0)`,
    and that every signed permutation fixes the origin.

Adjacency preservation, the classification of a rooted `torusMap` as one of
these 8 maps, and reconstruction are handled elsewhere.
-/

import Heisenberg.EdgeTransitive

namespace Heisenberg

namespace Q

variable {n : Nat}

/-- The 8-element signed-permutation group of the square: the two coordinate
negations and the coordinate swap, and their products. -/
inductive SignedPerm
  | id | negI | negJ | negBoth | swap | swapNegI | swapNegJ | swapNegBoth
deriving DecidableEq, Repr

/-- Modular negation on `Fin n`: `x ↦ (n - x) mod n`. -/
def finNeg (n : Nat) [NeZero n] (x : Fin n) : Fin n :=
  ⟨(n - x.val) % n, Nat.mod_lt _ (pos_of_neZero n)⟩

/-- The torus action of a signed permutation on `(i, j) = (v.1, v.2)`. -/
def SignedPerm.act (n : Nat) [NeZero n] : SignedPerm → Torus n → Torus n
  | SignedPerm.id,          v => v
  | SignedPerm.negI,        v => (finNeg n v.1, v.2)
  | SignedPerm.negJ,        v => (v.1, finNeg n v.2)
  | SignedPerm.negBoth,     v => (finNeg n v.1, finNeg n v.2)
  | SignedPerm.swap,        v => (v.2, v.1)
  | SignedPerm.swapNegI,    v => (finNeg n v.2, v.1)
  | SignedPerm.swapNegJ,    v => (v.2, finNeg n v.1)
  | SignedPerm.swapNegBoth, v => (finNeg n v.2, finNeg n v.1)

/-- `finNeg` fixes `0`: `(n - 0) mod n = n mod n = 0`. -/
theorem finNeg_zero (n : Nat) [NeZero n] : finNeg n 0 = 0 := by
  apply Fin.ext
  show (n - (0 : Fin n).val) % n = (0 : Fin n).val
  rw [Fin.val_zero, Nat.sub_zero, Nat.mod_self]

/-- The torus origin is the zero point `(0, 0)`: `torusOrigin n = proj (Q.one n)
= ((Q.one n).i, (Q.one n).j) = (0, 0)`. -/
theorem torusOrigin_eq_zero (n : Nat) [NeZero n] : torusOrigin n = (0, 0) := rfl

/-- **Every signed permutation fixes the torus origin.**  After rewriting the
origin to `(0, 0)`, each image is `(0, 0)` since `finNeg n 0 = 0` and the
surviving components are `0`. -/
theorem SignedPerm.act_origin (n : Nat) [NeZero n] (σ : SignedPerm) :
    SignedPerm.act n σ (torusOrigin n) = torusOrigin n := by
  rw [torusOrigin_eq_zero]
  cases σ <;> simp [SignedPerm.act, finNeg_zero]

/-! ### The four torus directions and the local action of `torusMap`

The neighbours of the origin are the four unit steps `E, W, N, S`.  A rooted
automorphism's descent permutes these four directions; this is the local
ingredient for the eventual classification of `torusMap` as a signed
permutation. -/

/-- East: the unit step `(+1, 0)` from the origin. -/
def torusE (n : Nat) [NeZero n] : Torus n := (finSucc n 0, 0)

/-- West: the unit step `(-1, 0)` from the origin. -/
def torusW (n : Nat) [NeZero n] : Torus n := (finPred n 0, 0)

/-- North: the unit step `(0, +1)` from the origin. -/
def torusN (n : Nat) [NeZero n] : Torus n := (0, finSucc n 0)

/-- South: the unit step `(0, -1)` from the origin. -/
def torusS (n : Nat) [NeZero n] : Torus n := (0, finPred n 0)

/-- **The neighbours of the origin are exactly the four directions.**  After
rewriting the origin to `(0, 0)`, the definition of `torusAdj` is the same
disjunction as `v = torusE ∨ v = torusW ∨ v = torusN ∨ v = torusS`, since
`(0, 0).1` and `(0, 0).2` reduce to `0`. -/
theorem torusAdj_origin_iff (n : Nat) [NeZero n] (v : Torus n) :
    torusAdj n (torusOrigin n) v ↔
      v = torusE n ∨ v = torusW n ∨ v = torusN n ∨ v = torusS n := by
  rw [torusOrigin_eq_zero]
  unfold torusAdj torusE torusW torusN torusS
  exact Iff.rfl

/-- **`torusMap φ` is injective (`n ≥ 5`).**  Apply the left inverse
`torusMap (BlackAut.inv φ)` to both sides of the hypothesis; `torusMap_inv_left`
cancels each side. -/
theorem torusMap_injective (n : Nat) [NeZero n] (hn : 5 ≤ n) (φ : BlackAut n)
    {u v : Torus n} (h : torusMap n φ u = torusMap n φ v) : u = v := by
  have h2 := congrArg (torusMap n (BlackAut.inv φ)) h
  rw [torusMap_inv_left n hn φ, torusMap_inv_left n hn φ] at h2
  exact h2

/-- **The image of an origin-neighbour under a rooted descent is one of the four
directions (`n ≥ 5`).**  `torusMap_torusAdj` carries the edge through `φ`,
`torusMap_rooted` fixes the source at the origin, and `torusAdj_origin_iff`
identifies the target as one of `E, W, N, S`. -/
theorem torusMap_origin_neighbor (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (hroot : IsRooted φ) {v : Torus n}
    (h : torusAdj n (torusOrigin n) v) :
    torusMap n φ v = torusE n ∨ torusMap n φ v = torusW n ∨
    torusMap n φ v = torusN n ∨ torusMap n φ v = torusS n := by
  have h1 := torusMap_torusAdj n hn φ h
  rw [torusMap_rooted n hn φ hroot] at h1
  exact (torusAdj_origin_iff n (torusMap n φ v)).1 h1

/-- **`torusMap φ` preserves and reflects adjacency (`n ≥ 5`).**  The reverse
direction is the plain forward lemma `torusMap_torusAdj`.  For the forward
direction, applying `torusMap_torusAdj` for `BlackAut.inv φ` to the hypothesis
and cancelling both outer `torusMap (BlackAut.inv φ) ∘ torusMap φ` round-trips
via `torusMap_inv_left` recovers `torusAdj n u v`. -/
theorem torusMap_torusAdj_iff (n : Nat) [NeZero n] (hn : 5 ≤ n) (φ : BlackAut n)
    {u v : Torus n} :
    torusAdj n (torusMap n φ u) (torusMap n φ v) ↔ torusAdj n u v := by
  constructor
  · intro h
    have h2 := torusMap_torusAdj n hn (BlackAut.inv φ) h
    rw [torusMap_inv_left n hn φ, torusMap_inv_left n hn φ] at h2
    exact h2
  · exact torusMap_torusAdj n hn φ

/-- Two torus points have an *off-origin common neighbour* when some vertex `w`,
distinct from the origin, is adjacent to both. -/
def offOriginCommonNeighbor (n : Nat) [NeZero n] (u v : Torus n) : Prop :=
  ∃ w : Torus n, w ≠ torusOrigin n ∧ torusAdj n u w ∧ torusAdj n v w

/-- **A rooted descent preserves and reflects "has an off-origin common
neighbour" (`n ≥ 5`).**  `torusMap φ` is a bijection with inverse
`torusMap (BlackAut.inv φ)` (`torusMap_inv_left`/`torusMap_inv_right`,
`torusMap_injective`), it preserves adjacency both ways
(`torusMap_torusAdj_iff`), and it fixes the origin (`torusMap_rooted`); so a
common neighbour distinct from the origin transports to one. -/
theorem torusMap_offOriginCommonNeighbor_iff (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (hroot : IsRooted φ) {u v : Torus n} :
    offOriginCommonNeighbor n (torusMap n φ u) (torusMap n φ v) ↔
      offOriginCommonNeighbor n u v := by
  constructor
  · rintro ⟨w', hw', ha1, ha2⟩
    refine ⟨torusMap n (BlackAut.inv φ) w', ?_, ?_, ?_⟩
    · intro heq
      apply hw'
      have : torusMap n φ (torusMap n (BlackAut.inv φ) w') = torusMap n φ (torusOrigin n) := by
        rw [heq]
      rw [torusMap_inv_right n hn φ, torusMap_rooted n hn φ hroot] at this
      exact this
    · have hb : torusAdj n (torusMap n φ u) (torusMap n φ (torusMap n (BlackAut.inv φ) w')) := by
        rw [torusMap_inv_right n hn φ]; exact ha1
      exact (torusMap_torusAdj_iff n hn φ).1 hb
    · have hb : torusAdj n (torusMap n φ v) (torusMap n φ (torusMap n (BlackAut.inv φ) w')) := by
        rw [torusMap_inv_right n hn φ]; exact ha2
      exact (torusMap_torusAdj_iff n hn φ).1 hb
  · rintro ⟨w, hw, ha1, ha2⟩
    refine ⟨torusMap n φ w, ?_, ?_, ?_⟩
    · intro heq
      apply hw
      apply torusMap_injective n hn φ
      rw [heq, torusMap_rooted n hn φ hroot]
    · exact torusMap_torusAdj n hn φ ha1
    · exact torusMap_torusAdj n hn φ ha2

/-! ### Value helpers for the origin's successor / predecessor (`n ≥ 5`)

For `n ≥ 5`, the cyclic successor of the origin's first coordinate has value `1`
and the cyclic predecessor has value `n - 1`; both are nonzero.  These feed the
"off-origin common neighbour" pair lemmas below: each off-axis corner has at
least one coordinate equal to `finSucc n 0` or `finPred n 0`, which the
nonvanishing facts show is `≠ (0 : Fin n)`. -/

/-- **`(finSucc n 0).val = 1` (`n ≥ 5`).**  `((0 : Fin n).val + 1) % n =
(0 + 1) % n = 1 % n = 1` by `Fin.val_zero` and `Nat.mod_eq_of_lt (1 < n)`. -/
theorem finSucc_zero_val (n : Nat) [NeZero n] (hn : 5 ≤ n) : (finSucc n 0).val = 1 := by
  show ((0 : Fin n).val + 1) % n = 1
  rw [Fin.val_zero]
  exact Nat.mod_eq_of_lt (by omega : 0 + 1 < n)

/-- **`(finPred n 0).val = n - 1` (`n ≥ 5`).**  `((0 : Fin n).val + n - 1) % n =
(0 + n - 1) % n = (n - 1) % n = n - 1` by `Fin.val_zero` and
`Nat.mod_eq_of_lt (n - 1 < n)`. -/
theorem finPred_zero_val (n : Nat) [NeZero n] (hn : 5 ≤ n) : (finPred n 0).val = n - 1 := by
  show ((0 : Fin n).val + n - 1) % n = n - 1
  rw [Fin.val_zero, Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega : n - 1 < n)

/-- **`finSucc n 0 ≠ (0 : Fin n)` (`n ≥ 5`).**  Taking `.val` of the supposed
equality gives `1 = 0` (`finSucc_zero_val`, `Fin.val_zero`), absurd. -/
theorem finSucc_zero_ne_zero (n : Nat) [NeZero n] (hn : 5 ≤ n) : finSucc n 0 ≠ (0 : Fin n) := by
  intro h
  have hv := congrArg Fin.val h
  rw [finSucc_zero_val n hn, Fin.val_zero] at hv
  omega

/-- **`finPred n 0 ≠ (0 : Fin n)` (`n ≥ 5`).**  Taking `.val` of the supposed
equality gives `n - 1 = 0` (`finPred_zero_val`, `Fin.val_zero`), i.e. `n ≤ 1`,
contradicting `5 ≤ n`. -/
theorem finPred_zero_ne_zero (n : Nat) [NeZero n] (hn : 5 ≤ n) : finPred n 0 ≠ (0 : Fin n) := by
  intro h
  have hv := congrArg Fin.val h
  rw [finPred_zero_val n hn, Fin.val_zero] at hv
  omega

/-! ### The four perpendicular pairs share an off-origin common neighbour

The four "perpendicular" pairs of directions — `E`&`N`, `E`&`S`, `W`&`N`,
`W`&`S` — each have a common neighbour distinct from the origin: the off-axis
corner.  For example `E = (finSucc 0, 0)` and `N = (0, finSucc 0)` are both
adjacent to the corner `(finSucc 0, finSucc 0)`, which is `≠ origin` because its
first coordinate `finSucc n 0 ≠ 0`.  (The two *opposite* pairs `E`&`W` and
`N`&`S` have no off-origin common neighbour; that is the next packet.) -/

/-- **`E` and `N` share an off-origin common neighbour (`n ≥ 5`).**  Witness: the
corner `(finSucc n 0, finSucc n 0)`.  It is `≠ origin` (first coordinate
`finSucc n 0 ≠ 0`); from `E = (finSucc 0, 0)` it is the `(u.1, finSucc u.2)`
step (3rd disjunct); from `N = (0, finSucc 0)` it is the `(finSucc u.1, u.2)`
step (1st disjunct). -/
theorem offOriginCommonNeighbor_E_N (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    offOriginCommonNeighbor n (torusE n) (torusN n) := by
  refine ⟨(finSucc n 0, finSucc n 0), ?_, ?_, ?_⟩
  · rw [torusOrigin_eq_zero]
    intro heq
    exact finSucc_zero_ne_zero n hn (congrArg Prod.fst heq)
  · show torusAdj n (torusE n) (finSucc n 0, finSucc n 0)
    unfold torusAdj torusE
    exact Or.inr (Or.inr (Or.inl rfl))
  · show torusAdj n (torusN n) (finSucc n 0, finSucc n 0)
    unfold torusAdj torusN
    exact Or.inl rfl

/-- **`E` and `S` share an off-origin common neighbour (`n ≥ 5`).**  Witness: the
corner `(finSucc n 0, finPred n 0)`.  It is `≠ origin` (first coordinate
`finSucc n 0 ≠ 0`); from `E = (finSucc 0, 0)` it is the `(u.1, finPred u.2)`
step (4th disjunct); from `S = (0, finPred 0)` it is the `(finSucc u.1, u.2)`
step (1st disjunct). -/
theorem offOriginCommonNeighbor_E_S (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    offOriginCommonNeighbor n (torusE n) (torusS n) := by
  refine ⟨(finSucc n 0, finPred n 0), ?_, ?_, ?_⟩
  · rw [torusOrigin_eq_zero]
    intro heq
    exact finSucc_zero_ne_zero n hn (congrArg Prod.fst heq)
  · show torusAdj n (torusE n) (finSucc n 0, finPred n 0)
    unfold torusAdj torusE
    exact Or.inr (Or.inr (Or.inr rfl))
  · show torusAdj n (torusS n) (finSucc n 0, finPred n 0)
    unfold torusAdj torusS
    exact Or.inl rfl

/-- **`W` and `N` share an off-origin common neighbour (`n ≥ 5`).**  Witness: the
corner `(finPred n 0, finSucc n 0)`.  It is `≠ origin` (first coordinate
`finPred n 0 ≠ 0`); from `W = (finPred 0, 0)` it is the `(u.1, finSucc u.2)`
step (3rd disjunct); from `N = (0, finSucc 0)` it is the `(finPred u.1, u.2)`
step (2nd disjunct). -/
theorem offOriginCommonNeighbor_W_N (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    offOriginCommonNeighbor n (torusW n) (torusN n) := by
  refine ⟨(finPred n 0, finSucc n 0), ?_, ?_, ?_⟩
  · rw [torusOrigin_eq_zero]
    intro heq
    exact finPred_zero_ne_zero n hn (congrArg Prod.fst heq)
  · show torusAdj n (torusW n) (finPred n 0, finSucc n 0)
    unfold torusAdj torusW
    exact Or.inr (Or.inr (Or.inl rfl))
  · show torusAdj n (torusN n) (finPred n 0, finSucc n 0)
    unfold torusAdj torusN
    exact Or.inr (Or.inl rfl)

/-- **`W` and `S` share an off-origin common neighbour (`n ≥ 5`).**  Witness: the
corner `(finPred n 0, finPred n 0)`.  It is `≠ origin` (first coordinate
`finPred n 0 ≠ 0`); from `W = (finPred 0, 0)` it is the `(u.1, finPred u.2)`
step (4th disjunct); from `S = (0, finPred 0)` it is the `(finPred u.1, u.2)`
step (2nd disjunct). -/
theorem offOriginCommonNeighbor_W_S (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    offOriginCommonNeighbor n (torusW n) (torusS n) := by
  refine ⟨(finPred n 0, finPred n 0), ?_, ?_, ?_⟩
  · rw [torusOrigin_eq_zero]
    intro heq
    exact finPred_zero_ne_zero n hn (congrArg Prod.fst heq)
  · show torusAdj n (torusW n) (finPred n 0, finPred n 0)
    unfold torusAdj torusW
    exact Or.inr (Or.inr (Or.inr rfl))
  · show torusAdj n (torusS n) (finPred n 0, finPred n 0)
    unfold torusAdj torusS
    exact Or.inr (Or.inl rfl)

/-! ### Second-step value helpers for the origin's successor / predecessor (`n ≥ 5`)

Iterating the cyclic successor / predecessor twice from the origin's first
coordinate gives values `2` and `n - 2`, and the mixed second steps return to
`0`.  These feed the "opposite pair has no off-origin common neighbour" lemmas:
the only place a common neighbour of `E`&`W` (or `N`&`S`) can sit is the origin,
because every other matching of the four adjacency disjuncts forces an
impossible coordinate equation (e.g. `2 = n - 2`, i.e. `n = 4`). -/

/-- **`(finSucc n (finSucc n 0)).val = 2` (`n ≥ 5`).**  The inner step has value
`1` (`finSucc_zero_val`), so the outer value is `(1 + 1) % n = 2 % n = 2` by
`Nat.mod_eq_of_lt (2 < n)`. -/
theorem finSucc_finSucc_zero_val (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    (finSucc n (finSucc n 0)).val = 2 := by
  show ((finSucc n 0).val + 1) % n = 2
  rw [finSucc_zero_val n hn]
  exact Nat.mod_eq_of_lt (by omega : 1 + 1 < n)

/-- **`finPred n (finSucc n 0) = (0 : Fin n)` (`n ≥ 5`).**  The inner step has
value `1`, so the predecessor value is `(1 + n - 1) % n = n % n = 0` by
`Nat.mod_self`; conclude with `Fin.ext` against `(0 : Fin n).val = 0`. -/
theorem finPred_finSucc_zero (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    finPred n (finSucc n 0) = (0 : Fin n) := by
  apply Fin.ext
  show ((finSucc n 0).val + n - 1) % n = (0 : Fin n).val
  rw [finSucc_zero_val n hn, Fin.val_zero]
  have h1 : 1 + n - 1 = n := by omega
  rw [h1, Nat.mod_self]

/-- **`finSucc n (finPred n 0) = (0 : Fin n)` (`n ≥ 5`).**  The inner step has
value `n - 1`, so the successor value is `((n - 1) + 1) % n = n % n = 0` by
`Nat.mod_self`; conclude with `Fin.ext` against `(0 : Fin n).val = 0`. -/
theorem finSucc_finPred_zero (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    finSucc n (finPred n 0) = (0 : Fin n) := by
  apply Fin.ext
  show ((finPred n 0).val + 1) % n = (0 : Fin n).val
  rw [finPred_zero_val n hn, Fin.val_zero]
  have h1 : n - 1 + 1 = n := by omega
  rw [h1, Nat.mod_self]

/-- **`(finPred n (finPred n 0)).val = n - 2` (`n ≥ 5`).**  The inner step has
value `n - 1`, so the predecessor value is `((n - 1) + n - 1) % n`.  For `n ≥ 2`
this equals `(n + (n - 2)) % n = (n - 2) % n` (`Nat.add_mod_left`) `= n - 2`
(`Nat.mod_eq_of_lt (n - 2 < n)`). -/
theorem finPred_finPred_zero_val (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    (finPred n (finPred n 0)).val = n - 2 := by
  show ((finPred n 0).val + n - 1) % n = n - 2
  rw [finPred_zero_val n hn]
  have h1 : n - 1 + n - 1 = n + (n - 2) := by omega
  rw [h1, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega : n - 2 < n)

/-! ### The two opposite pairs have no off-origin common neighbour (`n ≥ 5`)

The opposite pairs `E`&`W` and `N`&`S` share exactly one neighbour, the origin.
Concretely, any common neighbour `w` of `E` and `W` must be the origin: matching
the four `torusAdj` disjuncts of `E` against those of `W` gives sixteen cases;
fifteen force an impossible coordinate equation (the relevant first- or
second-coordinate `.val`s differ, e.g. `2 = n - 2 ⇒ n = 4`, ruled out by
`5 ≤ n`), and the one surviving match places `w` at `(0, 0)`. -/

-- The case-splitting simp set below is the union over all sixteen disjunct
-- matches; different members fire in different cases, so the per-elaboration
-- unused-arg linter mis-flags members that are needed elsewhere (removing any
-- breaks the build with an `omega` failure).
set_option linter.unusedSimpArgs false in
/-- **Any common neighbour of `E` and `W` is the origin (`n ≥ 5`).**  Unfolding
`torusAdj` at both hypotheses exposes a four-way disjunction on each; the sixteen
combinations are decided coordinatewise.  In every case both witnesses for `w`
are rewritten to concrete `(Fin n × Fin n)` pairs and equated; taking `.val` of a
clashing coordinate and applying the value helpers
(`finSucc_zero_val`, `finPred_zero_val`, `finSucc_finSucc_zero_val`,
`finPred_finPred_zero_val`, `Fin.val_zero`) lets `omega` discharge the fifteen
impossible matches.  The surviving match has `w = (finPred n (finSucc n 0), 0)
= (0, 0) = torusOrigin n` via `finPred_finSucc_zero`. -/
theorem commonNeighbor_EW_eq_origin (n : Nat) [NeZero n] (hn : 5 ≤ n) {w : Torus n}
    (hE : torusAdj n (torusE n) w) (hW : torusAdj n (torusW n) w) :
    w = torusOrigin n := by
  simp only [torusAdj, torusE, torusW] at hE hW
  rw [torusOrigin_eq_zero]
  rcases hE with hE | hE | hE | hE <;> rcases hW with hW | hW | hW | hW <;>
    subst hE <;>
    first
      | -- the surviving origin case: w = (finPred n (finSucc n 0), 0) = (0, 0)
        (rw [finPred_finSucc_zero n hn])
      | -- the fifteen impossible cases: a coordinate `.val` clash
        (rw [Prod.mk.injEq] at hW
         obtain ⟨hf, hs⟩ := hW
         first
           | (have := congrArg Fin.val hf
              simp only [finPred_finSucc_zero n hn, finSucc_finPred_zero n hn,
                finSucc_finSucc_zero_val n hn, finPred_finPred_zero_val n hn,
                finSucc_zero_val n hn, finPred_zero_val n hn, Fin.val_zero] at this
              omega)
           | (have := congrArg Fin.val hs
              simp only [finPred_finSucc_zero n hn, finSucc_finPred_zero n hn,
                finSucc_finSucc_zero_val n hn, finPred_finPred_zero_val n hn,
                finSucc_zero_val n hn, finPred_zero_val n hn, Fin.val_zero] at this
              omega))

-- Unused-arg linter disabled for the same reason as `commonNeighbor_EW_eq_origin`.
set_option linter.unusedSimpArgs false in
/-- **Any common neighbour of `N` and `S` is the origin (`n ≥ 5`).**  Mirror of
`commonNeighbor_EW_eq_origin` with the cyclic step on the *second* coordinate:
`N = (0, finSucc n 0)`, `S = (0, finPred n 0)`.  The same sixteen-case
coordinatewise analysis applies; the surviving match places `w` at
`(0, finPred n (finSucc n 0)) = (0, 0) = torusOrigin n`. -/
theorem commonNeighbor_NS_eq_origin (n : Nat) [NeZero n] (hn : 5 ≤ n) {w : Torus n}
    (hN : torusAdj n (torusN n) w) (hS : torusAdj n (torusS n) w) :
    w = torusOrigin n := by
  simp only [torusAdj, torusN, torusS] at hN hS
  rw [torusOrigin_eq_zero]
  rcases hN with hN | hN | hN | hN <;> rcases hS with hS | hS | hS | hS <;>
    subst hN <;>
    first
      | -- the surviving origin case: w = (0, finPred n (finSucc n 0)) = (0, 0)
        (rw [finPred_finSucc_zero n hn])
      | -- the fifteen impossible cases: a coordinate `.val` clash
        (rw [Prod.mk.injEq] at hS
         obtain ⟨hf, hs⟩ := hS
         first
           | (have := congrArg Fin.val hf
              simp only [finPred_finSucc_zero n hn, finSucc_finPred_zero n hn,
                finSucc_finSucc_zero_val n hn, finPred_finPred_zero_val n hn,
                finSucc_zero_val n hn, finPred_zero_val n hn, Fin.val_zero] at this
              omega)
           | (have := congrArg Fin.val hs
              simp only [finPred_finSucc_zero n hn, finSucc_finPred_zero n hn,
                finSucc_finSucc_zero_val n hn, finPred_finPred_zero_val n hn,
                finSucc_zero_val n hn, finPred_zero_val n hn, Fin.val_zero] at this
              omega))

/-- **`E` and `W` have no off-origin common neighbour (`n ≥ 5`).**  Any common
neighbour is the origin (`commonNeighbor_EW_eq_origin`), contradicting the
off-origin requirement. -/
theorem not_offOriginCommonNeighbor_E_W (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    ¬ offOriginCommonNeighbor n (torusE n) (torusW n) := by
  rintro ⟨w, hw, hE, hW⟩
  exact hw (commonNeighbor_EW_eq_origin n hn hE hW)

/-- **`N` and `S` have no off-origin common neighbour (`n ≥ 5`).**  Any common
neighbour is the origin (`commonNeighbor_NS_eq_origin`), contradicting the
off-origin requirement. -/
theorem not_offOriginCommonNeighbor_N_S (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    ¬ offOriginCommonNeighbor n (torusN n) (torusS n) := by
  rintro ⟨w, hw, hN, hS⟩
  exact hw (commonNeighbor_NS_eq_origin n hn hN hS)

/-! ### Opposite-pair classification of origin neighbours and its transport

Among the four origin neighbours `E, W, N, S`, a pair `(u, v)` has **no**
off-origin common neighbour exactly when it is an *opposite* pair (`E`&`W` or
`N`&`S`); the other (perpendicular) pairs share an off-axis corner.  Combined
with the transport lemma `torusMap_offOriginCommonNeighbor_iff`, this shows that
a rooted descent sends each opposite pair to an opposite pair — the combinatorial
core of the eventual signed-permutation classification. -/

/-- The four *opposite* (antipodal) ordered pairs among the origin neighbours:
`E`&`W` or `N`&`S`, in either order. -/
def oppositeOriginPair (n : Nat) [NeZero n] (u v : Torus n) : Prop :=
  (u = torusE n ∧ v = torusW n) ∨ (u = torusW n ∧ v = torusE n) ∨
  (u = torusN n ∧ v = torusS n) ∨ (u = torusS n ∧ v = torusN n)

/-- **`offOriginCommonNeighbor` is symmetric.**  A witness `w` adjacent to both
`u` and `v` is, after swapping the two adjacency conjuncts, a witness for the
swapped pair. -/
theorem offOriginCommonNeighbor_symm (n : Nat) [NeZero n] {u v : Torus n}
    (h : offOriginCommonNeighbor n u v) : offOriginCommonNeighbor n v u := by
  obtain ⟨w, hw, h1, h2⟩ := h
  exact ⟨w, hw, h2, h1⟩

/-- **`torusE n ≠ torusW n` (`n ≥ 5`).**  Their first coordinates are
`finSucc n 0` and `finPred n 0`; taking `.val` of a supposed equality gives
`1 = n - 1` (`finSucc_zero_val`, `finPred_zero_val`), impossible for `5 ≤ n`. -/
theorem torusE_ne_torusW (n : Nat) [NeZero n] (hn : 5 ≤ n) : torusE n ≠ torusW n := by
  intro h
  have hv := congrArg (fun p => (Prod.fst p).val) h
  simp only [torusE, torusW] at hv
  rw [finSucc_zero_val n hn, finPred_zero_val n hn] at hv
  omega

/-- **`torusN n ≠ torusS n` (`n ≥ 5`).**  Their second coordinates are
`finSucc n 0` and `finPred n 0`; taking `.val` of a supposed equality gives
`1 = n - 1` (`finSucc_zero_val`, `finPred_zero_val`), impossible for `5 ≤ n`. -/
theorem torusN_ne_torusS (n : Nat) [NeZero n] (hn : 5 ≤ n) : torusN n ≠ torusS n := by
  intro h
  have hv := congrArg (fun p => (Prod.snd p).val) h
  simp only [torusN, torusS] at hv
  rw [finSucc_zero_val n hn, finPred_zero_val n hn] at hv
  omega

/-- **Two distinct origin neighbours with no off-origin common neighbour form an
opposite pair (`n ≥ 5`).**  Splitting both `u` and `v` over `{E, W, N, S}` gives
sixteen cases: the four diagonal ones contradict `u ≠ v`; the eight perpendicular
ones contradict `hno` via the four `offOriginCommonNeighbor_*` lemmas (and their
symmetric versions); the remaining four are exactly the opposite pairs. -/
theorem noCommon_origin_neighbors_opposite (n : Nat) [NeZero n] (hn : 5 ≤ n) {u v : Torus n}
    (hu : u = torusE n ∨ u = torusW n ∨ u = torusN n ∨ u = torusS n)
    (hv : v = torusE n ∨ v = torusW n ∨ v = torusN n ∨ v = torusS n)
    (hne : u ≠ v) (hno : ¬ offOriginCommonNeighbor n u v) :
    oppositeOriginPair n u v := by
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl hne
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      | exact absurd (offOriginCommonNeighbor_E_N n hn) hno
      | exact absurd (offOriginCommonNeighbor_E_S n hn) hno
      | exact absurd (offOriginCommonNeighbor_W_N n hn) hno
      | exact absurd (offOriginCommonNeighbor_W_S n hn) hno
      | exact absurd (offOriginCommonNeighbor_symm n (offOriginCommonNeighbor_E_N n hn)) hno
      | exact absurd (offOriginCommonNeighbor_symm n (offOriginCommonNeighbor_E_S n hn)) hno
      | exact absurd (offOriginCommonNeighbor_symm n (offOriginCommonNeighbor_W_N n hn)) hno
      | exact absurd (offOriginCommonNeighbor_symm n (offOriginCommonNeighbor_W_S n hn)) hno

/-- **A rooted descent sends the `E`&`W` pair to an opposite pair (`n ≥ 5`).**
The images of `E` and `W` are origin neighbours (`torusMap_origin_neighbor`),
distinct (`torusMap_injective`, `torusE_ne_torusW`), and have no off-origin common
neighbour (transport `not_offOriginCommonNeighbor_E_W` through
`torusMap_offOriginCommonNeighbor_iff`); so they form an opposite pair by
`noCommon_origin_neighbors_opposite`. -/
theorem torusMap_EW_opposite (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (hroot : IsRooted φ) :
    oppositeOriginPair n (torusMap n φ (torusE n)) (torusMap n φ (torusW n)) := by
  have hEadj : torusAdj n (torusOrigin n) (torusE n) := (torusAdj_origin_iff n _).mpr (Or.inl rfl)
  have hWadj : torusAdj n (torusOrigin n) (torusW n) :=
    (torusAdj_origin_iff n _).mpr (Or.inr (Or.inl rfl))
  have hE := torusMap_origin_neighbor n hn φ hroot hEadj
  have hW := torusMap_origin_neighbor n hn φ hroot hWadj
  have hne : torusMap n φ (torusE n) ≠ torusMap n φ (torusW n) := by
    intro h; exact torusE_ne_torusW n hn (torusMap_injective n hn φ h)
  have hno : ¬ offOriginCommonNeighbor n (torusMap n φ (torusE n)) (torusMap n φ (torusW n)) := by
    intro hc
    exact not_offOriginCommonNeighbor_E_W n hn
      ((torusMap_offOriginCommonNeighbor_iff n hn φ hroot).mp hc)
  exact noCommon_origin_neighbors_opposite n hn hE hW hne hno

/-- **A rooted descent sends the `N`&`S` pair to an opposite pair (`n ≥ 5`).**
Mirror of `torusMap_EW_opposite` on the second coordinate, using
`torusN_ne_torusS` and `not_offOriginCommonNeighbor_N_S`. -/
theorem torusMap_NS_opposite (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (hroot : IsRooted φ) :
    oppositeOriginPair n (torusMap n φ (torusN n)) (torusMap n φ (torusS n)) := by
  have hNadj : torusAdj n (torusOrigin n) (torusN n) :=
    (torusAdj_origin_iff n _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hSadj : torusAdj n (torusOrigin n) (torusS n) :=
    (torusAdj_origin_iff n _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hN := torusMap_origin_neighbor n hn φ hroot hNadj
  have hS := torusMap_origin_neighbor n hn φ hroot hSadj
  have hne : torusMap n φ (torusN n) ≠ torusMap n φ (torusS n) := by
    intro h; exact torusN_ne_torusS n hn (torusMap_injective n hn φ h)
  have hno : ¬ offOriginCommonNeighbor n (torusMap n φ (torusN n)) (torusMap n φ (torusS n)) := by
    intro hc
    exact not_offOriginCommonNeighbor_N_S n hn
      ((torusMap_offOriginCommonNeighbor_iff n hn φ hroot).mp hc)
  exact noCommon_origin_neighbors_opposite n hn hN hS hne hno

/-! ### Reconstructing a signed permutation from the images of `E` and `N`

For `n ≥ 5`, a rooted descent sends the perpendicular pair `E`&`N` to a
perpendicular pair, and the eight ordered perpendicular images are realised by
the eight signed permutations.  Below: the inequality `E ≠ N`, the values of
`finNeg` on the two unit steps, the eight `act`-image facts for `E` and `N`, and
finally the existence statement that picks out the matching `σ`. -/

/-- **`torusE n ≠ torusN n` (`n ≥ 5`).**  Their first coordinates are
`finSucc n 0` and `0`; `congrArg Prod.fst` of a supposed equality gives
`finSucc n 0 = 0`, contradicting `finSucc_zero_ne_zero`. -/
theorem torusE_ne_torusN (n : Nat) [NeZero n] (hn : 5 ≤ n) : torusE n ≠ torusN n := by
  intro h
  exact finSucc_zero_ne_zero n hn (congrArg Prod.fst h)

/-- **`finNeg n (finSucc n 0) = finPred n 0` (`n ≥ 5`).**  Both sides have value
`n - 1`: the left is `(n - 1) % n = n - 1` (`finSucc_zero_val`,
`Nat.mod_eq_of_lt`), the right is `finPred_zero_val`. -/
theorem finNeg_finSucc_zero (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    finNeg n (finSucc n 0) = finPred n 0 := by
  apply Fin.ext
  show (n - (finSucc n 0).val) % n = (finPred n 0).val
  rw [finSucc_zero_val n hn, finPred_zero_val n hn]
  exact Nat.mod_eq_of_lt (by omega : n - 1 < n)

/-- **`finNeg n (finPred n 0) = finSucc n 0` (`n ≥ 5`).**  Both sides have value
`1`: the left is `(n - (n - 1)) % n = 1 % n = 1` (`finPred_zero_val`,
`Nat.mod_eq_of_lt`), the right is `finSucc_zero_val`. -/
theorem finNeg_finPred_zero (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    finNeg n (finPred n 0) = finSucc n 0 := by
  apply Fin.ext
  show (n - (finPred n 0).val) % n = (finSucc n 0).val
  rw [finPred_zero_val n hn, finSucc_zero_val n hn]
  have h1 : n - (n - 1) = 1 := by omega
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega : 1 < n)

/-! #### The eight `act`-images of `E` and `N`

Each is a one-line `simp` over `SignedPerm.act` and the direction definitions,
closing the resulting product equality with `finNeg_finSucc_zero`,
`finNeg_finPred_zero`, and `finNeg_zero`. -/

theorem act_id_torusE (n : Nat) [NeZero n] :
    SignedPerm.act n SignedPerm.id (torusE n) = torusE n := rfl

theorem act_id_torusN (n : Nat) [NeZero n] :
    SignedPerm.act n SignedPerm.id (torusN n) = torusN n := rfl

theorem act_negI_torusE (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    SignedPerm.act n SignedPerm.negI (torusE n) = torusW n := by
  simp [SignedPerm.act, torusE, torusW, finNeg_finSucc_zero n hn]

theorem act_negI_torusN (n : Nat) [NeZero n] :
    SignedPerm.act n SignedPerm.negI (torusN n) = torusN n := by
  simp [SignedPerm.act, torusN, finNeg_zero]

theorem act_negJ_torusE (n : Nat) [NeZero n] :
    SignedPerm.act n SignedPerm.negJ (torusE n) = torusE n := by
  simp [SignedPerm.act, torusE, finNeg_zero]

theorem act_negJ_torusN (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    SignedPerm.act n SignedPerm.negJ (torusN n) = torusS n := by
  simp [SignedPerm.act, torusN, torusS, finNeg_finSucc_zero n hn]

theorem act_negBoth_torusE (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    SignedPerm.act n SignedPerm.negBoth (torusE n) = torusW n := by
  simp [SignedPerm.act, torusE, torusW, finNeg_finSucc_zero n hn, finNeg_zero]

theorem act_negBoth_torusN (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    SignedPerm.act n SignedPerm.negBoth (torusN n) = torusS n := by
  simp [SignedPerm.act, torusN, torusS, finNeg_finSucc_zero n hn, finNeg_zero]

theorem act_swap_torusE (n : Nat) [NeZero n] :
    SignedPerm.act n SignedPerm.swap (torusE n) = torusN n := rfl

theorem act_swap_torusN (n : Nat) [NeZero n] :
    SignedPerm.act n SignedPerm.swap (torusN n) = torusE n := rfl

theorem act_swapNegI_torusE (n : Nat) [NeZero n] :
    SignedPerm.act n SignedPerm.swapNegI (torusE n) = torusN n := by
  simp [SignedPerm.act, torusE, torusN, finNeg_zero]

theorem act_swapNegI_torusN (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    SignedPerm.act n SignedPerm.swapNegI (torusN n) = torusW n := by
  simp [SignedPerm.act, torusN, torusW, finNeg_finSucc_zero n hn]

theorem act_swapNegJ_torusE (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    SignedPerm.act n SignedPerm.swapNegJ (torusE n) = torusS n := by
  simp [SignedPerm.act, torusE, torusS, finNeg_finSucc_zero n hn]

theorem act_swapNegJ_torusN (n : Nat) [NeZero n] :
    SignedPerm.act n SignedPerm.swapNegJ (torusN n) = torusE n := by
  simp [SignedPerm.act, torusN, torusE, finNeg_zero]

theorem act_swapNegBoth_torusE (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    SignedPerm.act n SignedPerm.swapNegBoth (torusE n) = torusS n := by
  simp [SignedPerm.act, torusE, torusS, finNeg_finSucc_zero n hn, finNeg_zero]

theorem act_swapNegBoth_torusN (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    SignedPerm.act n SignedPerm.swapNegBoth (torusN n) = torusW n := by
  simp [SignedPerm.act, torusN, torusW, finNeg_finSucc_zero n hn, finNeg_zero]

/-- **Extract a signed permutation from the images of `E` and `N` (`n ≥ 5`).**
The images of `E` and `N` are each one of the four directions
(`torusMap_origin_neighbor`) and share an off-origin common neighbour
(`offOriginCommonNeighbor_E_N` transported by
`torusMap_offOriginCommonNeighbor_iff`).  Splitting both over `{E, W, N, S}`
gives sixteen cases: the four equal-direction cases contradict `E ≠ N` via
injectivity; the four opposite-ordered cases contradict the common-neighbour
fact (`not_offOriginCommonNeighbor_E_W`/`_N_S`, with `_symm` for reversed
order); the eight perpendicular cases each supply the matching signed
permutation from the verified table, its `act`-images on `E` and `N` closing
the two goals. -/
theorem exists_signedPerm_matching_EN (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (hroot : IsRooted φ) :
    ∃ σ : SignedPerm,
      SignedPerm.act n σ (torusE n) = torusMap n φ (torusE n) ∧
      SignedPerm.act n σ (torusN n) = torusMap n φ (torusN n) := by
  have hEadj : torusAdj n (torusOrigin n) (torusE n) := (torusAdj_origin_iff n _).mpr (Or.inl rfl)
  have hNadj : torusAdj n (torusOrigin n) (torusN n) :=
    (torusAdj_origin_iff n _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hu := torusMap_origin_neighbor n hn φ hroot hEadj
  have hv := torusMap_origin_neighbor n hn φ hroot hNadj
  have hcommon : offOriginCommonNeighbor n (torusMap n φ (torusE n)) (torusMap n φ (torusN n)) :=
    (torusMap_offOriginCommonNeighbor_iff n hn φ hroot).mpr (offOriginCommonNeighbor_E_N n hn)
  -- Sixteen ordered cases `(φE-dir, φN-dir)`.  In each goal `hu : torusMap φ E =
  -- <dir1>` and `hv : torusMap φ N = <dir2>`; `first` tries every closing
  -- alternative and the one matching the actual `(dir1, dir2)` succeeds:
  --  • the four equal-direction cases: `hu.trans hv.symm` only typechecks when
  --    `dir1 = dir2`, giving `torusE n = torusN n`, refuted by `torusE_ne_torusN`;
  --  • the four opposite-ordered cases: rewriting `hcommon` to
  --    `offOriginCommonNeighbor n dir1 dir2` only matches the negated
  --    `not_offOriginCommonNeighbor_E_W`/`_N_S` (with `_symm`) when the pair is
  --    that opposite pair;
  --  • the eight perpendicular cases: the matching `σ`'s `act`-images close the
  --    two `rw`-reduced goals; for any other `σ` the `act`-image `exact` fails and
  --    `first` advances.
  rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;>
    first
      | exact absurd (torusMap_injective n hn φ (hu.trans hv.symm)) (torusE_ne_torusN n hn)
      | (rw [hu, hv] at hcommon
         exact absurd hcommon (not_offOriginCommonNeighbor_E_W n hn))
      | (rw [hu, hv] at hcommon
         exact absurd (offOriginCommonNeighbor_symm n hcommon)
           (not_offOriginCommonNeighbor_E_W n hn))
      | (rw [hu, hv] at hcommon
         exact absurd hcommon (not_offOriginCommonNeighbor_N_S n hn))
      | (rw [hu, hv] at hcommon
         exact absurd (offOriginCommonNeighbor_symm n hcommon)
           (not_offOriginCommonNeighbor_N_S n hn))
      | exact ⟨SignedPerm.id, by rw [hu]; exact act_id_torusE n,
          by rw [hv]; exact act_id_torusN n⟩
      | exact ⟨SignedPerm.negJ, by rw [hu]; exact act_negJ_torusE n,
          by rw [hv]; exact act_negJ_torusN n hn⟩
      | exact ⟨SignedPerm.negI, by rw [hu]; exact act_negI_torusE n hn,
          by rw [hv]; exact act_negI_torusN n⟩
      | exact ⟨SignedPerm.negBoth, by rw [hu]; exact act_negBoth_torusE n hn,
          by rw [hv]; exact act_negBoth_torusN n hn⟩
      | exact ⟨SignedPerm.swap, by rw [hu]; exact act_swap_torusE n,
          by rw [hv]; exact act_swap_torusN n⟩
      | exact ⟨SignedPerm.swapNegI, by rw [hu]; exact act_swapNegI_torusE n,
          by rw [hv]; exact act_swapNegI_torusN n hn⟩
      | exact ⟨SignedPerm.swapNegJ, by rw [hu]; exact act_swapNegJ_torusE n hn,
          by rw [hv]; exact act_swapNegJ_torusN n⟩
      | exact ⟨SignedPerm.swapNegBoth, by rw [hu]; exact act_swapNegBoth_torusE n hn,
          by rw [hv]; exact act_swapNegBoth_torusN n hn⟩

/-! ### The inverse signed permutation and modular-negation interaction lemmas

The eight signed permutations form a group; `SignedPerm.inv` is its inversion
table.  Six elements are involutions (each its own inverse); only the swap-then-
single-negation pair `swapNegI`/`swapNegJ` swaps under inversion.  The three
`finNeg` lemmas below are the modular-arithmetic backbone for verifying that
`SignedPerm.act` of `inv σ` undoes `act` of `σ`: negation is an involution, and
it conjugates the cyclic successor into the cyclic predecessor and vice versa. -/

/-- **The inverse of a signed permutation** (group inversion table).  Six of the
eight elements are self-inverse; `swapNegI` and `swapNegJ` are mutual inverses. -/
def SignedPerm.inv : SignedPerm → SignedPerm
  | SignedPerm.id          => SignedPerm.id
  | SignedPerm.negI        => SignedPerm.negI
  | SignedPerm.negJ        => SignedPerm.negJ
  | SignedPerm.negBoth     => SignedPerm.negBoth
  | SignedPerm.swap        => SignedPerm.swap
  | SignedPerm.swapNegI    => SignedPerm.swapNegJ
  | SignedPerm.swapNegJ    => SignedPerm.swapNegI
  | SignedPerm.swapNegBoth => SignedPerm.swapNegBoth

/-- **`finNeg` is an involution: `-(-x) = x` mod `n`.**  Working on `.val`, the
goal is `(n - ((n - x.val) % n)) % n = x.val`.  Split on `x.val`: when `x.val =
0` both `% n` collapse to `0` via `Nat.mod_self`; when `x.val > 0` the inner
`(n - x.val) % n = n - x.val` (`Nat.mod_eq_of_lt`), then `n - (n - x.val) =
x.val` (`omega`) and `x.val % n = x.val` (`Nat.mod_eq_of_lt`). -/
theorem finNeg_involutive (n : Nat) [NeZero n] (x : Fin n) :
    finNeg n (finNeg n x) = x := by
  apply Fin.ext
  show (n - ((n - x.val) % n)) % n = x.val
  have hlt := x.isLt
  rcases Nat.eq_zero_or_pos x.val with hx | hx
  · -- x.val = 0
    rw [hx, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · -- x.val > 0
    rw [Nat.mod_eq_of_lt (by omega : n - x.val < n)]
    have h1 : n - (n - x.val) = x.val := by omega
    rw [h1, Nat.mod_eq_of_lt hlt]

/-- **`finNeg` carries cyclic successor to cyclic predecessor:
`-(x + 1) ≡ (-x) - 1` mod `n`.**  On `.val` the goal is
`(n - ((x.val + 1) % n)) % n = (((n - x.val) % n) + n - 1) % n`.  Case-split:

* `x.val + 1 < n` ⇒ `(x.val + 1) % n = x.val + 1`; sub-split on `x.val`:
  * `x.val = 0` ⇒ RHS inner `(n - 0) % n = 0`, and `0 + n - 1 = n - (0 + 1)`
    (`omega`) equates the two `% n`;
  * `x.val > 0` ⇒ inner `(n - x.val) % n = n - x.val`, then
    `n - x.val + n - 1 = n + (n - (x.val + 1))` (`omega`) and `Nat.add_mod_left`
    drop the extra `n`, leaving `Nat.mod_eq_of_lt` on each side.
* `x.val + 1 = n` ⇒ LHS `(n - 0) % n = 0`; RHS has `n - x.val = 1`, and
  `(1 % n + n - 1) % n = 0` (sub-split `n = 1` by `decide`, else `1 % n = 1` and
  `1 + n - 1 = n` give `n % n = 0`). -/
theorem finNeg_finSucc (n : Nat) [NeZero n] (x : Fin n) :
    finNeg n (finSucc n x) = finPred n (finNeg n x) := by
  apply Fin.ext
  show (n - ((x.val + 1) % n)) % n = (((n - x.val) % n) + n - 1) % n
  have hlt := x.isLt
  rcases Nat.lt_or_ge (x.val + 1) n with hsucc | hsucc
  · -- x.val + 1 < n
    rw [Nat.mod_eq_of_lt hsucc]
    rcases Nat.eq_zero_or_pos x.val with hx | hx
    · -- x.val = 0 : (n - x.val) % n = n % n = 0
      rw [hx, Nat.sub_zero, Nat.mod_self]
      have h1 : (0 : Nat) + n - 1 = n - (0 + 1) := by omega
      rw [h1]
    · -- x.val > 0
      rw [Nat.mod_eq_of_lt (by omega : n - x.val < n)]
      have h1 : n - x.val + n - 1 = n + (n - (x.val + 1)) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n - (x.val + 1) < n)]
  · -- x.val + 1 ≥ n, with x.val < n forces x.val + 1 = n, i.e. x.val = n - 1
    have heq : x.val + 1 = n := by omega
    rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    -- goal: 0 = (((n - x.val) % n) + n - 1) % n ; here n - x.val = 1
    have hnx : n - x.val = 1 := by omega
    rw [hnx]
    -- goal: 0 = ((1 % n) + n - 1) % n ; split on n = 1 vs n ≥ 2
    rcases Nat.lt_or_ge n 2 with hn1 | hn2
    · -- n = 1 (NeZero gives n ≥ 1, so n = 1)
      have hn1' : n = 1 := by have := pos_of_neZero n; omega
      rw [hn1']
    · -- n ≥ 2 : 1 % n = 1, then (1 + n - 1) % n = n % n = 0
      rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hsum : 1 + n - 1 = n := by omega
      rw [hsum, Nat.mod_self]

/-- **`finNeg` carries cyclic predecessor to cyclic successor:
`-(x - 1) ≡ (-x) + 1` mod `n`.**  On `.val` the goal is
`(n - ((x.val + n - 1) % n)) % n = (((n - x.val) % n) + 1) % n`.  Case-split:

* `x.val = 0` ⇒ `finPred` wraps: `(0 + n - 1) % n = (n - 1) % n = n - 1`
  (`Nat.mod_eq_of_lt`); LHS `(n - (n - 1)) % n = 1 % n` with `n - (n - 1) = 1`
  (`omega`); RHS inner `(n - 0) % n = 0` so RHS `= (0 + 1) % n`.
* `x.val > 0` ⇒ `x.val + n - 1 = n + (x.val - 1)` (`omega`), `Nat.add_mod_left`
  then `Nat.mod_eq_of_lt` reduce the predecessor to `x.val - 1`; inner
  `(n - x.val) % n = n - x.val`; finally `n - (x.val - 1) = n - x.val + 1`
  (`omega`) equates the two `% n`. -/
theorem finNeg_finPred (n : Nat) [NeZero n] (x : Fin n) :
    finNeg n (finPred n x) = finSucc n (finNeg n x) := by
  apply Fin.ext
  show (n - ((x.val + n - 1) % n)) % n = (((n - x.val) % n) + 1) % n
  have hlt := x.isLt
  rcases Nat.eq_zero_or_pos x.val with hx | hx
  · -- x.val = 0 : finPred wraps
    rw [hx, Nat.sub_zero, Nat.mod_self]
    have hpred : (0 : Nat) + n - 1 = n - 1 := by omega
    rw [hpred, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    -- goal: (n - (n - 1)) % n = (0 + 1) % n
    have h1 : n - (n - 1) = 1 := by omega
    rw [h1, Nat.zero_add]
  · -- x.val > 0 : (x.val + n - 1) % n = x.val - 1
    have h1 : x.val + n - 1 = n + (x.val - 1) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : x.val - 1 < n)]
    -- goal: (n - (x.val - 1)) % n = (((n - x.val) % n) + 1) % n
    rw [Nat.mod_eq_of_lt (by omega : n - x.val < n)]
    -- goal: (n - (x.val - 1)) % n = (n - x.val + 1) % n
    have h2 : n - (x.val - 1) = n - x.val + 1 := by omega
    rw [h2]

/-! ### `SignedPerm.act` is invertible and preserves torus adjacency

Three structural facts about the torus action, uniform over `n` (no kernel
evaluation).  The first two say that `act (inv σ)` is a two-sided inverse of
`act σ`; the third says that `act σ` carries an adjacency in one of the four
cardinal directions to an adjacency in some cardinal direction (a signed axis
permutation of the four unit steps). -/

/-- **`act (inv σ)` is a left inverse of `act σ`.**  Case-split on `σ`; each of
the eight branches reduces by `simp [act, inv]` with `finNeg_involutive` cancelling
the doubled negations, and the swap branches matching `(v.2, v.1) ↦ (v.1, v.2)`. -/
theorem SignedPerm.act_inv_left (n : Nat) [NeZero n] (σ : SignedPerm) (v : Torus n) :
    SignedPerm.act n (SignedPerm.inv σ) (SignedPerm.act n σ v) = v := by
  cases σ <;> simp [SignedPerm.act, SignedPerm.inv, finNeg_involutive]

/-- **`act (inv σ)` is a right inverse of `act σ`.**  Mirror of
`SignedPerm.act_inv_left`; same case-split and `simp` set. -/
theorem SignedPerm.act_inv_right (n : Nat) [NeZero n] (σ : SignedPerm) (v : Torus n) :
    SignedPerm.act n σ (SignedPerm.act n (SignedPerm.inv σ) v) = v := by
  cases σ <;> simp [SignedPerm.act, SignedPerm.inv, finNeg_involutive]

/-- **`act σ` preserves torus adjacency.**  The 8 signed permutations × 4
adjacency directions give 32 cases.  After substituting the witnessed step and
unfolding `act`/`torusAdj`, `simp only` pushes `finNeg` through `finSucc`/`finPred`
(sign flips reverse succ↔pred, swaps move an `i`-step to a `j`-step) and splits the
product equalities via `Prod.mk.injEq`; each goal is then a four-way disjunction in
which exactly one disjunct is reflexively true, closed by the final `simp`. -/
theorem SignedPerm.act_torusAdj (n : Nat) [NeZero n] (σ : SignedPerm) {u v : Torus n}
    (h : torusAdj n u v) :
    torusAdj n (SignedPerm.act n σ u) (SignedPerm.act n σ v) := by
  cases σ <;> rcases h with h | h | h | h <;> subst h <;>
    simp only [SignedPerm.act, torusAdj, finNeg_finSucc, finNeg_finPred, Prod.mk.injEq] <;>
    simp

end Q

end Heisenberg
