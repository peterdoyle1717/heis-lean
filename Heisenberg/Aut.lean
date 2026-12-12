import Heisenberg.Torus

/-!
# Black-graph automorphisms

This file introduces the bundled type of *black-graph automorphisms* `BlackAut n`:
a bijection of `Q n` together with a two-sided inverse and the requirement that it
preserves the black adjacency relation `blackAdjP` in both directions.

We record the basic API: the `CoeFun` instance making `φ x` mean `φ.toFun x`, the
`IsRooted` predicate (fixes the identity `Q.one n`), injectivity / surjectivity
derived from the two inverse laws, and the identity automorphism together with its
rootedness.

This is the structural layer only.  Signed permutations, red-adjacency preservation,
and the torus descent are handled in later files.
-/

namespace Heisenberg

namespace Q

variable {n : Nat}

/-- A **black-graph automorphism** of `Q n`: a self-map `toFun` of `Q n` with a
two-sided inverse `invFun` that preserves black adjacency `blackAdjP` in both
directions. -/
structure BlackAut (n : Nat) [NeZero n] where
  toFun  : Q n → Q n
  invFun : Q n → Q n
  left_inv  : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_black : ∀ {p q : Q n}, blackAdjP n p q ↔ blackAdjP n (toFun p) (toFun q)

/-- Apply a `BlackAut` directly: `φ x` means `φ.toFun x`. -/
instance (n : Nat) [NeZero n] : CoeFun (BlackAut n) (fun _ => Q n → Q n) :=
  ⟨BlackAut.toFun⟩

/-- A black-graph automorphism is **rooted** when it fixes the identity `Q.one n`. -/
def IsRooted [NeZero n] (φ : BlackAut n) : Prop :=
  φ.toFun (Q.one n) = Q.one n

/-- A `BlackAut` is injective: its left inverse `invFun` reconstructs the argument. -/
theorem BlackAut.injective [NeZero n] (φ : BlackAut n) {x y : Q n}
    (h : φ.toFun x = φ.toFun y) : x = y :=
  calc x = φ.invFun (φ.toFun x) := (φ.left_inv x).symm
    _ = φ.invFun (φ.toFun y) := by rw [h]
    _ = y := φ.left_inv y

/-- A `BlackAut` is surjective: `invFun y` is a preimage of `y`. -/
theorem BlackAut.surjective [NeZero n] (φ : BlackAut n) (y : Q n) :
    ∃ x, φ.toFun x = y :=
  ⟨φ.invFun y, φ.right_inv y⟩

/-- The **identity** black-graph automorphism. -/
def idAut (n : Nat) [NeZero n] : BlackAut n where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_black := Iff.rfl

/-- The identity automorphism is rooted: it fixes `Q.one n`. -/
theorem idAut_rooted (n : Nat) [NeZero n] : IsRooted (idAut n) := rfl

/-! ### Black adjacency via single steps and neighbour lists

These connect the Prop-valued adjacency `blackAdjP` with the word-step
evaluator `Q.evalStep` and the neighbour list `Q.qBlackNeighbors`, so that the
black graph can be described interchangeably as "one of the four step
translates" or "membership in the four-element neighbour list". -/

/-- `blackAdjP n p q` holds iff `q = p * evalStep s` for some single black step
`s : H.Step`.  The four `blackAdjP` disjuncts correspond exactly to the four
constructors `Ap`/`Am`/`Cp`/`Cm`, with `evalStep` reducing to the matching
generator by `rfl`. -/
theorem blackAdjP_iff_exists_step (n : Nat) [NeZero n] (p q : Q n) :
    blackAdjP n p q ↔ ∃ s : H.Step, q = p * Q.evalStep (n := n) s := by
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨H.Step.Ap, rfl⟩
    · exact ⟨H.Step.Am, rfl⟩
    · exact ⟨H.Step.Cp, rfl⟩
    · exact ⟨H.Step.Cm, rfl⟩
  · rintro ⟨s, rfl⟩
    cases s
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- `blackAdjP n p q` holds iff `q` is a member of the four-element neighbour
list `Q.qBlackNeighbors p = [p * a n, p * (a n)⁻¹, p * c n, p * (c n)⁻¹]`.
Membership unfolds (via `List.mem_cons` / `List.mem_singleton` /
`List.not_mem_nil`) to the four-way disjunction defining `blackAdjP`. -/
theorem blackAdjP_iff_mem_qBlackNeighbors (n : Nat) [NeZero n] (p q : Q n) :
    blackAdjP n p q ↔ q ∈ Q.qBlackNeighbors p := by
  simp only [blackAdjP, qBlackNeighbors, List.mem_cons,
    List.not_mem_nil, or_false]

/-- Decidable-membership form: `qBlackNeighbors p` contains `q` iff
`blackAdjP n p q`.  Chains the core `List.contains_eq_mem` (rewriting
`contains … = true` to `… ∈ …`) with `blackAdjP_iff_mem_qBlackNeighbors`. -/
theorem qBlackNeighbors_contains_iff_blackAdjP (n : Nat) [NeZero n] (p q : Q n) :
    (Q.qBlackNeighbors p).contains q = true ↔ blackAdjP n p q := by
  rw [List.contains_eq_mem, decide_eq_true_iff,
    ← blackAdjP_iff_mem_qBlackNeighbors]

/-! ### Automorphisms carry word endpoints to word endpoints

A black-graph automorphism `φ` maps a black path `p → p * evalWord w` to another
black path of the *same length* `w.length` starting at `φ p`.  Concretely, for
every word `w` there is a word `v` of equal length with
`φ (p * evalWord w) = φ p * evalWord v`.  The proof is induction on `w`,
generalizing `p` so the inductive hypothesis quantifies over the base point; each
single step `p' → p' * evalStep s` is black, so its `φ`-image is black and hence
equals `φ p' * evalStep s'` for some step `s'`, which prepends to the word built
for the tail. -/
theorem BlackAut.maps_word_endpoint [NeZero n] (φ : BlackAut n) (p : Q n) (w : H.Word) :
    ∃ v : H.Word, v.length = w.length ∧
      φ.toFun (p * Q.evalWord w) = φ.toFun p * Q.evalWord v := by
  induction w generalizing p with
  | nil =>
      refine ⟨[], rfl, ?_⟩
      show φ.toFun (p * Q.evalWord ([] : H.Word)) = φ.toFun p * Q.evalWord ([] : H.Word)
      rw [show Q.evalWord ([] : H.Word) = Q.one n from rfl, mul_one_Q, mul_one_Q]
  | cons s ss ih =>
      have hedge : blackAdjP n p (p * Q.evalStep s) :=
        (blackAdjP_iff_exists_step n p (p * Q.evalStep s)).2 ⟨s, rfl⟩
      have hedge' : blackAdjP n (φ.toFun p) (φ.toFun (p * Q.evalStep s)) :=
        φ.map_black.mp hedge
      obtain ⟨s', hs'⟩ :=
        (blackAdjP_iff_exists_step n (φ.toFun p) (φ.toFun (p * Q.evalStep s))).1 hedge'
      obtain ⟨v', hlen', hv'⟩ := ih (p * Q.evalStep s)
      refine ⟨s' :: v', ?_, ?_⟩
      · simp [List.length_cons, hlen']
      · have hassoc : p * Q.evalWord (s :: ss) = (p * Q.evalStep s) * Q.evalWord ss := by
          show p * (Q.evalStep s * Q.evalWord ss) = (p * Q.evalStep s) * Q.evalWord ss
          rw [← mul_assoc_Q]
        rw [hassoc, hv', hs']
        show (φ.toFun p * Q.evalStep s') * Q.evalWord v'
            = φ.toFun p * Q.evalWord (s' :: v')
        rw [show Q.evalWord (s' :: v') = Q.evalStep s' * Q.evalWord v' from rfl,
          mul_assoc_Q]

/-! ### Automorphisms preserve the based word-distance predicate

The `Bool` predicate `qDistLeAt n p r q` says `q` is the endpoint of some black
word of length `≤ r` starting at `p`.  First we re-express it as an explicit
existential over `wordsUpToLength r`, then we transport it along a black-graph
automorphism: the word `w` realizing the distance from `p` to `q` is carried by
`maps_word_endpoint` to a word `v` of equal length realizing the distance from
`φ p` to `φ q`. -/

/-- The based word-distance predicate `qDistLeAt n p r q = true` is logically the
existence of a black word `w` of length `≤ r` (i.e. `w ∈ wordsUpToLength r`) with
`q = p * evalWord w`. -/
theorem qDistLeAt_iff_exists_word (n : Nat) [NeZero n] (p q : Q n) (r : Nat) :
    Q.qDistLeAt n p r q = true ↔
      ∃ w : H.Word, w ∈ wordsUpToLength r ∧ q = p * Q.evalWord w := by
  unfold Q.qDistLeAt Q.qEndpointsAt
  rw [List.contains_eq_mem, decide_eq_true_iff, List.mem_map]
  -- `(∃ w, w ∈ wordsUpToLength r ∧ p * evalWord w = q)
  --    ↔ (∃ w, w ∈ wordsUpToLength r ∧ q = p * evalWord w)`
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, h.symm⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, h.symm⟩

/-- **Automorphisms preserve based word-distance (≤ r).**  If `q` is reachable
from `p` by a black word of length `≤ r`, then `φ q` is reachable from `φ p` by a
black word of the same length, so the `Bool` predicate transports along `φ`. -/
theorem BlackAut.maps_qDistLeAt [NeZero n] (φ : BlackAut n) (p q : Q n) (r : Nat)
    (h : Q.qDistLeAt n p r q = true) :
    Q.qDistLeAt n (φ.toFun p) r (φ.toFun q) = true := by
  -- Extract the realizing black word `w` (length `≤ r`) with `q = p * evalWord w`.
  obtain ⟨w, hw, hq⟩ := (qDistLeAt_iff_exists_word n p q r).1 h
  -- Carry it along `φ`: a word `v` of equal length with
  -- `φ (p * evalWord w) = φ p * evalWord v`.
  obtain ⟨v, hlen, hv⟩ := φ.maps_word_endpoint p w
  -- `φ q = φ p * evalWord v`.
  have hφq : φ.toFun q = φ.toFun p * Q.evalWord v := by
    rw [hq]; exact hv
  -- `w.length ≤ r` (reused helper) ⇒ `v.length ≤ r` ⇒ `v ∈ wordsUpToLength r`.
  have hwr : w.length ≤ r := Heisenberg.length_le_of_mem_wordsUpToLength hw
  have hvr : v ∈ wordsUpToLength r := H.mem_wordsUpToLength v (by rw [hlen]; exact hwr)
  exact (qDistLeAt_iff_exists_word n (φ.toFun p) (φ.toFun q) r).2 ⟨v, hvr, hφq⟩

/-- The **inverse** of a black-graph automorphism, swapping `toFun` and `invFun`.
The two inverse laws swap, and black adjacency is preserved because `φ`'s
`map_black` at `(φ.invFun p, φ.invFun q)` gives an iff whose right-hand side
simplifies (via `φ.right_inv`) to `blackAdjP n p q`. -/
def BlackAut.inv [NeZero n] (φ : BlackAut n) : BlackAut n where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_black := by
    intro p q
    have h := φ.map_black (p := φ.invFun p) (q := φ.invFun q)
    rw [φ.right_inv p, φ.right_inv q] at h
    exact h.symm

/-- Distance preservation as an **iff**: `φ` preserves the bounded-distance
predicate in both directions. The backward direction is `maps_qDistLeAt`; the
forward (reverse-transport) direction applies `maps_qDistLeAt` to the inverse
automorphism and cancels `φ.invFun ∘ φ.toFun` via `φ.left_inv`. -/
theorem BlackAut.maps_qDistLeAt_iff [NeZero n] (φ : BlackAut n) (p q : Q n) (r : Nat) :
    Q.qDistLeAt n (φ.toFun p) r (φ.toFun q) = true ↔ Q.qDistLeAt n p r q = true := by
  constructor
  · intro h
    have h2 := (BlackAut.inv φ).maps_qDistLeAt (φ.toFun p) (φ.toFun q) r h
    simp only [BlackAut.inv] at h2
    rw [φ.left_inv p, φ.left_inv q] at h2
    exact h2
  · intro h
    exact φ.maps_qDistLeAt p q r h

/-! ### Automorphisms preserve the "distance exactly `r`" predicate

`qDistEqAt n p r q = qDistLeAt n p r q && ! qDistLeAt n p (r-1) q` is a Boolean
combination of two bounded-distance tests.  Both transport along a black-graph
automorphism by `maps_qDistLeAt_iff`, so the whole predicate does too. -/

/-- **Automorphisms preserve based word-distance (= r).**  Each of the two
bounded-distance conjuncts (`≤ r` and `≤ r-1`) transports along `φ` by
`maps_qDistLeAt_iff`, so the Boolean "exactly `r`" predicate is preserved. -/
theorem BlackAut.maps_qDistEqAt_iff [NeZero n] (φ : BlackAut n) (p q : Q n) (r : Nat) :
    Q.qDistEqAt n (φ.toFun p) r (φ.toFun q) = Q.qDistEqAt n p r q := by
  unfold Q.qDistEqAt
  have e1 : Q.qDistLeAt n (φ.toFun p) r (φ.toFun q) = Q.qDistLeAt n p r q := by
    rw [Bool.eq_iff_iff]; exact φ.maps_qDistLeAt_iff p q r
  have e2 : Q.qDistLeAt n (φ.toFun p) (r - 1) (φ.toFun q) = Q.qDistLeAt n p (r - 1) q := by
    rw [Bool.eq_iff_iff]; exact φ.maps_qDistLeAt_iff p q (r - 1)
  rw [e1, e2]

/-! ### Automorphisms carry the neighbour list to the image neighbour list

The four-element neighbour list `qBlackNeighbors (φ q)` consists exactly of the
`φ`-images of the neighbours of `q`: membership on each side is `blackAdjP`, and
`φ.map_black` together with surjectivity matches the two up to applying `φ`. -/

/-- An element `r'` is a black neighbour of `φ q` iff it is the `φ`-image of some
black neighbour `r` of `q`.  Both memberships unfold to `blackAdjP`; the bridge is
`φ.map_black` (preservation) plus `φ.surjective` (every `r'` has a preimage). -/
theorem BlackAut.mem_qBlackNeighbors_image_iff [NeZero n] (φ : BlackAut n) (q r' : Q n) :
    r' ∈ Q.qBlackNeighbors (φ.toFun q) ↔ ∃ r, r ∈ Q.qBlackNeighbors q ∧ r' = φ.toFun r := by
  constructor
  · intro h
    -- `h : r' ∈ qBlackNeighbors (φ q)`; rewrite to `blackAdjP n (φ q) r'`.
    rw [← blackAdjP_iff_mem_qBlackNeighbors] at h
    obtain ⟨r0, hr0⟩ := φ.surjective r'
    subst hr0
    -- `h : blackAdjP n (φ q) (φ r0)` ⇒ `blackAdjP n q r0` ⇒ membership.
    refine ⟨r0, ?_, rfl⟩
    rw [← blackAdjP_iff_mem_qBlackNeighbors]
    exact (φ.map_black).mpr h
  · rintro ⟨r, hr, rfl⟩
    -- `hr : r ∈ qBlackNeighbors q`; goal `φ r ∈ qBlackNeighbors (φ q)`.
    rw [← blackAdjP_iff_mem_qBlackNeighbors] at hr
    rw [← blackAdjP_iff_mem_qBlackNeighbors]
    exact (φ.map_black).mp hr

/-- **Automorphisms preserve the neighbour-`all` distance-3 gate.**  The Boolean
"all four black neighbours are at based distance exactly 3" test at `φ p`/`φ q`
equals the one at `p`/`q`.  Membership in the image neighbour list
(`mem_qBlackNeighbors_image_iff`) reindexes the universal quantifier, and each
distance-3 test transports by `maps_qDistEqAt_iff`. -/
theorem BlackAut.qBlackNeighbors_all_distEq_transport [NeZero n] (φ : BlackAut n) (p q : Q n) :
    (Q.qBlackNeighbors (φ.toFun q)).all (fun r => Q.qDistEqAt n (φ.toFun p) 3 r)
      = (Q.qBlackNeighbors q).all (fun r => Q.qDistEqAt n p 3 r) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro H r hr
    have hmem : φ.toFun r ∈ Q.qBlackNeighbors (φ.toFun q) :=
      (mem_qBlackNeighbors_image_iff φ q (φ.toFun r)).2 ⟨r, hr, rfl⟩
    have hd : Q.qDistEqAt n (φ.toFun p) 3 (φ.toFun r) = true := H (φ.toFun r) hmem
    rwa [φ.maps_qDistEqAt_iff p r 3] at hd
  · intro H r' hr'
    obtain ⟨r, hr, rfl⟩ := (mem_qBlackNeighbors_image_iff φ q r').1 hr'
    rw [φ.maps_qDistEqAt_iff p r 3]
    exact H r hr

/-! ### Automorphisms preserve the based root-red predicate

`qRedPredAt n p q` is the conjunction of the distance-4 gate `qDistEqAt n p 4 q`
and the neighbour distance-3 gate.  Both transport along `φ` by the two lemmas
above, so the whole predicate is preserved. -/

/-- **Automorphisms preserve the based root-red predicate.**  `qRedPredAt`
conjoins the distance-4 test (transported by `maps_qDistEqAt_iff`) with the
neighbour distance-3 gate (transported by `qBlackNeighbors_all_distEq_transport`). -/
theorem BlackAut.maps_qRedPredAt_iff [NeZero n] (φ : BlackAut n) (p q : Q n) :
    Q.qRedPredAt n (φ.toFun p) (φ.toFun q) = Q.qRedPredAt n p q := by
  unfold Q.qRedPredAt
  rw [φ.maps_qDistEqAt_iff p q 4, φ.qBlackNeighbors_all_distEq_transport p q]

/-! ### Automorphisms preserve red adjacency and the projection fibre

Red adjacency `redAdj` unfolds to membership in `redCandidatesAt`, which is the
`Bool` predicate `qRedPredAt`; the latter transports along `φ` by
`maps_qRedPredAt_iff`, so red adjacency is preserved in both directions.  Since
red-reachability is generated by single red edges (powers of the central
generator `z n`), a black-graph automorphism carries an entire `z`-orbit to a
single projection fibre, and hence respects the `(i, j)`-projection fibre. -/

/-- **Automorphisms preserve red adjacency.**  `redAdj` unfolds to
`q ∈ redCandidatesAt n p`, equivalently `qRedPredAt n p q = true`; the latter is
preserved by `φ` in both directions via `maps_qRedPredAt_iff`. -/
theorem BlackAut.maps_redAdj_iff [NeZero n] (φ : BlackAut n) (p q : Q n) :
    redAdj n (φ.toFun p) (φ.toFun q) ↔ redAdj n p q := by
  unfold redAdj
  rw [mem_redCandidatesAt_iff_pred, mem_redCandidatesAt_iff_pred, φ.maps_qRedPredAt_iff]

/-- **Automorphisms send a red-reachable pair into one projection fibre
(`n ≥ 5`).**  If `q` is red-reachable from `p` (some central power `zPow n k`),
then `φ p` and `φ q` share the same `(i, j)`-projection.  Induction on the
exponent `k`: each `· * z n` step is a red edge (`redAdj_iff_z`), carried by `φ`
to a red edge (`maps_redAdj_iff`); the image red edge is again a `· * z n` or
`· * (z n)⁻¹` step (`redAdj_iff_z`), both of which fix `proj`
(`proj_mul_z` / `proj_mul_zinv`). -/
theorem BlackAut.maps_redReach_same_proj [NeZero n] (hn : 5 ≤ n) (φ : BlackAut n)
    {p q : Q n} (h : redReach n p q) : proj (φ.toFun p) = proj (φ.toFun q) := by
  obtain ⟨k, rfl⟩ := h
  symm
  induction k with
  | zero =>
    rw [show zPow n 0 = Q.one n from rfl, mul_one_Q]
  | succ k ih =>
    have hstep : p * zPow n (k+1) = (p * zPow n k) * Q.z n := by
      show p * (zPow n k * Q.z n) = (p * zPow n k) * Q.z n
      rw [← mul_assoc_Q n p (zPow n k) (Q.z n)]
    rw [hstep]
    have hedge : redAdj n (p * zPow n k) ((p * zPow n k) * Q.z n) :=
      (redAdj_iff_z n hn _ _).mpr (Or.inl rfl)
    have hedge' : redAdj n (φ.toFun (p * zPow n k)) (φ.toFun ((p * zPow n k) * Q.z n)) :=
      (φ.maps_redAdj_iff _ _).mpr hedge
    have hproj : proj (φ.toFun ((p * zPow n k) * Q.z n)) = proj (φ.toFun (p * zPow n k)) := by
      rcases (redAdj_iff_z n hn _ _).mp hedge' with hc | hc
      · rw [hc]; exact proj_mul_z n _
      · rw [hc]; exact proj_mul_zinv n _
    rw [hproj]; exact ih

/-- **Automorphisms respect the projection fibre (`n ≥ 5`).**  If `p` and `q`
share the same `(i, j)`-projection, so do their `φ`-images.  Equal projections
mean red-reachability (`redReach_iff_same_proj`), which `φ` carries into one
fibre by `maps_redReach_same_proj`. -/
theorem BlackAut.proj_fibre [NeZero n] (hn : 5 ≤ n) (φ : BlackAut n) {p q : Q n}
    (h : proj p = proj q) : proj (φ.toFun p) = proj (φ.toFun q) :=
  φ.maps_redReach_same_proj hn ((redReach_iff_same_proj n p q).mpr h)

end Q

end Heisenberg
