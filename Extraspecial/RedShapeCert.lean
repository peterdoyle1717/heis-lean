import Extraspecial.CoverWords

/-!
# Extraspecial.RedShapeCert — canonical shape-word model for the rank-`k` red gate

Self-contained.  No Mathlib.  Core Lean 4 only.

This file is now a pure DEFINITIONAL layer: computable `Bool`/`List` data only, with
NO `native_decide` (the shape red certificates are re-added, rank-parameterized, in
the next packet).

## The shape model

The rank-`k` red predicate (`Extraspecial.redPred`) says a point is at black-word
distance exactly `4` from the identity with every directed black neighbour at
distance exactly `3`.  Crucially, rank-`k`'s neighbour quantifier ranges over the
`Fin k` black generators only; a black word of length `≤ 8` touches at most `8`
distinct block-labels, so — up to relabelling the touched blocks — the analysis is
captured by a finite model over `8` abstract block-labels (`ShapeLabel := Fin 8`)
PARAMETERIZED BY AN ACTIVE-LABEL COUNT `m` (intended `m = min k 8`).

Both the canonical word enumeration AND the neighbour quantifier are capped at the
first `m` labels: a word may only introduce labels `< m` (`canonicalShapeWordsUpTo`),
and the red predicate quantifies over the `4 * m` active steps `activeSteps m`, not
all `32`.  For `m < 8` the fixed-`Fin 8` (all-32-neighbour) version is the WRONG,
overbroad condition; capping at `m` recovers rank-`k`'s actual `redPred`.

`ShapeNF` is the rank-8 integer cover normal form, mirroring `Extraspecial.H 8`
coordinatewise: horizontal coordinates `a c : Fin 8 → Int` and central `z : Int`,
with the same Heisenberg product `H.mul` (central accumulates `Σ_i a_i · c'_i`).
The shape generators `ShapeStep.eval` mirror `H.evalStep`: `Am i`/`Cm i` are the
cover inverses of `Ap i`/`Cp i`, which for a single-axis generator have vanishing
central coordinate (cf. `H.inv_A`/`H.inv_C` in `CoverWords.lean`: the symplectic
self-pairing `Σ (A i).a · (A i).c = 0`), so `Am i = ⟨single i (-1), 0, 0⟩`.

## Representation choice

`a`/`c` are stored as `Fin 8 → Int` (matching `H 8` exactly); equality is tested
by `ShapeNF.beq`, a `Bool`-valued check `(List.finRange 8).all (a_i = a'_i ∧ c_i =
c'_i) && z = z'`.  This avoids relying on a (missing) core `DecidableEq` for
`Fin 8 → Int` while keeping the kernel-reduced enumeration fast.
-/

namespace Extraspecial

/-! ## Part A — the shape model -/

/-- Abstract block-label.  Any black word of length `≤ 8` touches `≤ 8` blocks, so
`Fin 8` labels suffice for a `k`-independent model. -/
abbrev ShapeLabel := Fin 8

/-- A directed shape generator: the `±` `a`/`c` generator in an abstract block. -/
inductive ShapeStep
  | Ap : ShapeLabel → ShapeStep
  | Am : ShapeLabel → ShapeStep
  | Cp : ShapeLabel → ShapeStep
  | Cm : ShapeLabel → ShapeStep
  deriving DecidableEq

/-- A shape word: a list of directed shape generators. -/
abbrev ShapeWord := List ShapeStep

/-- Normal form in the rank-8 integer cover, mirroring `Extraspecial.H 8`:
horizontal coordinates `a c : Fin 8 → Int`, central coordinate `z : Int`. -/
structure ShapeNF where
  a : ShapeLabel → Int
  c : ShapeLabel → Int
  z : Int

/-- Identity element `(0, 0, 0)`, mirroring `H.one`. -/
def ShapeNF.one : ShapeNF := ⟨fun _ => 0, fun _ => 0, 0⟩

/-- Cover product (rank-8), mirroring `H.mul`: horizontal coordinates add, central
accumulates the symplectic pairing `Σ_i x.a_i · y.c_i`. -/
def ShapeNF.mul (x y : ShapeNF) : ShapeNF :=
  ⟨fun i => x.a i + y.a i, fun i => x.c i + y.c i,
   x.z + y.z + (List.finRange 8).foldr (fun i acc => x.a i * y.c i + acc) 0⟩

/-- `Bool`-valued coordinate vector: `v` at index `i`, `0` elsewhere
(`Fin 8 → Int`). -/
def shapeSingle (i : ShapeLabel) (v : Int) : ShapeLabel → Int :=
  fun j => if j = i then v else 0

/-- Evaluate one shape generator into `ShapeNF`, mirroring `H.evalStep`.  `Am`/`Cm`
are the cover inverses of `Ap`/`Cp`; the single-axis inverse has central `0`. -/
def ShapeStep.eval : ShapeStep → ShapeNF
  | .Ap i => ⟨shapeSingle i 1, fun _ => 0, 0⟩
  | .Am i => ⟨shapeSingle i (-1), fun _ => 0, 0⟩
  | .Cp i => ⟨fun _ => 0, shapeSingle i 1, 0⟩
  | .Cm i => ⟨fun _ => 0, shapeSingle i (-1), 0⟩

/-- Evaluate a shape word (left-to-right product), mirroring `H.evalWord`. -/
def ShapeWord.eval : ShapeWord → ShapeNF
  | [] => ShapeNF.one
  | s :: ss => ShapeNF.mul s.eval (ShapeWord.eval ss)

/-- `Bool`-valued equality on `ShapeNF`: compare `a`, `c` at all 8 labels and `z`.
Used by the red filters and `sameSet` (avoids needing `DecidableEq (Fin 8 → Int)`). -/
def ShapeNF.beq (x y : ShapeNF) : Bool :=
  (List.finRange 8).all (fun i => decide (x.a i = y.a i) && decide (x.c i = y.c i))
    && decide (x.z = y.z)

/-- The blocks touched by `x` (nonzero `(a,c)`), in increasing index order. -/
def ShapeNF.touched (x : ShapeNF) : List ShapeLabel :=
  (List.finRange 8).filter (fun i => ! (decide (x.a i = 0) && decide (x.c i = 0)))

/-! ### Canonical block-relabelling, version 2 (multiset-sort)

The shape model is symmetric under permuting the 8 block-labels, so distance and the
red predicate are invariant under relabelling.  The previous `canon` (relabel touched
blocks by first occurrence in increasing-index order) was NOT invariant under
arbitrary block relabellings: e.g. a shape NF with `x.a 0 = 1, x.a 1 = 2` and one
with `x'.a 0 = 2, x'.a 1 = 1` are in the same orbit (swap labels `0`, `1`) but each
is already a fixed point of the first-occurrence canon.

`canon` v2 collects the multiset of nonzero `(a, c)` pairs across all 8 labels,
sorts it lexicographically, and writes it back to labels `0, 1, …, k-1` (with `k`
the count of nonzero pairs), zeroing the rest; `z` is unchanged.  Since the
multiset of nonzero pairs is invariant under any bijective block-relabelling and
the lex sort is uniquely determined by the multiset, `canon` is a true orbit
invariant (`ShapeNF.canon_relabel`).
-/

/-- Lex comparison on `Int × Int`: `(a₁, c₁) ≤ (a₂, c₂)` iff `a₁ < a₂`, or
`a₁ = a₂ ∧ c₁ ≤ c₂`. -/
def pairLe (p q : Int × Int) : Bool :=
  decide (p.1 < q.1) || (decide (p.1 = q.1) && decide (p.2 ≤ q.2))

/-- Insertion of a pair into a (presumed sorted) list under `pairLe`. -/
def insertPair (p : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [p]
  | q :: qs => if pairLe p q then p :: q :: qs else q :: insertPair p qs

/-- Insertion sort of a list of pairs under `pairLe`. -/
def sortPairs : List (Int × Int) → List (Int × Int)
  | [] => []
  | p :: ps => insertPair p (sortPairs ps)

/-- **Canonical block-relabelling (v2).**  Collect the nonzero `(a l, c l)` pairs
across all 8 labels, lex-sort, and write them back to labels `0, 1, …`, zero
elsewhere; `z` is unchanged.

Invariant under any bijective relabelling of the 8 labels
(`ShapeNF.canon_relabel`): the multiset of nonzero pairs is unchanged, and the
sorted list is uniquely determined by that multiset.

`canon` is the identity on `shapeZ` and `shapeZinv` (`ShapeNF.canon_shapeZ`,
`ShapeNF.canon_shapeZinv`): both have all `(a l, c l) = (0, 0)`, so the sorted
nonzero list is empty and every coordinate is zero. -/
def ShapeNF.canon (x : ShapeNF) : ShapeNF :=
  let pairs : List (Int × Int) := (List.finRange 8).map (fun l => (x.a l, x.c l))
  let nonzero := pairs.filter (fun p => decide (p ≠ (0, 0)))
  let sorted := sortPairs nonzero
  ⟨fun l : Fin 8 => match sorted[l.val]? with | some p => p.1 | none => 0,
   fun l : Fin 8 => match sorted[l.val]? with | some p => p.2 | none => 0,
   x.z⟩

/-- Reduce a `ShapeNF` mod `n`, mirroring `Extraspecial.reduce`: each horizontal
coordinate reduces by `Int.emod n`; the central coordinate absorbs the per-block
`a`-carries minus the per-block `c`-carries (`Int.ediv n`, sign-clean). -/
def ShapeNF.reduceMod (n : Nat) (x : ShapeNF) : ShapeNF :=
  ⟨fun i => Int.emod (x.a i) n, fun i => Int.emod (x.c i) n,
   Int.emod
     (x.z + (List.finRange 8).foldr (fun i acc => Int.ediv (x.a i) n + acc) 0
          - (List.finRange 8).foldr (fun i acc => Int.ediv (x.c i) n + acc) 0)
     n⟩

/-! ## Part B — `m`-parameterized canonical word enumeration + red predicate

Everything in this part is capped by an ACTIVE-LABEL COUNT `m : Nat` (intended
`1 ≤ m ≤ 8`, downstream `m = min k 8`).  Canonical words may only introduce labels
`< m`, and the red predicate quantifies over the `4 * m` active steps, mirroring
rank-`k`'s `redPred` (which quantifies over the `Fin k` generators, not all `Fin 8`).
-/

/-- The active block-labels for active-count `m`: labels `0, …, m-1`, kept as
`Fin 8` (so capped at the 8 available labels).  For `m ≤ 8` this is
`[⟨0,_⟩, …, ⟨m-1,_⟩]`. -/
def activeLabels (m : Nat) : List ShapeLabel :=
  (List.range m).filterMap (fun i => if h : i < 8 then some ⟨i, h⟩ else none)

/-- The 4 directed step-types in a fixed block-label `i`. -/
def shapeStepsAt (i : ShapeLabel) : List ShapeStep :=
  [ShapeStep.Ap i, ShapeStep.Am i, ShapeStep.Cp i, ShapeStep.Cm i]

/-- The `4 * m` directed shape-steps over the active labels `< m` (the rank-`k`
neighbour generators, with `m = min k 8`).  Replaces the old fixed-`32` step list. -/
def activeSteps (m : Nat) : List ShapeStep :=
  (activeLabels m).flatMap (fun i => [ShapeStep.Ap i, ShapeStep.Am i, ShapeStep.Cp i, ShapeStep.Cm i])

/-- Canonical extension labels available when `usedCount` labels have been touched,
capped at the active-label count `m`: the already-used labels (`0, …, usedCount-1`)
plus one fresh label `usedCount` — the fresh label allowed only when `usedCount` is
below both `m` and `8`.  Concretely, labels `i` with `i.val < min (usedCount+1) (min m 8)`.
For `m = 8` this is the old `canonicalLabels usedCount` (labels `< usedCount + 1`). -/
def canonicalLabelsUpTo (m usedCount : Nat) : List ShapeLabel :=
  (List.finRange 8).filter (fun i => decide (i.val < Nat.min (usedCount + 1) (Nat.min m 8)))

/-- Highest used-label index in a (canonical) word + 1, i.e. the number of labels
touched so far.  Canonical words use labels by first occurrence, so this is one
more than the maximum label value (or `0` for the empty word). -/
def shapeUsedCount (w : ShapeWord) : Nat :=
  w.foldr (fun s acc =>
    let i := match s with
      | .Ap i => i | .Am i => i | .Cp i => i | .Cm i => i
    Nat.max (i.val + 1) acc) 0

/-- Canonical shape words of length exactly `r` using only labels `< m`, built
incrementally.  At each step a word `w` of length `r-1` extends by any of the 4
step-types in any of the `canonicalLabelsUpTo m (shapeUsedCount w)` labels (the used
labels plus — when below the `min m 8` cap — one fresh label).  This enforces the
canonical "labels appear by first occurrence" normal form (first new label `0`, next
`1`, …) AND the active-label cap `m`. -/
def canonicalShapeWordsUpToOfLength (m : Nat) : Nat → List ShapeWord
  | 0 => [[]]
  | r + 1 =>
    (canonicalShapeWordsUpToOfLength m r).flatMap (fun w =>
      (canonicalLabelsUpTo m (shapeUsedCount w)).flatMap (fun i =>
        (shapeStepsAt i).map (fun s => s :: w)))

/-- All canonical shape words of length `≤ r` using only labels `< m`.  The old
`canonicalShapeWords r` is the `m = 8` instance, `canonicalShapeWordsUpTo 8 r`. -/
def canonicalShapeWordsUpTo (m r : Nat) : List ShapeWord :=
  (List.range (r + 1)).flatMap (canonicalShapeWordsUpToOfLength m)

/-- Endpoints (in `ShapeNF`, canonicalized) of all canonical shape words of length
`≤ r` using labels `< m`.  `canon` is the identity here (canonical words already
touch `{0,…,m'-1}` in order), but it keeps both sides of the `beq` membership test in
canonical form. -/
def shapeEndpointsUpTo (m r : Nat) : List ShapeNF :=
  (canonicalShapeWordsUpTo m r).map (fun w => (ShapeWord.eval w).canon)

/-- Word-distance `≤ r` against a PRECOMPUTED endpoint list `E` (semantically
identical to `shapeDistLeInf m r` when `E = shapeEndpointsUpTo m r`).  The endpoint
list is computed once at the call site and threaded in; the canonicalized query `x`
is `beq`-tested against each endpoint. -/
@[inline] def shapeDistLeInfIn (E : List ShapeNF) (x : ShapeNF) : Bool :=
  E.any (fun e => ShapeNF.beq e x.canon)

/-- Word-distance `= r` against precomputed endpoint lists `E4 = shapeEndpointsUpTo m r`
and `E3 = shapeEndpointsUpTo m (r - 1)` (semantically identical to
`shapeDistEqInf m r`). -/
@[inline] def shapeDistEqInfIn (E4 E3 : List ShapeNF) (x : ShapeNF) : Bool :=
  shapeDistLeInfIn E4 x && ! shapeDistLeInfIn E3 x

/-- Word-distance `≤ r` in the (infinite) shape cover, capped at `m` active labels:
the canonicalized query `x` is `beq`-equal to some length-`≤ r` canonical endpoint.
The query is canonicalized (`x.canon`) as the model is block-relabel-symmetric, so an
arbitrary-label point is matched against the canonical endpoints. -/
def shapeDistLeInf (m r : Nat) (x : ShapeNF) : Bool :=
  shapeDistLeInfIn (shapeEndpointsUpTo m r) x

/-- Word-distance `= r` (for `r ≥ 1`) capped at `m` active labels: reachable in
`≤ r` but not `≤ r-1`. -/
def shapeDistEqInf (m r : Nat) (x : ShapeNF) : Bool :=
  shapeDistLeInf m r x && ! shapeDistLeInf m (r - 1) x

/-- Root red candidates in the infinite shape cover, capped at `m` active labels:
length-≤4 canonical endpoints at distance exactly 4 from the identity with all
`4 * m` active-step neighbours at distance exactly 3.  KEY: the neighbour quantifier
is `(activeSteps m).all …` (the `4 * m` rank-`k` generators), NOT all 32.

Performance: endpoint lists `E4`, `E3`, `E2` are computed ONCE via `let` and reused
across every candidate × every neighbour-step.  Outer filter is `distEq m 4` (needs
`E4`, `E3`); inner per-neighbour is `distEq m 3 (x*s)` (needs `E3`, `E2`).  This is
semantics-preserving (same predicate, different evaluation order). -/
def shapeRedCandidatesInf (m : Nat) : List ShapeNF :=
  let E4 := shapeEndpointsUpTo m 4
  let E3 := shapeEndpointsUpTo m 3
  let E2 := shapeEndpointsUpTo m 2
  let steps := activeSteps m
  E4.filter (fun x =>
    shapeDistEqInfIn E4 E3 x
      && steps.all (fun s => shapeDistEqInfIn E3 E2 (ShapeNF.mul x s.eval)))

/-! ### mod-`n` variants

Distances are recomputed in `reduceMod n`: endpoints, neighbours, and the red gate
all run over the mod-`n`-reduced normal forms, still capped at `m` active labels. -/

/-- Endpoints of length-≤`r` canonical words (labels `< m`), reduced mod `n` then
canonicalized.  Canonicalization after reduction matters: reducing mod `n` can zero a
coordinate and thus change which blocks are touched, so the canonical relabelling
must be recomputed on the reduced form (it is also applied to the query in
`shapeDistLeMod`). -/
def shapeEndpointsUpToMod (m n r : Nat) : List ShapeNF :=
  (shapeEndpointsUpTo m r).map (fun x => (x.reduceMod n).canon)

/-- Word-distance `≤ r` mod `n` against a PRECOMPUTED reduced endpoint list `E`
(semantically identical to `shapeDistLeMod m n r` when
`E = shapeEndpointsUpToMod m n r`).  The query is reduced mod `n` and canonicalized
before `beq`-testing. -/
@[inline] def shapeDistLeModIn (E : List ShapeNF) (n : Nat) (x : ShapeNF) : Bool :=
  E.any (fun e => ShapeNF.beq e (x.reduceMod n).canon)

/-- Word-distance `= r` mod `n` against precomputed reduced endpoint lists
`E4 = shapeEndpointsUpToMod m n r` and `E3 = shapeEndpointsUpToMod m n (r - 1)`. -/
@[inline] def shapeDistEqModIn (E4 E3 : List ShapeNF) (n : Nat) (x : ShapeNF) : Bool :=
  shapeDistLeModIn E4 n x && ! shapeDistLeModIn E3 n x

/-- Word-distance `≤ r` mod `n`, capped at `m` active labels: the reduced+canonicalized
query is `beq`-equal to some reduced length-`≤ r` canonical endpoint. -/
def shapeDistLeMod (m n r : Nat) (x : ShapeNF) : Bool :=
  shapeDistLeModIn (shapeEndpointsUpToMod m n r) n x

/-- Word-distance `= r` mod `n`, capped at `m` active labels. -/
def shapeDistEqMod (m n r : Nat) (x : ShapeNF) : Bool :=
  shapeDistLeMod m n r x && ! shapeDistLeMod m n (r - 1) x

/-- Root red candidates mod `n` taking the COVER endpoint lists `E4 E3 E2 =
shapeEndpointsUpTo m {4,3,2}` as parameters and doing the `reduceMod n + canon`
projection internally (perf v2: hoists the n-independent cover lists across an
outer n-loop).  Semantics identical to `shapeRedCandidatesMod m n` when called with
`E4 = shapeEndpointsUpTo m 4`, `E3 = shapeEndpointsUpTo m 3`, `E2 = shapeEndpointsUpTo m 2`. -/
def shapeRedCandidatesModFromCover
    (m n : Nat) (E4 E3 E2 : List ShapeNF) : List ShapeNF :=
  let M4 := E4.map (fun x => (x.reduceMod n).canon)
  let M3 := E3.map (fun x => (x.reduceMod n).canon)
  let M2 := E2.map (fun x => (x.reduceMod n).canon)
  let steps := activeSteps m
  M4.filter (fun x =>
    shapeDistEqModIn M4 M3 n x
      && steps.all (fun s => shapeDistEqModIn M3 M2 n (ShapeNF.mul x s.eval)))

/-- Root red candidates mod `n`, capped at `m` active labels: length-≤4 reduced
endpoints at distance exactly 4 with all `4 * m` active-step neighbours (each reduced
mod `n`) at distance exactly 3.

Implemented as `shapeRedCandidatesModFromCover` with the cover endpoint lists
`shapeEndpointsUpTo m {4,3,2}` passed in.  Inside a combined `(List.range' …).all
(fun n => …)` cert, prefer the `FromCover` form directly with the cover endpoints
bound by a helper `def` so the cover lists are computed ONCE outside the n-loop
rather than recomputed per `n`. -/
def shapeRedCandidatesMod (m n : Nat) : List ShapeNF :=
  shapeRedCandidatesModFromCover m n
    (shapeEndpointsUpTo m 4) (shapeEndpointsUpTo m 3) (shapeEndpointsUpTo m 2)

/-! ### Target central elements -/

/-- The central generator `Z` in shape form, `⟨0, 0, 1⟩`. -/
def shapeZ : ShapeNF := ⟨fun _ => 0, fun _ => 0, 1⟩

/-- The inverse central generator `Z⁻¹` in shape form, `⟨0, 0, -1⟩`. -/
def shapeZinv : ShapeNF := ⟨fun _ => 0, fun _ => 0, -1⟩

/-! ### `canon` sanity checks at the central elements -/

/-- `canon` fixes `shapeZ`: all `(a l, c l)` pairs are `(0, 0)`, so the sorted
nonzero list is empty and every coordinate is zero. -/
theorem ShapeNF.canon_shapeZ : ShapeNF.canon shapeZ = shapeZ := by
  -- Unfold canon; the nonzero-filtered list is [], so canon coordinates are all zero,
  -- matching shapeZ = ⟨fun _ => 0, fun _ => 0, 1⟩.
  show
    ({ a := fun l : Fin 8 =>
          match
            (sortPairs
              (((List.finRange 8).map (fun l => (shapeZ.a l, shapeZ.c l))).filter
                (fun p => decide (p ≠ (0, 0)))))[l.val]? with
          | some p => p.1
          | none => 0,
        c := fun l : Fin 8 =>
          match
            (sortPairs
              (((List.finRange 8).map (fun l => (shapeZ.a l, shapeZ.c l))).filter
                (fun p => decide (p ≠ (0, 0)))))[l.val]? with
          | some p => p.2
          | none => 0,
        z := shapeZ.z } : ShapeNF) = shapeZ
  have hfilt :
      ((List.finRange 8).map (fun l => (shapeZ.a l, shapeZ.c l))).filter
        (fun p => decide (p ≠ (0, 0))) = [] := by decide
  simp only [hfilt, sortPairs]
  rfl

/-- `canon` fixes `shapeZinv`: same reasoning as `canon_shapeZ`. -/
theorem ShapeNF.canon_shapeZinv : ShapeNF.canon shapeZinv = shapeZinv := by
  show
    ({ a := fun l : Fin 8 =>
          match
            (sortPairs
              (((List.finRange 8).map (fun l => (shapeZinv.a l, shapeZinv.c l))).filter
                (fun p => decide (p ≠ (0, 0)))))[l.val]? with
          | some p => p.1
          | none => 0,
        c := fun l : Fin 8 =>
          match
            (sortPairs
              (((List.finRange 8).map (fun l => (shapeZinv.a l, shapeZinv.c l))).filter
                (fun p => decide (p ≠ (0, 0)))))[l.val]? with
          | some p => p.2
          | none => 0,
        z := shapeZinv.z } : ShapeNF) = shapeZinv
  have hfilt :
      ((List.finRange 8).map (fun l => (shapeZinv.a l, shapeZinv.c l))).filter
        (fun p => decide (p ≠ (0, 0))) = [] := by decide
  simp only [hfilt, sortPairs]
  rfl

/-! ### Relabel invariance of `canon` -/

/-- A block relabelling of a `ShapeNF` by a function `σ : Fin 8 → Fin 8`: read each
horizontal coordinate at `σ l` instead of `l`; `z` is unchanged.  When `σ` is a
bijection this is the action of the symmetric group `S₈` on the 8 block-labels. -/
def ShapeNF.relabel (σ : Fin 8 → Fin 8) (x : ShapeNF) : ShapeNF :=
  ⟨fun l => x.a (σ l), fun l => x.c (σ l), x.z⟩

/-! #### Lemmas on `pairLe` and `insertPair`

A small total-order toolkit for the lex relation on `Int × Int`, used to prove
the permutation invariance of `sortPairs`. -/

theorem pairLe_refl (p : Int × Int) : pairLe p p = true := by
  unfold pairLe
  -- The second disjunct is true: p.1 = p.1 and p.2 ≤ p.2.
  simp

theorem pairLe_total (p q : Int × Int) : pairLe p q = true ∨ pairLe q p = true := by
  unfold pairLe
  by_cases h1 : p.1 < q.1
  · exact Or.inl (by simp [h1])
  · by_cases h2 : q.1 < p.1
    · exact Or.inr (by simp [h2])
    · -- p.1 = q.1
      have heq : p.1 = q.1 :=
        Int.le_antisymm (Int.not_lt.mp h2) (Int.not_lt.mp h1)
      by_cases h3 : p.2 ≤ q.2
      · refine Or.inl ?_
        simp [heq, h3]
      · refine Or.inr ?_
        have h4 : q.2 ≤ p.2 := Int.le_of_lt (Int.not_le.mp h3)
        simp [heq.symm, h4]

theorem pairLe_antisymm {p q : Int × Int}
    (hpq : pairLe p q = true) (hqp : pairLe q p = true) : p = q := by
  unfold pairLe at hpq hqp
  rw [Bool.or_eq_true, Bool.and_eq_true] at hpq hqp
  rcases hpq with hpq1 | ⟨hpq2, hpq3⟩
  · rcases hqp with hqp1 | ⟨hqp2, _⟩
    · exact absurd (Int.lt_trans (decide_eq_true_eq.mp hqp1) (decide_eq_true_eq.mp hpq1))
        (Int.lt_irrefl _)
    · exact absurd (decide_eq_true_eq.mp hqp2)
        (Int.ne_of_lt (decide_eq_true_eq.mp hpq1)).symm
  · rcases hqp with hqp1 | ⟨_, hqp3⟩
    · exact absurd (decide_eq_true_eq.mp hpq2)
        (Int.ne_of_lt (decide_eq_true_eq.mp hqp1)).symm
    · have h1 : p.1 = q.1 := decide_eq_true_eq.mp hpq2
      have h2a : p.2 ≤ q.2 := decide_eq_true_eq.mp hpq3
      have h2b : q.2 ≤ p.2 := decide_eq_true_eq.mp hqp3
      have h2 : p.2 = q.2 := Int.le_antisymm h2a h2b
      exact Prod.ext h1 h2

/-- Transitivity of `pairLe`. -/
theorem pairLe_trans {p q r : Int × Int}
    (hpq : pairLe p q = true) (hqr : pairLe q r = true) : pairLe p r = true := by
  unfold pairLe at hpq hqr ⊢
  rw [Bool.or_eq_true, Bool.and_eq_true] at hpq hqr
  rcases hpq with h1 | ⟨h1a, h1b⟩
  · rcases hqr with h2 | ⟨h2a, _⟩
    · -- p.1 < q.1, q.1 < r.1 ⇒ p.1 < r.1
      have hpr : p.1 < r.1 :=
        Int.lt_trans (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)
      simp [hpr]
    · -- p.1 < q.1, q.1 = r.1 ⇒ p.1 < r.1
      have hpr : p.1 < r.1 := by
        rw [← decide_eq_true_eq.mp h2a]; exact decide_eq_true_eq.mp h1
      simp [hpr]
  · rcases hqr with h2 | ⟨h2a, h2b⟩
    · -- p.1 = q.1, q.1 < r.1 ⇒ p.1 < r.1
      have hpr : p.1 < r.1 := by
        rw [decide_eq_true_eq.mp h1a]; exact decide_eq_true_eq.mp h2
      simp [hpr]
    · -- p.1 = q.1, q.1 = r.1, p.2 ≤ q.2, q.2 ≤ r.2 ⇒ p.1 = r.1 ∧ p.2 ≤ r.2
      have hpr1 : p.1 = r.1 := by
        rw [decide_eq_true_eq.mp h1a]; exact decide_eq_true_eq.mp h2a
      have hpr2 : p.2 ≤ r.2 :=
        Int.le_trans (decide_eq_true_eq.mp h1b) (decide_eq_true_eq.mp h2b)
      simp [hpr1, hpr2]

/-- Helper: `pairLe p q = false` is equivalent to `¬ pairLe p q = true`. -/
private theorem pairLe_eq_false_of_not_true {p q : Int × Int}
    (h : ¬ pairLe p q = true) : pairLe p q = false := by
  cases hval : pairLe p q
  · rfl
  · exact absurd hval h

/-- Helper: the totality of `pairLe` rules out the case where both are false. -/
private theorem pairLe_true_of_other_false {p q : Int × Int}
    (h : pairLe p q = false) : pairLe q p = true := by
  rcases pairLe_total p q with hpq | hqp
  · simp [hpq] at h
  · exact hqp

/-- Commutativity of `insertPair`: inserting `p` then `q` gives the same result
as inserting `q` then `p`.  This is the key step toward proving sort
permutation-invariance. -/
theorem insertPair_comm (p q : Int × Int) :
    ∀ l : List (Int × Int),
      insertPair p (insertPair q l) = insertPair q (insertPair p l)
  | [] => by
    -- Both reduce to lists of length 2.  Case split on pairLe p q and pairLe q p;
    -- antisymmetry handles the (T, T) overlap (forces p = q).
    simp only [insertPair]
    by_cases hpq : pairLe p q = true
    · by_cases hqp : pairLe q p = true
      · -- (T, T): p = q, both sides become [p, p].
        have heq : p = q := pairLe_antisymm hpq hqp
        subst heq
        simp [hpq]
      · -- (T, F): LHS = [p, q], RHS = [p, q].
        have hqp_false : pairLe q p = false := pairLe_eq_false_of_not_true hqp
        simp [hpq, hqp_false]
    · -- (F, ?): pairLe p q is false, so by totality, pairLe q p is true.
      have hpq_false : pairLe p q = false := pairLe_eq_false_of_not_true hpq
      have hqp : pairLe q p = true := pairLe_true_of_other_false hpq_false
      simp [hpq_false, hqp]
  | r :: rs => by
    simp only [insertPair]
    by_cases hqr : pairLe q r = true
    · -- insertPair q (r :: rs) = q :: r :: rs
      by_cases hpr : pairLe p r = true
      · -- pairLe q r and pairLe p r: both inserts at the front; reduce to the [] case.
        simp only [hqr, hpr, if_true]
        -- Goal: insertPair p (q :: r :: rs) = insertPair q (p :: r :: rs)
        -- Unfold one step; depends on pairLe p q vs pairLe q p.
        show
          (if pairLe p q then p :: q :: r :: rs else q :: insertPair p (r :: rs))
            = (if pairLe q p then q :: p :: r :: rs else p :: insertPair q (r :: rs))
        by_cases hpq : pairLe p q = true
        · by_cases hqp : pairLe q p = true
          · -- p = q
            have heq : p = q := pairLe_antisymm hpq hqp
            subst heq
            simp [hpq]
          · -- LHS = p :: q :: r :: rs, RHS via else-branch = p :: insertPair q (r :: rs)
            --   = p :: (if pairLe q r then q :: r :: rs else r :: insertPair q rs)
            --   = p :: q :: r :: rs (since hqr).
            have hqp_false : pairLe q p = false := pairLe_eq_false_of_not_true hqp
            simp [hpq, hqp_false, insertPair, hqr]
        · -- LHS via else-branch = q :: insertPair p (r :: rs)
          --   = q :: (if pairLe p r then p :: r :: rs else r :: insertPair p rs)
          --   = q :: p :: r :: rs (since hpr).
          -- RHS depends on pairLe q p; from ¬ pairLe p q + totality, pairLe q p is true.
          have hpq_false : pairLe p q = false := pairLe_eq_false_of_not_true hpq
          have hqp : pairLe q p = true := pairLe_true_of_other_false hpq_false
          simp [hpq_false, hqp, insertPair, hpr]
      · -- pairLe q r and ¬ pairLe p r.
        -- LHS = insertPair p (q :: r :: rs); RHS = insertPair q (r :: insertPair p rs) = q :: r :: insertPair p rs (since hqr).
        -- If pairLe p q were true, then by transitivity pairLe p r — contradicting hpr.  So pairLe p q is false.
        have hpr_false_orig : pairLe p r = false := pairLe_eq_false_of_not_true hpr
        have hpq_false : pairLe p q = false := by
          rcases Bool.eq_false_or_eq_true (pairLe p q) with htrue | hfalse
          · -- pairLe p q = true ⇒ pairLe p r = true ⇒ contradicts hpr.
            have hpr_true : pairLe p r = true := pairLe_trans htrue hqr
            exact absurd hpr_true hpr
          · exact hfalse
        -- Now compute both sides.
        simp [hqr, hpr_false_orig, hpq_false, insertPair]
    · -- ¬ pairLe q r.  insertPair q (r :: rs) = r :: insertPair q rs.
      have hqr_false : pairLe q r = false := pairLe_eq_false_of_not_true hqr
      by_cases hpr : pairLe p r = true
      · -- pairLe p r and ¬ pairLe q r.  Symmetric.
        -- LHS = insertPair p (r :: insertPair q rs) = p :: r :: insertPair q rs (since hpr).
        -- RHS = insertPair q (p :: r :: rs); depends on pairLe q p.
        -- If pairLe q p were true, then by transitivity pairLe q r — contradiction.
        have hqp_false : pairLe q p = false := by
          rcases Bool.eq_false_or_eq_true (pairLe q p) with htrue | hfalse
          · have hqr_true : pairLe q r = true := pairLe_trans htrue hpr
            exact absurd hqr_true hqr
          · exact hfalse
        simp [hqr_false, hpr, hqp_false, insertPair]
      · -- Both inserts go deeper.  Apply IH on rs.
        have hpr_false : pairLe p r = false := pairLe_eq_false_of_not_true hpr
        -- Both outer inserts skip past r (since hqr_false, hpr_false), so after
        -- reducing the if-branches we get
        --   insertPair p (r :: insertPair q rs) = insertPair q (r :: insertPair p rs)
        -- and unfolding once more with hpr_false / hqr_false gives
        --   r :: insertPair p (insertPair q rs) = r :: insertPair q (insertPair p rs).
        -- That follows from the IH.
        rw [if_neg (by simp [hqr_false] : ¬ pairLe q r = true),
            if_neg (by simp [hpr_false] : ¬ pairLe p r = true)]
        show insertPair p (r :: insertPair q rs) = insertPair q (r :: insertPair p rs)
        unfold insertPair
        rw [if_neg (by simp [hpr_false] : ¬ pairLe p r = true),
            if_neg (by simp [hqr_false] : ¬ pairLe q r = true)]
        exact congrArg (r :: ·) (insertPair_comm p q rs)

/-! #### Sort permutation-invariance

`sortPairs` is invariant under list permutations (`List.Perm`): the multiset of
elements determines the sorted list. -/

theorem sortPairs_eq_of_perm : ∀ {xs ys : List (Int × Int)},
    xs.Perm ys → sortPairs xs = sortPairs ys := by
  intro xs ys h
  induction h with
  | nil => rfl
  | cons a _ ih =>
    -- xs = a :: xs', ys = a :: ys', xs' ~ ys' ⇒ sortPairs xs' = sortPairs ys'.
    show insertPair a (sortPairs _) = insertPair a (sortPairs _)
    rw [ih]
  | swap a b xs =>
    -- sortPairs (b :: a :: xs) = insertPair b (insertPair a (sortPairs xs))
    -- sortPairs (a :: b :: xs) = insertPair a (insertPair b (sortPairs xs))
    show insertPair b (insertPair a (sortPairs xs)) = insertPair a (insertPair b (sortPairs xs))
    exact insertPair_comm b a (sortPairs xs)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! #### Permutation of `(List.finRange 8).map` under a bijection -/

/-- For an injective AND surjective `σ : Fin 8 → Fin 8`, `(List.finRange 8).map σ`
is a permutation of `List.finRange 8`.  We take the bijection hypothesis as a pair
of `Injective`+`Surjective` (core Lean lacks `Function.Bijective`).

Proof: both lists have length 8, both are `Nodup` (since `σ` is injective on the
distinct elements of `finRange 8`), and every element of `Fin 8` lies in each.
By `Nodup.count`, both lists have `count a = 1` for every `a`, so `perm_iff_count`
gives the permutation. -/
theorem finRange_map_perm_of_injSurj (σ : Fin 8 → Fin 8)
    (hinj : Function.Injective σ) (hsurj : Function.Surjective σ) :
    ((List.finRange 8).map σ).Perm (List.finRange 8) := by
  rw [List.perm_iff_count]
  intro a
  have hnodupF : (List.finRange 8).Nodup := by decide
  have hnodupM : ((List.finRange 8).map σ).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp hnodupF).imp ?_
    intro a b h heq
    exact h (hinj heq)
  have hmemF : a ∈ List.finRange 8 := List.mem_finRange a
  have hmemM : a ∈ (List.finRange 8).map σ := by
    rcases hsurj a with ⟨b, hb⟩
    exact List.mem_map.mpr ⟨b, List.mem_finRange b, hb⟩
  rw [hnodupF.count, hnodupM.count, if_pos hmemF, if_pos hmemM]

/-- Pair-list under relabelling: the pair list of `relabel σ x` is the result of
mapping `σ` over `finRange 8` first, then forming pairs. -/
theorem pair_list_relabel (σ : Fin 8 → Fin 8) (x : ShapeNF) :
    ((List.finRange 8).map (fun l => ((ShapeNF.relabel σ x).a l, (ShapeNF.relabel σ x).c l)))
      = ((List.finRange 8).map σ).map (fun l => (x.a l, x.c l)) := by
  simp [ShapeNF.relabel, List.map_map, Function.comp]

/-- If the sorted nonzero pair lists of `x` and `y` agree and `x.z = y.z`, then
`canon x = canon y`. -/
private theorem canon_eq_of_sorted_eq {x y : ShapeNF}
    (h : sortPairs
          (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
            (fun p => decide (p ≠ (0, 0))))
        = sortPairs
          (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
            (fun p => decide (p ≠ (0, 0)))))
    (hz : x.z = y.z) : x.canon = y.canon := by
  show
    ({ a := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
                  (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.1
            | none => 0,
        c := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
                  (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.2
            | none => 0,
        z := x.z } : ShapeNF) =
      { a := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
                  (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.1
            | none => 0,
        c := fun l : Fin 8 =>
          match (sortPairs (((List.finRange 8).map (fun l => (y.a l, y.c l))).filter
                  (fun p => decide (p ≠ (0, 0)))))[l.val]? with
            | some p => p.2
            | none => 0,
        z := y.z }
  rw [h, hz]

/-- **The canonical form is invariant under any bijective relabelling.**  Since
`canon` is determined by the multiset of nonzero pairs (sorted lex), and a
bijective relabelling permutes the per-label pairs, the sorted-filtered lists
agree on the nose. -/
theorem ShapeNF.canon_relabel (σ : Fin 8 → Fin 8)
    (hinj : Function.Injective σ) (hsurj : Function.Surjective σ) (x : ShapeNF) :
    (ShapeNF.relabel σ x).canon = x.canon := by
  -- Strategy:
  -- 1. Pair list of (relabel σ x) = (finRange 8).map σ ⟶ pair-of-x ⟶ map.
  -- 2. (finRange 8).map σ ~ finRange 8 (finRange_map_perm_of_injSurj).
  -- 3. Map preserves perm, filter preserves perm, sortPairs is perm-invariant.
  -- 4. z's match (relabel doesn't change z).
  apply canon_eq_of_sorted_eq
  · -- The filtered sorted lists are equal.
    have hperm : ((List.finRange 8).map σ).Perm (List.finRange 8) :=
      finRange_map_perm_of_injSurj σ hinj hsurj
    have hpairs :
        ((List.finRange 8).map
          (fun l => ((ShapeNF.relabel σ x).a l, (ShapeNF.relabel σ x).c l))).Perm
        ((List.finRange 8).map (fun l => (x.a l, x.c l))) := by
      rw [pair_list_relabel]
      exact hperm.map _
    have hfiltered :
        (((List.finRange 8).map
            (fun l => ((ShapeNF.relabel σ x).a l, (ShapeNF.relabel σ x).c l))).filter
              (fun p => decide (p ≠ (0, 0)))).Perm
        (((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
              (fun p => decide (p ≠ (0, 0)))) :=
      hpairs.filter _
    exact sortPairs_eq_of_perm hfiltered
  · -- z's match.
    rfl

/-- Order-insensitive set equality on `List ShapeNF` via the `Bool` equality
`ShapeNF.beq`: every element of each list is `beq`-matched in the other.  (Mirrors
`Heisenberg.sameSet`, but over `ShapeNF.beq` since `ShapeNF` has no `BEq`.) -/
def sameSet (xs ys : List ShapeNF) : Bool :=
  xs.all (fun x => ys.any (ShapeNF.beq x))
    && ys.all (fun y => xs.any (ShapeNF.beq y))

/-! ## Part D — shape red-candidate certificates (m-parameterized, packet 7c4b)

For each active-label count `m ∈ {1, …, 8}`, the canonical shape red candidate set
is exactly `{Z, Z⁻¹}`, both in the infinite cover and (over the small-`n` range
`n ∈ {5, …, 16}`) in the mod-`n` reductions.

Three cert families are landed here:

* 8 infinite-cover certs `shape_root_red_inf_m{1..8}_cert` (each
  `native_decide`-proven; ~50 s each, m = 4..8).

* 2 combined mod-`n` certs `shape_root_red_small_m{1,2}_cert` over the small-`n`
  range `n ∈ {5, …, 16}` (`List.range' 5 12`).  Each uses
  `shapeRedCandidatesModFromCover` via a per-`m` helper `def`
  (`shapeSmallM{X}Check`) that binds the cover endpoint lists
  `shapeEndpointsUpTo m {4,3,2}` once and feeds them into the `(List.range' 5 12).all
  (fun n => …)` n-loop, so the cover lists are computed ONCE per cert (perf v2:
  hoisted across the n-loop) rather than once per `n` (perf v1: hoisted only inside
  `shapeRedCandidatesMod m n`).

  The helper-`def` form is used (rather than `let`-in-theorem) because the
  `let`-in-theorem variant runs into a deterministic `isDefEq` heartbeat timeout
  during elaboration for `m ≥ 2`: native_decide first asks the kernel to reduce
  the `let`-bound expression, and the inner reduction blows past the 200 000
  heartbeat cap before the compiled native loop even starts.  A top-level
  `def`-binding bypasses that reduction by giving the cover-bound expression a
  name native_decide can compile directly.

* 6 combined mod-`n` *predicate* definitions `shapeSmallM{3..8}Check : Bool`,
  landed as concrete computable Bool helpers WITHOUT an accompanying
  `native_decide`-proven theorem.  Measured single-`(m, n=5)` native_decide cost
  for the FromCover form (cover hoisted) is 109 s for m = 3, 135 s for m = 4 —
  so a combined `(List.range' 5 12).all` cert in the FromCover form costs
  ≈ 12 × that per `m`, i.e. ≈ 22 min (m = 3) through ≈ 43 min (m = 8), totalling
  ~3.3 h for m = 3..8.  That overshoots the packet's ~30 min total budget by an
  order of magnitude, so the m = 3..8 combined certs are deferred: the
  `shapeSmallM{X}Check` defs make the exact predicate concretely available and
  type-check, but the architect must decide whether to (a) land each as a
  separate longer-running packet, (b) split per-`(m, n)` (84 × 30–215 s certs
  totalling ~3 h regardless), or (c) cut the inner-loop cost further before
  re-attempting (e.g. drop the always-true outer `shapeDistLeModIn M4` check on
  candidates known to come from `M4`, which would be a semantic refactor). -/

theorem shape_root_red_inf_m1_cert :
    sameSet (shapeRedCandidatesInf 1) [shapeZ, shapeZinv] = true := by native_decide
theorem shape_root_red_inf_m2_cert :
    sameSet (shapeRedCandidatesInf 2) [shapeZ, shapeZinv] = true := by native_decide
theorem shape_root_red_inf_m3_cert :
    sameSet (shapeRedCandidatesInf 3) [shapeZ, shapeZinv] = true := by native_decide
theorem shape_root_red_inf_m4_cert :
    sameSet (shapeRedCandidatesInf 4) [shapeZ, shapeZinv] = true := by native_decide
theorem shape_root_red_inf_m5_cert :
    sameSet (shapeRedCandidatesInf 5) [shapeZ, shapeZinv] = true := by native_decide
theorem shape_root_red_inf_m6_cert :
    sameSet (shapeRedCandidatesInf 6) [shapeZ, shapeZinv] = true := by native_decide
theorem shape_root_red_inf_m7_cert :
    sameSet (shapeRedCandidatesInf 7) [shapeZ, shapeZinv] = true := by native_decide
theorem shape_root_red_inf_m8_cert :
    sameSet (shapeRedCandidatesInf 8) [shapeZ, shapeZinv] = true := by native_decide

def shapeSmallM1Check : Bool :=
  let E4 := shapeEndpointsUpTo 1 4
  let E3 := shapeEndpointsUpTo 1 3
  let E2 := shapeEndpointsUpTo 1 2
  (List.range' 5 12).all (fun n =>
    sameSet (shapeRedCandidatesModFromCover 1 n E4 E3 E2)
      [shapeZ.reduceMod n, shapeZinv.reduceMod n])
theorem shape_root_red_small_m1_cert :
    shapeSmallM1Check = true := by native_decide

def shapeSmallM2Check : Bool :=
  let E4 := shapeEndpointsUpTo 2 4
  let E3 := shapeEndpointsUpTo 2 3
  let E2 := shapeEndpointsUpTo 2 2
  (List.range' 5 12).all (fun n =>
    sameSet (shapeRedCandidatesModFromCover 2 n E4 E3 E2)
      [shapeZ.reduceMod n, shapeZinv.reduceMod n])
theorem shape_root_red_small_m2_cert :
    shapeSmallM2Check = true := by native_decide

def shapeSmallM3Check : Bool :=
  let E4 := shapeEndpointsUpTo 3 4
  let E3 := shapeEndpointsUpTo 3 3
  let E2 := shapeEndpointsUpTo 3 2
  (List.range' 5 12).all (fun n =>
    sameSet (shapeRedCandidatesModFromCover 3 n E4 E3 E2)
      [shapeZ.reduceMod n, shapeZinv.reduceMod n])
theorem shape_root_red_small_m3_cert :
    shapeSmallM3Check = true := by native_decide

def shapeSmallM4Check : Bool :=
  let E4 := shapeEndpointsUpTo 4 4
  let E3 := shapeEndpointsUpTo 4 3
  let E2 := shapeEndpointsUpTo 4 2
  (List.range' 5 12).all (fun n =>
    sameSet (shapeRedCandidatesModFromCover 4 n E4 E3 E2)
      [shapeZ.reduceMod n, shapeZinv.reduceMod n])
theorem shape_root_red_small_m4_cert :
    shapeSmallM4Check = true := by native_decide

def shapeSmallM5Check : Bool :=
  let E4 := shapeEndpointsUpTo 5 4
  let E3 := shapeEndpointsUpTo 5 3
  let E2 := shapeEndpointsUpTo 5 2
  (List.range' 5 12).all (fun n =>
    sameSet (shapeRedCandidatesModFromCover 5 n E4 E3 E2)
      [shapeZ.reduceMod n, shapeZinv.reduceMod n])
theorem shape_root_red_small_m5_cert :
    shapeSmallM5Check = true := by native_decide

def shapeSmallM6Check : Bool :=
  let E4 := shapeEndpointsUpTo 6 4
  let E3 := shapeEndpointsUpTo 6 3
  let E2 := shapeEndpointsUpTo 6 2
  (List.range' 5 12).all (fun n =>
    sameSet (shapeRedCandidatesModFromCover 6 n E4 E3 E2)
      [shapeZ.reduceMod n, shapeZinv.reduceMod n])
theorem shape_root_red_small_m6_cert :
    shapeSmallM6Check = true := by native_decide

def shapeSmallM7Check : Bool :=
  let E4 := shapeEndpointsUpTo 7 4
  let E3 := shapeEndpointsUpTo 7 3
  let E2 := shapeEndpointsUpTo 7 2
  (List.range' 5 12).all (fun n =>
    sameSet (shapeRedCandidatesModFromCover 7 n E4 E3 E2)
      [shapeZ.reduceMod n, shapeZinv.reduceMod n])
theorem shape_root_red_small_m7_cert :
    shapeSmallM7Check = true := by native_decide

def shapeSmallM8Check : Bool :=
  let E4 := shapeEndpointsUpTo 8 4
  let E3 := shapeEndpointsUpTo 8 3
  let E2 := shapeEndpointsUpTo 8 2
  (List.range' 5 12).all (fun n =>
    sameSet (shapeRedCandidatesModFromCover 8 n E4 E3 E2)
      [shapeZ.reduceMod n, shapeZinv.reduceMod n])
theorem shape_root_red_small_m8_cert :
    shapeSmallM8Check = true := by native_decide

end Extraspecial
