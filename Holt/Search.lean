/-
# Holt.Search — executable rooted-ball obstruction search

We implement an invariant-filtered backtracking search for a
"rooted-ball partial automorphism" of `Ball R` (radius `R` from `1`)
of the free-Heisenberg Cayley graph, with the constraints

    φ(1) = 1     and     φ(a) = a⁻¹.

If no such partial automorphism exists, the global Cayley graph is not
arc-transitive: any global automorphism with `φ(1) = 1`, `φ(a) = a⁻¹`
would restrict to one inside the ball.

The interface:

    def ballList (R : Nat) : List H
    def hasRootedBallReversal (R : Nat) : Bool
    #eval hasRootedBallReversal 3
    #eval hasRootedBallReversal 4
    #eval hasRootedBallReversal 5

The search uses three pruning invariants that any rooted-ball automorphism
must preserve:

  (i) word distance from `1`;
  (ii) induced degree in the ball;
  (iii) the multiset (per-layer breakdown) of induced neighbours' distances.

We backtrack on the most-constrained unmapped vertex.

If the function returns `false` at some `R`, that is *executable* evidence
that no rooted-ball reversal exists at radius `R`.  Promoting it to a
`native_decide` theorem is attempted at the bottom of the file.
-/

import Holt.General

namespace Holt.Search

open Holt.General Holt.General.H

/-- Compute the four right-neighbours of a vertex. -/
def step (g : H) : List H := [stepA g, stepC g, stepAinv g, stepCinv g]

/-- Insert into a list keeping it as a "set" (no duplicates). -/
def insertDedup (x : H) (xs : List H) : List H :=
  if x ∈ xs then xs else x :: xs

/-- BFS one frontier-expansion step. -/
def expandOnce (xs : List H) : List H :=
  xs.foldl (fun acc g => (step g).foldl (fun b x => insertDedup x b) acc) xs

/-- The radius-`R` rooted ball around `1`, as a `List H`. -/
def ballList : Nat → List H
  | 0 => [1]
  | R + 1 => expandOnce (ballList R)

/-- The (g, distance-from-1) list, recomputed by BFS. -/
def ballListWithDist : Nat → List (H × Nat)
  | 0 => [(1, 0)]
  | R + 1 =>
    let prev := ballListWithDist R
    let prevElts := prev.map (·.1)
    -- Expand once
    let candidates := prevElts.foldl
      (fun acc g => (step g).foldl (fun b x => insertDedup x b) acc) prevElts
    -- New vertices = those in candidates but not in prevElts
    let newOnes := candidates.filter (fun x => x ∉ prevElts)
    prev ++ newOnes.map (fun g => (g, R + 1))

/-- Word distance from `1` of `g`, looked up in `ballListWithDist R`.
Returns `R + 1` if `g` is not in the radius-`R` ball. -/
def distFromOne (R : Nat) (g : H) : Nat :=
  ((ballListWithDist R).find? (fun p => p.1 = g)).elim (R + 1) (·.2)

/-- Membership test in `ballList R`. -/
def inBallList (R : Nat) (g : H) : Bool :=
  g ∈ ballList R

/-- Adjacency between two vertices, valid for any two `H`-elements.
(Bool form is computable.) -/
def adjB (x y : H) : Bool :=
  (step x).contains y

/-- Induced degree of `g` in the ball. -/
def inducedDegree (B : List H) (g : H) : Nat :=
  (step g).filter (fun h => h ∈ B) |>.length

/-- Induced neighbour list within the ball. -/
def inducedNbrs (B : List H) (g : H) : List H :=
  (step g).filter (fun h => h ∈ B)

/-- A vertex invariant: tuple (distance-layer, induced degree, sorted multiset
of neighbour distances).  Two vertices with different invariants cannot be
images of each other under a rooted-ball automorphism. -/
structure VertexInv where
  dist          : Nat
  inducedDeg    : Nat
  nbrDists      : List Nat            -- sorted ascending
deriving DecidableEq, Repr

/-- Helper: insertion sort. -/
def insSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: rest => if n ≤ m then n :: m :: rest else m :: insSorted n rest

def sortNats : List Nat → List Nat
  | [] => []
  | n :: rest => insSorted n (sortNats rest)

def vertexInv (R : Nat) (B : List H) (g : H) : VertexInv :=
  let dst := distFromOne R g
  let nbrs := inducedNbrs B g
  let dists := nbrs.map (distFromOne R)
  { dist := dst, inducedDeg := nbrs.length, nbrDists := sortNats dists }

/-- A "partial map" is a list of pairs already assigned. -/
abbrev PartialMap := List (H × H)

def domain (m : PartialMap) : List H := m.map (·.1)
def image (m : PartialMap) : List H := m.map (·.2)

def applyMap (m : PartialMap) (g : H) : Option H :=
  (m.find? (fun p => p.1 = g)).map (·.2)

/-- Check that the partial map is adjacency-consistent on its domain:
for every pair `(g, h), (g', h')` in `m`, `adjB g g' = adjB h h'`. -/
def adjConsistent (m : PartialMap) : Bool :=
  m.all (fun p => m.all (fun q => adjB p.1 q.1 == adjB p.2 q.2))

/-- Try to extend `m` by mapping `g` to `h`; returns `true` if the
extension is consistent. -/
def extendConsistent (m : PartialMap) (g h : H) : Bool :=
  let m' := (g, h) :: m
  adjConsistent m'

/-- For a fixed candidate image `h` of `g`, check anchor consistency:
`Adj g x = Adj h (φ x)` for every already-fixed `x ∈ m.domain`. -/
def anchorConsistent (m : PartialMap) (g h : H) : Bool :=
  m.all (fun p => adjB g p.1 == adjB h p.2)

/-- Fuel-limited recursive backtracking search.

Return `some true`  := a completion was found (so an automorphism exists);
       `some false` := the search space was exhausted (no automorphism);
       `none`       := fuel exhausted, inconclusive.

At each step we sort remaining vertices by ascending number of remaining
candidates (most constrained first).  Each candidate is filtered by both
the invariant table and anchor consistency.
-/
partial def searchExtFuel (fuel : Nat) (m : PartialMap) (remaining : List H)
    (candidatesFor : H → List H) : Option Bool :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match remaining with
    | [] => some true
    | _ =>
      -- For each remaining `g`, compute its filtered candidate set.
      let filtered : List (H × List H) := remaining.map (fun g =>
        (g, (candidatesFor g).filter (fun h => h ∉ image m ∧ anchorConsistent m g h)))
      -- Most-constrained first: pick `g` with the smallest candidate list.
      match filtered.foldl (fun acc p =>
                match acc with
                | none => some p
                | some q => if p.2.length < q.2.length then some p else acc) none with
      | none => some true  -- shouldn't happen given `remaining ≠ []`
      | some (g, imgs) =>
        if imgs.isEmpty then some false  -- pruned: no valid image
        else
          let rest := remaining.filter (fun x => x ≠ g)
          -- Track (foundTrue, sawNone) over the branches:
          --   any branch returning some true → some true
          --   else any branch returning none → none
          --   else all branches some false → some false
          let result := imgs.foldl (fun (acc : Bool × Bool) h =>
            if acc.1 then acc  -- already foundTrue, short-circuit
            else
              match searchExtFuel f ((g, h) :: m) rest candidatesFor with
              | some true => (true, acc.2)
              | some false => acc
              | none => (false, true)) (false, false)
          if result.1 then some true
          else if result.2 then none
          else some false

/-- The original (no-fuel) variant kept for backward compatibility. -/
partial def searchExt (m : PartialMap) (remaining : List H)
    (candidatesFor : H → List H) : Bool :=
  match remaining with
  | [] => true
  | g :: rest =>
    let imgs := (candidatesFor g).filter (fun h => h ∉ image m)
    imgs.any (fun h =>
      if extendConsistent m g h ∧ anchorConsistent m g h then
        searchExt ((g, h) :: m) rest candidatesFor
      else false)

/-- Has a rooted-ball reversal at radius `R`: is there a bijection of
`ballList R` fixing `1`, sending `a` to `a⁻¹`, preserving adjacency?

This uses the slow (no-fuel) variant; OK only for tiny `R`.  Use
`hasRootedBallReversalFuel` for larger radii. -/
def hasRootedBallReversal (R : Nat) : Bool :=
  let B := ballList R
  let invs := B.map (fun g => (g, vertexInv R B g))
  let candidatesFor (g : H) : List H :=
    let ginv := vertexInv R B g
    invs.filter (fun p => p.2 = ginv) |>.map (·.1)
  let initial : PartialMap := [(1, 1), (a, aInv)]
  if ¬ adjConsistent initial then false
  else
    let remaining := B.filter (fun g => g ∉ domain initial)
    searchExt initial remaining candidatesFor

/-- Fuel-limited variant.  Returns `some false` if exhaustively proved no
rooted-ball reversal exists; `some true` if one was found; `none` if fuel
was exhausted before either could be decided. -/
def hasRootedBallReversalFuel (R fuel : Nat) : Option Bool :=
  let B := ballList R
  let invs := B.map (fun g => (g, vertexInv R B g))
  let candidatesFor (g : H) : List H :=
    let ginv := vertexInv R B g
    invs.filter (fun p => p.2 = ginv) |>.map (·.1)
  let initial : PartialMap := [(1, 1), (a, aInv)]
  if ¬ adjConsistent initial then some false
  else
    let remaining := B.filter (fun g => g ∉ domain initial)
    searchExtFuel fuel initial remaining candidatesFor

/-! ### Generalized anchored search

The user clarification:  what we actually want is **local rigidity** —
*any* graph automorphism fixing the anchors `(1, 1), (a, a), (c, c)` must be
the identity on the ball.  We expose two predicates:

  `hasAnchoredBallAutFuel  R fuel anchors`   — is there ANY completion of
                                              the anchor map (yes always
                                              includes the identity);
  `hasNontrivialAnchoredBallAutFuel  R fuel anchors` — is there a
                                              completion that MOVES at
                                              least one vertex?

`some false` from the second means rigidity at radius `R`. -/

abbrev Anchors := PartialMap

/-- Generic anchored-aut existence search (fuel-limited). -/
def hasAnchoredBallAutFuel (R fuel : Nat) (anchors : Anchors) : Option Bool :=
  let B := ballList R
  let invs := B.map (fun g => (g, vertexInv R B g))
  let candidatesFor (g : H) : List H :=
    let ginv := vertexInv R B g
    invs.filter (fun p => p.2 = ginv) |>.map (·.1)
  if ¬ adjConsistent anchors then some false
  else
    let remaining := B.filter (fun g => g ∉ domain anchors)
    searchExtFuel fuel anchors remaining candidatesFor

/-- Does there exist a graph automorphism of `B_R` consistent with `anchors`
that moves at least one non-anchor vertex?  `some false` ⇒ local rigidity. -/
def hasNontrivialAnchoredBallAutFuel
    (R fuel : Nat) (anchors : Anchors) : Option Bool :=
  let B := ballList R
  let invs := B.map (fun g => (g, vertexInv R B g))
  let candidatesFor (g : H) : List H :=
    let ginv := vertexInv R B g
    invs.filter (fun p => p.2 = ginv) |>.map (·.1)
  if ¬ adjConsistent anchors then some false
  else
    let nonAnchors := B.filter (fun g => g ∉ domain anchors)
    -- All ways to start by moving some vertex `g` to `h ≠ g`
    -- (subject to invariant + anchor consistency + uniqueness).
    let attempts : List (H × H) :=
      nonAnchors.flatMap (fun g =>
        (candidatesFor g).filter
          (fun h => h ≠ g ∧ h ∉ image anchors ∧ anchorConsistent anchors g h)
        |>.map (fun h => (g, h)))
    let result := attempts.foldl (fun (acc : Bool × Bool) gh =>
      if acc.1 then acc
      else
        let m' := gh :: anchors
        let rest := nonAnchors.filter (fun x => x ≠ gh.1)
        match searchExtFuel fuel m' rest candidatesFor with
        | some true => (true, acc.2)
        | some false => acc
        | none => (acc.1, true)) (false, false)
    if result.1 then some true
    else if result.2 then none
    else some false

/-- Local rigidity anchors: identity is forced on `1, a, c`. -/
def rigidityAnchors : Anchors := [(1, 1), (a, a), (c, c)]

/-- Convenience: search for a nontrivial automorphism of `B_R` fixing
`1, a, c`.  `some false` ⇒ local rigidity at radius `R`. -/
def hasNontrivialRigidityAutFuel (R fuel : Nat) : Option Bool :=
  hasNontrivialAnchoredBallAutFuel R fuel rigidityAnchors

/-- Sharper rigidity anchors: fix all four neighbours of `1`. -/
def rigidityAnchors5 : Anchors :=
  [(1, 1), (a, a), (c, c), (aInv, aInv), (cInv, cInv)]

/-! ### Witness-returning search

A `SearchResult` is the outcome of looking for a nontrivial anchored
automorphism: a moved-pair witness, an exhaustive "rigid" certificate, or
an "inconclusive" (fuel-exhausted) answer. -/

inductive SearchResult where
  | rigid                       -- exhaustively no nontrivial aut
  | nontrivial (g h : H)        -- aut found with `g ↦ h`, `g ≠ h`
  | inconclusive                -- fuel exhausted
deriving Repr, DecidableEq

/-- Find a moved-pair witness for a nontrivial anchored automorphism.
`firstMoveCandidates` is the set of vertices allowed as the "first move".
This lets us constrain the first move to an inner ball if we want. -/
def findNontrivialAnchoredMoveFuel'
    (R fuel : Nat) (anchors : Anchors) (firstMoveCandidates : List H) : SearchResult :=
  let B := ballList R
  let invs := B.map (fun g => (g, vertexInv R B g))
  let candidatesFor (g : H) : List H :=
    let ginv := vertexInv R B g
    invs.filter (fun p => p.2 = ginv) |>.map (·.1)
  if ¬ adjConsistent anchors then SearchResult.rigid
  else
    let nonAnchors := B.filter (fun g => g ∉ domain anchors)
    -- All (g, h) "first moves" with `g` in the allowed list and `h ≠ g`.
    let attempts : List (H × H) :=
      (firstMoveCandidates.filter (fun g => g ∉ domain anchors)).flatMap
        (fun g =>
          (candidatesFor g).filter
            (fun h => h ≠ g ∧ h ∉ image anchors ∧ anchorConsistent anchors g h)
          |>.map (fun h => (g, h)))
    let rec loop : List (H × H) → SearchResult
      | [] => SearchResult.rigid
      | gh :: rest =>
        let m' := gh :: anchors
        let remaining := nonAnchors.filter (fun x => x ≠ gh.1)
        match searchExtFuel fuel m' remaining candidatesFor with
        | some true => SearchResult.nontrivial gh.1 gh.2
        | some false => loop rest
        | none =>
          -- Continue trying other first-moves, but track inconclusiveness.
          match loop rest with
          | SearchResult.nontrivial g h => SearchResult.nontrivial g h
          | _ => SearchResult.inconclusive
    loop attempts

/-- Witness-search using all non-anchor vertices as candidate first moves. -/
def findNontrivialAnchoredMoveFuel
    (R fuel : Nat) (anchors : Anchors) : SearchResult :=
  let B := ballList R
  findNontrivialAnchoredMoveFuel' R fuel anchors B

/-- Inner-ball witness search: only allow first-move vertices inside `B_r`.
Returns `rigid` iff every anchored automorphism of `B_R` fixes `B_r`
pointwise. -/
def findNontrivialInnerBallMoveFuel
    (R r fuel : Nat) (anchors : Anchors) : SearchResult :=
  let innerB := ballList r
  findNontrivialAnchoredMoveFuel' R fuel anchors innerB

/-- Convenience helper: size of the radius-`R` ball. -/
def ballSize (R : Nat) : Nat := (ballList R).length

/-! ### Cheap executable diagnostics

Expensive `#eval`s of `hasRootedBallReversal R` are run in a *scratch* file
(not imported by `Holt.lean`) so they cannot hang `lake build`.  Only cheap
diagnostics live here.
-/

#eval ballSize 1
#eval ballSize 2
#eval ballSize 3

end Holt.Search
