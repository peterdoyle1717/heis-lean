/-
# Heisenberg.RedGraph — multiplicity-red criterion via shortest black 8-cycles

Promotes the graph-theoretic multiplicity-red criterion from
`scratch_red8.lean` into the imported codebase.  Enumerates length-4
words over the four black step symbols, isolates simple and geodesic
paths from `1`, and counts internally-disjoint geodesic shortest-8-cycle
pairs by endpoint.

`redEndpointAtOneByMultiplicity e` holds iff there are at least two
unordered internally-disjoint geodesic simple length-4 paths from `1`
to `e`.  The main theorem identifies the endpoints satisfying this
criterion as exactly `{Z⁻¹, Z}`.

No `Mathlib`.  Heavy enumeration is discharged by `native_decide`.
-/

import Heisenberg.RedAdj

namespace Heisenberg

namespace H

/-! ### Path vertices and endpoints -/

/-- Vertices visited along the path from `1` following the steps of `w`,
including both endpoints.  For a length-`n` word this list has `n+1`
entries. -/
def pathVerts (w : Word) : List H :=
  w.scanl (fun x s => x * Step.eval s) 1

/-- Endpoint of the path.  `pathVerts w` is never empty (always starts
with `1`); the `none` branch is unreachable. -/
def endpointOf (w : Word) : H :=
  match (pathVerts w).getLast? with
  | some h => h
  | none   => 1

/-! ### Simple paths and internally-disjoint pair counting -/

/-- Local intersection helper (no Mathlib dependency). -/
def listInter (a b : List H) : List H := a.filter (· ∈ b)

/-- A list is "all distinct" iff `eraseDups` does not change its length. -/
def allDistinct (l : List H) : Bool := l.length = l.eraseDups.length

/-- A length-4 word's path is simple iff its 5 vertices are pairwise distinct. -/
def isSimplePath (w : Word) : Bool := allDistinct (pathVerts w)

/-- The internal vertices of a path (drop first and last entry). -/
def internalVerts (w : Word) : List H :=
  (pathVerts w).tail.dropLast

/-- `u` and `v` end at the same endpoint, both are simple, and their
internal vertices are disjoint. -/
def isCyclePair (u v : Word) : Bool :=
  decide (endpointOf u = endpointOf v) ∧
  isSimplePath u ∧ isSimplePath v ∧
  (listInter (internalVerts u) (internalVerts v)).isEmpty

/-! ### Length-4 path filters -/

/-- Simple length-4 paths from `1`. -/
def simpleWords4 : List Word := words4.filter isSimplePath

/-- Endpoints reachable by a word of length ≤ 3. -/
def reachableShort : List H :=
  let allShort := (wordsOfLength 0).append <|
                  (wordsOfLength 1).append <|
                  (wordsOfLength 2).append <|
                  (wordsOfLength 3)
  (allShort.map endpointOf).eraseDups

/-- A length-4 path is **geodesic** if its endpoint is NOT reachable in
fewer steps. -/
def isGeodesicSimple (w : Word) : Bool :=
  isSimplePath w ∧ ¬ (endpointOf w ∈ reachableShort)

/-- Simple GEODESIC length-4 paths from `1`. -/
def geodesicWords4 : List Word := words4.filter isGeodesicSimple

/-! ### Cycle-pair counting (geodesic) -/

/-- Geodesic groups: list of (endpoint, list of geodesic simple-path
words ending there). -/
def geodesicEndpointGroups : List (H × List Word) :=
  let uniqEndpoints := (geodesicWords4.map endpointOf).eraseDups
  uniqEndpoints.map (fun e =>
    (e, geodesicWords4.filter (fun w => decide (endpointOf w = e))))

/-- For each geodesic endpoint, the **ordered** pairs of distinct words
with disjoint interiors.  Symmetry of `isCyclePair` makes the ordered
count exactly twice the unordered count. -/
def geodesicCyclePairsByEndpoint : List (H × List (Word × Word)) :=
  geodesicEndpointGroups.map (fun ⟨e, ws⟩ =>
    let pairs := ws.flatMap (fun u =>
      ws.filterMap (fun v =>
        if decide (u = v) then none
        else if isCyclePair u v then some (u, v) else none))
    (e, pairs))

/-- Geodesic endpoints with at least one valid 8-cycle pair. -/
def geodesicEndpointsWith8Cycles : List H :=
  (geodesicCyclePairsByEndpoint.filter (fun p => ¬ p.2.isEmpty)).map (·.1)

/-! ### Multiplicity-red criterion -/

/-- Number of **ordered** internally-disjoint pairs of geodesic simple
length-4 paths from `1` to `e`.  If `e` is not a geodesic endpoint,
returns `0`. -/
def orderedPairCountAtOne (e : H) : Nat :=
  ((geodesicCyclePairsByEndpoint.find?
      (fun p => decide (p.1 = e))).map (·.2.length)).getD 0

/-- Number of **unordered** internally-disjoint pairs (ordered count is
twice this). -/
def cyclePairCountAtOne (e : H) : Nat := orderedPairCountAtOne e / 2

/-- Multiplicity-red:  there are at least 2 unordered shortest-8-cycle
pairs through `1` and `e`. -/
def redEndpointAtOneByMultiplicity (e : H) : Prop := 2 ≤ cyclePairCountAtOne e

instance (e : H) : Decidable (redEndpointAtOneByMultiplicity e) := by
  unfold redEndpointAtOneByMultiplicity; infer_instance

/-- All endpoints whose unordered cycle-pair count is `≥ 2`. -/
def multiplicityRedEndpoints : List H :=
  geodesicEndpointsWith8Cycles.filter
    (fun e => decide (redEndpointAtOneByMultiplicity e))

/-! ### Main finite endpoint-list theorem

The endpoints satisfying the multiplicity-red criterion (at least two
unordered internally-disjoint geodesic shortest-8-cycle pairs through
`1`) are exactly `Z⁻¹` and `Z`.  The ordering matches the enumeration
order of `geodesicWords4` (which lists `Z⁻¹` before `Z`). -/

theorem multiplicityRedEndpoints_eq_Z_inv_Z :
    multiplicityRedEndpoints = [Z⁻¹, Z] := by
  native_decide

end H

end Heisenberg
