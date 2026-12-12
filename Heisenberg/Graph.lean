/-
# Heisenberg.Graph — executable black-graph layer on `Q n` and the red check

The black Cayley graph on `Q n` (right-multiplication by the four black
generators `a, a⁻¹, c, c⁻¹`).  This phase ships the *executable* layer
only — no structural/inductive proofs:

  * `blackNeighbors p` — the four black neighbours of `p`;
  * `ballWithDist p R` — the radius-`≤R` ball around `p`, BFS outward
    from `p`, each vertex paired with its (first-discovered = minimal)
    distance;
  * `dist4 p q` — bounded distance `p → q`, capped at radius 4;
  * `red p q` — the architect's canonical red predicate: `q` is at black
    distance exactly 4 from `p`, and every black neighbour of `q` is at
    distance exactly 3 from `p`;
  * `redNeighbors p` — the radius-4 frontier of `p`, filtered by `red p`;
  * `redCheckAll n` — the decisive fact, quantified over **all** `p`:
    the red-neighbour set of `p` equals `{p · z, p · z⁻¹}`.

`native_decide` discharges `redCheckAll n = true` for `n = 5,6,7,8`.

No `Mathlib`, no `Fintype`.  Set comparisons are order-insensitive via
mutual `BEq`-membership over deduped lists.

### Efficiency note

`dist4 p q` rebuilds the radius-4 ball of `p` on each call, so the
two-argument `red p q` recomputes that ball five times.  Evaluating it
once per ordered pair `(p, q)` over all of `Q n` would rebuild the ball
hundreds of thousands of times.  `redCheckAll` therefore routes through
`redNeighborsFrom`, which builds the ball of `p` **once** and answers
every distance query for that basepoint from the single precomputed
ball.  `redNeighborsFrom (ballWithDist p 4) p` denotes the same set as
`redNeighbors p` — both filter the radius-4 frontier of `p` by the same
distance-4 / neighbours-at-distance-3 condition — so the check is still
exactly "`{q : red p q}` equals `{p · z, p · z⁻¹}`", just computed
without the redundant ball rebuilds.
-/

import Heisenberg.Q

namespace Heisenberg

namespace Q

variable {n : Nat}

/-! ### Black neighbours

The four black generators are `a, a⁻¹, c, c⁻¹`.  Black adjacency is
right-multiplication by a black generator. -/

/-- The four black neighbours of `p` (right-multiplication by the four
black generators `a, a⁻¹, c, c⁻¹`). -/
def blackNeighbors [NeZero n] (p : Q n) : List (Q n) :=
  [p * a n, p * inv (a n), p * c n, p * inv (c n)]

/-- `q` is a black neighbour of `p`. -/
def blackAdj [NeZero n] (p q : Q n) : Bool := (blackNeighbors p).contains q

/-! ### Bounded BFS ball

`ballWithDist p R` computes the radius-`≤R` ball around `p` by BFS
outward from `p`.  Each vertex is paired with its first-discovered
distance, which (BFS layer by layer) is its minimal black distance.  A
vertex is recorded once, at that minimal distance.

`visited` accumulates `(vertex, dist)` pairs already seen; `frontier`
is the current BFS layer (vertices at distance `d`).  We expand the
frontier `R` times.  Newly discovered neighbours (not already in
`visited` and not duplicated within the new layer) form the next
frontier at distance `d+1`. -/

/-- Membership test on the visited-list keys (the vertices). -/
private def seen [NeZero n] (visited : List (Q n × Nat)) (q : Q n) : Bool :=
  visited.any (fun vd => vd.1 == q)

/-- One BFS step: from `visited` and the current `frontier` at distance
`d`, produce the next frontier at distance `d+1` together with the
updated visited list.  Neighbours already seen (in `visited` or earlier
in this same new layer) are dropped, so each vertex is recorded once at
its minimal distance. -/
private def bfsStep [NeZero n]
    (visited : List (Q n × Nat)) (frontier : List (Q n)) (d : Nat) :
    List (Q n × Nat) × List (Q n) :=
  -- candidate next-layer vertices, in discovery order
  let cands := frontier.flatMap blackNeighbors
  -- keep only genuinely-new vertices, deduped within the layer
  let nextLayer : List (Q n) :=
    cands.foldl
      (fun acc q =>
        if seen visited q then acc
        else if acc.contains q then acc
        else acc ++ [q])
      []
  let visited' := visited ++ nextLayer.map (fun q => (q, d + 1))
  (visited', nextLayer)

/-- BFS layers from `p` up to radius `R`.  Returns each reachable
vertex (within radius `R`) paired with its minimal black distance from
`p`.  `p` itself appears at distance `0`. -/
def ballWithDist [NeZero n] (p : Q n) (R : Nat) : List (Q n × Nat) :=
  let rec go (visited : List (Q n × Nat)) (frontier : List (Q n))
      (d : Nat) : Nat → List (Q n × Nat)
    | 0 => visited
    | steps + 1 =>
      let (visited', nextFrontier) := bfsStep visited frontier d
      go visited' nextFrontier (d + 1) steps
  go [(p, 0)] [p] 0 R

/-- Look up a vertex's distance in a precomputed ball. -/
def distInBall [NeZero n] (ball : List (Q n × Nat)) (q : Q n) : Option Nat :=
  (ball.find? (fun vd => vd.1 == q)).map (·.2)

/-- Bounded black distance `p → q`, capped at radius 4: looks up `q` in
the radius-4 ball.  Returns `none` if `q` is not within radius 4. -/
def dist4 [NeZero n] (p q : Q n) : Option Nat :=
  distInBall (ballWithDist p 4) q

/-! ### Red predicate (canonical, architect-ruled)

`red p q` holds iff `q` is at black distance exactly 4 from `p`, and
every one of `q`'s four black neighbours is at distance exactly 3 from
`p`. -/

def red [NeZero n] (p q : Q n) : Bool :=
  (dist4 p q == some 4) && (blackNeighbors q).all (fun r => dist4 p r == some 3)

/-! ### Red neighbours and the decisive check -/

/-- The radius-4 frontier of `p`: vertices at black distance exactly 4. -/
def frontier4 [NeZero n] (p : Q n) : List (Q n) :=
  ((ballWithDist p 4).filter (fun vd => vd.2 == 4)).map (·.1)

/-- Red neighbours of `p`: the radius-4 frontier, filtered by `red p`.
(We filter the frontier, not all of `Q n`.) -/
def redNeighbors [NeZero n] (p : Q n) : List (Q n) :=
  (frontier4 p).filter (fun q => red p q)

/-! ### Ball-sharing evaluation (same set, computed once per basepoint)

These mirror `frontier4` / `red` / `redNeighbors`, but take the
precomputed radius-4 ball of `p`, so the ball is built once per `p`
instead of once per distance query.  By construction the set
`redNeighborsFrom (ballWithDist p 4) p` is identical to `redNeighbors
p`: same frontier, same distance-4 / neighbours-at-distance-3 filter. -/

/-- The radius-4 frontier read off a precomputed ball. -/
def frontier4From [NeZero n] (ball : List (Q n × Nat)) : List (Q n) :=
  (ball.filter (fun vd => vd.2 == 4)).map (·.1)

/-- The red condition on `q`, evaluated against a precomputed ball of
`p`: `q` at distance 4, every black neighbour of `q` at distance 3. -/
def redFrom [NeZero n] (ball : List (Q n × Nat)) (q : Q n) : Bool :=
  (distInBall ball q == some 4)
    && (blackNeighbors q).all (fun r => distInBall ball r == some 3)

/-- Red neighbours of `p`, computed from a precomputed ball of `p`:
the radius-4 frontier filtered by `redFrom ball`. -/
def redNeighborsFrom [NeZero n] (ball : List (Q n × Nat)) : List (Q n) :=
  (frontier4From ball).filter (fun q => redFrom ball q)

/-- Order-insensitive set equality on `List (Q n)`: deduped mutual
`BEq`-membership.  `xs` and `ys` denote the same set iff, after
deduping, each is contained in the other (which also forces equal
deduped lengths). -/
def sameSet [NeZero n] (xs ys : List (Q n)) : Bool :=
  let xs' := xs.eraseDups
  let ys' := ys.eraseDups
  (xs'.length == ys'.length)
    && xs'.all (fun q => ys'.contains q)
    && ys'.all (fun q => xs'.contains q)

/-- The expected red-neighbour set of `p`: `{p · z, p · z⁻¹}`, deduped. -/
def expectedRedSet [NeZero n] (p : Q n) : List (Q n) :=
  [p * z n, p * inv (z n)].eraseDups

/-- The computed red-neighbour set of `p`, deduped — built from the
single radius-4 ball of `p`. -/
def redNeighborsSet [NeZero n] (p : Q n) : List (Q n) :=
  (redNeighborsFrom (ballWithDist p 4)).eraseDups

/-- The decisive per-vertex fact, quantified over **all** `p : Q n`:
the red-neighbour set of `p` equals `{p · z, p · z⁻¹}` (compared as
unordered sets). -/
def redCheckAll (n : Nat) [NeZero n] : Bool :=
  (allQ n).all (fun p => sameSet (redNeighborsSet p) (expectedRedSet p))

/-! ### Verification at `n = 5,6,7,8`

For every `p : Q n`, the set of red neighbours of `p` (distance exactly
4 from `p`, all four black neighbours at distance exactly 3) equals
`{p · z, p · z⁻¹}`.  Discharged by `native_decide`. -/

theorem red_check_Q5 : redCheckAll 5 = true := by native_decide
theorem red_check_Q6 : redCheckAll 6 = true := by native_decide
theorem red_check_Q7 : redCheckAll 7 = true := by native_decide
theorem red_check_Q8 : redCheckAll 8 = true := by native_decide

end Q

end Heisenberg
