/-
# Extraspecial.N3Sanity — executable sanity check for the n=3 red3 definition

EXPLORATORY ONLY.  Not part of the main theorem chain; not imported by the
`Extraspecial` umbrella.

Purpose (Codex N3-1 packet):
* enumerate the ball of radius ≤ 3 around `1 : X k 3` for `k ∈ {1, 2, 3}`;
* compute `Bool` versions of `blackAdjP`, `distLe`, `distEq`, `degInBall2`,
  `twoStepUnique`, `straight2`, and `red3`;
* check that `red3 1 q` for `q` in ball-3 yields exactly `{Z, invX Z}`.

Run with:
    lake env lean Extraspecial/N3Sanity.lean
-/

import Extraspecial.Basic
import Extraspecial.Algebra
import Extraspecial.Words
import Extraspecial.Graph

namespace Extraspecial
namespace N3Sanity

/-! ### Bool-valued equality on `X k n`

We don't have a `DecidableEq` instance on `X k n` (the `a`, `c` fields are
`Fin k → Fin n` functions, no derived instance).  We compare pointwise over
`List.finRange k`, mirroring the `ShapeNF.beq` pattern in `RedShapeCert.lean`. -/

def xBeq {k n : Nat} (x y : X k n) : Bool :=
  (List.finRange k).all (fun i => decide (x.a i = y.a i) && decide (x.c i = y.c i))
    && decide (x.z = y.z)

/-! ### Enumerating the 4k directed generators -/

def allSteps (k : Nat) : List (Step k) :=
  (List.finRange k).flatMap (fun i =>
    [Step.Ap i, Step.Am i, Step.Cp i, Step.Cm i])

/-! ### Ball enumeration via BFS

`nextRing prev curr` computes the next ring: for each `p ∈ curr` and each step
`s`, the candidate `p * evalStep s`, deduplicated against `prev ++ curr` and
against itself.

`ballUpTo r` returns the list of vertices at distance ≤ `r` from `1`, in BFS
order (innermost ring first).  We dedup conservatively per ring. -/

/-- `removeDupsAgainst seen xs`: drop entries of `xs` that are `xBeq` to
something already in `seen`, also dropping intra-`xs` repeats. -/
def removeDupsAgainst {k n : Nat} (seen : List (X k n)) :
    List (X k n) → List (X k n)
  | [] => []
  | x :: xs =>
    if seen.any (fun y => xBeq x y) then removeDupsAgainst seen xs
    else x :: removeDupsAgainst (x :: seen) xs

def nextRing {k n : Nat} [NeZero n]
    (prev curr : List (X k n)) : List (X k n) :=
  let raw := curr.flatMap (fun p =>
    (allSteps k).map (fun s => p * evalStep s))
  removeDupsAgainst (prev ++ curr) raw

/-- BFS up to radius `r`, returning the list of all reached vertices and the
list of rings (ring 0 = `{1}`, ring 1 = neighbours of 1, etc.). -/
def bfsRings {k n : Nat} [NeZero n] :
    Nat → (List (X k n)) × (List (List (X k n)))
  | 0 => ([1], [[1]])
  | r + 1 =>
    let (seen, rings) := bfsRings (k := k) (n := n) r
    match rings.reverse with
    | [] => (seen, rings)  -- impossible
    | curr :: _ =>
      let prev := seen
      let nxt := nextRing prev curr
      (seen ++ nxt, rings ++ [nxt])

def ballUpTo (k n : Nat) [NeZero n] (r : Nat) : List (X k n) :=
  (bfsRings (k := k) (n := n) r).1

def ringAt (k n : Nat) [NeZero n] (r : Nat) : List (X k n) :=
  let rings := (bfsRings (k := k) (n := n) r).2
  rings.getD r []

/-! ### Bool versions of the graph predicates -/

/-- `blackAdjBool p q := ∃ s, q = p * evalStep s` (Bool). -/
def blackAdjBool {k n : Nat} [NeZero n] (p q : X k n) : Bool :=
  (allSteps k).any (fun s => xBeq q (p * evalStep s))

/-- `distLeBool p q r` via the precomputed ball-at-`p` (we left-translate by
`p`, since the graph is left-Cayley: BFS from `1` and then check `p * b = q`
for some `b` in the ball-at-1; equivalently, BFS from `p`).  For simplicity we
BFS from `p` directly (small graphs). -/
def ballAt {k n : Nat} [NeZero n] (p : X k n) (r : Nat) : List (X k n) :=
  let translated := (ballUpTo k n r).map (fun b => p * b)
  translated

def distLeBool {k n : Nat} [NeZero n] (p q : X k n) (r : Nat) : Bool :=
  (ballAt p r).any (fun v => xBeq v q)

def distEqBool {k n : Nat} [NeZero n] (p q : X k n) (r : Nat) : Bool :=
  match r with
  | 0 => xBeq p q
  | r + 1 => distLeBool p q (r + 1) && !distLeBool p q r

/-! ### `degInBall2`, `twoStepUnique`, `straight2`, `red3` -/

/-- Count of black-neighbours of `q` that lie in ball-2 of `p`. -/
def degInBall2Count {k n : Nat} [NeZero n] (p q : X k n) : Nat :=
  let b2 := ballAt p 2
  ((allSteps k).map (fun s => q * evalStep s)).foldl (fun acc v =>
    if b2.any (fun w => xBeq w v) then acc + 1 else acc) 0

/-- `degInBall2Bool p q := degInBall2Count p q = 2`. -/
def degInBall2Bool {k n : Nat} [NeZero n] (p q : X k n) : Bool :=
  decide (degInBall2Count p q = 2)

/-- Count of "middle" vertices `x` with `p ~ x` and `x ~ q`.  For ball-1 of
`p`, check `blackAdjBool x q`. -/
def twoStepMiddleCount {k n : Nat} [NeZero n] (p q : X k n) : Nat :=
  let b1 := (allSteps k).map (fun s => p * evalStep s)
  -- dedup b1 against itself
  let b1d := removeDupsAgainst [] b1
  (b1d.filter (fun x => blackAdjBool x q)).length

/-- `twoStepUniqueBool p q := twoStepMiddleCount p q = 1`. -/
def twoStepUniqueBool {k n : Nat} [NeZero n] (p q : X k n) : Bool :=
  decide (twoStepMiddleCount p q = 1)

/-- `straight2Bool p q`: distance exactly 2, unique middle, and `degInBall2`
holds. -/
def straight2Bool {k n : Nat} [NeZero n] (p q : X k n) : Bool :=
  distEqBool p q 2 && twoStepUniqueBool p q && degInBall2Bool p q

/-- `red3Bool p q`: there exists a 3-path `p ~ x ~ y ~ q` with
`straight2 p y` and `straight2 q x`. -/
def red3Bool {k n : Nat} [NeZero n] (p q : X k n) : Bool :=
  let b1p := removeDupsAgainst [] ((allSteps k).map (fun s => p * evalStep s))
  let b1q := removeDupsAgainst [] ((allSteps k).map (fun s => q * evalStep s))
  b1p.any (fun x =>
    b1q.any (fun y =>
      blackAdjBool x y
        && straight2Bool p y
        && straight2Bool q x))

/-! ### Reports for `k ∈ {1, 2, 3}`, `n = 3` -/

/-- Candidates for `red3 1 q` in ball-3 around `1`. -/
def red3Candidates (k : Nat) [NeZero (3 : Nat)] : List (X k 3) :=
  let b3 := ballUpTo k 3 3
  b3.filter (fun q => red3Bool (1 : X k 3) q)

/-- Bool: does the candidate list contain `Z k 3`? -/
def containsZ (k : Nat) (cands : List (X k 3)) : Bool :=
  cands.any (fun q => xBeq q (Z k 3))

/-- Bool: does the candidate list contain `invX k 3 (Z k 3)`? -/
def containsZinv (k : Nat) (cands : List (X k 3)) : Bool :=
  cands.any (fun q => xBeq q (invX k 3 (Z k 3)))

/-- Ball-2 candidates for `straight2 1 q`. -/
def straight2Candidates (k : Nat) : List (X k 3) :=
  let b2 := ballUpTo k 3 2
  b2.filter (fun q => straight2Bool (1 : X k 3) q)

/-- Reference set: `{1 * evalStep s * evalStep s : s : Step k}`, deduplicated. -/
def straight2Reference (k : Nat) : List (X k 3) :=
  let raw := (allSteps k).map (fun s =>
    (1 : X k 3) * evalStep s * evalStep s)
  removeDupsAgainst [] raw

/-- Does `straight2 1 _` exactly match `{1 * evalStep s * evalStep s : s}`? -/
def straight2MatchesReference (k : Nat) : Bool :=
  let cands := straight2Candidates k
  let ref := straight2Reference k
  cands.length == ref.length
    && cands.all (fun c => ref.any (fun r => xBeq c r))
    && ref.all (fun r => cands.any (fun c => xBeq r c))

/-! ### `#eval` reports -/

-- Ball sizes.
#eval s!"k=1: |ball ≤ 1| = {(ballUpTo 1 3 1).length}, |ball ≤ 2| = {(ballUpTo 1 3 2).length}, |ball ≤ 3| = {(ballUpTo 1 3 3).length}"
#eval s!"k=2: |ball ≤ 1| = {(ballUpTo 2 3 1).length}, |ball ≤ 2| = {(ballUpTo 2 3 2).length}, |ball ≤ 3| = {(ballUpTo 2 3 3).length}"
#eval s!"k=3: |ball ≤ 1| = {(ballUpTo 3 3 1).length}, |ball ≤ 2| = {(ballUpTo 3 3 2).length}, |ball ≤ 3| = {(ballUpTo 3 3 3).length}"

-- Red3 candidate counts.
#eval s!"k=1: |red3 candidates in ball-3| = {(red3Candidates 1).length}"
#eval s!"k=2: |red3 candidates in ball-3| = {(red3Candidates 2).length}"
#eval s!"k=3: |red3 candidates in ball-3| = {(red3Candidates 3).length}"

-- Z, Z⁻¹ membership in red3 candidates.
#eval s!"k=1: red3 contains Z? {containsZ 1 (red3Candidates 1)}, contains Z⁻¹? {containsZinv 1 (red3Candidates 1)}"
#eval s!"k=2: red3 contains Z? {containsZ 2 (red3Candidates 2)}, contains Z⁻¹? {containsZinv 2 (red3Candidates 2)}"
#eval s!"k=3: red3 contains Z? {containsZ 3 (red3Candidates 3)}, contains Z⁻¹? {containsZinv 3 (red3Candidates 3)}"

-- Straight2 candidate count vs reference.
#eval s!"k=1: |straight2 1 _ in ball-2| = {(straight2Candidates 1).length}, |1*s*s set| = {(straight2Reference 1).length}, match? {straight2MatchesReference 1}"
#eval s!"k=2: |straight2 1 _ in ball-2| = {(straight2Candidates 2).length}, |1*s*s set| = {(straight2Reference 2).length}, match? {straight2MatchesReference 2}"
#eval s!"k=3: |straight2 1 _ in ball-2| = {(straight2Candidates 3).length}, |1*s*s set| = {(straight2Reference 3).length}, match? {straight2MatchesReference 3}"

-- Extra diagnostic: print the (a, c, z)-tuples of red3 candidates, mapped to lists for printable form.
def xRepr {k n : Nat} (x : X k n) : List Nat × List Nat × Nat :=
  ((List.finRange k).map (fun i => (x.a i).val),
   (List.finRange k).map (fun i => (x.c i).val),
   x.z.val)

#eval s!"k=1: red3 candidates = {((red3Candidates 1).map xRepr)}"
#eval s!"k=2: red3 candidates = {((red3Candidates 2).map xRepr)}"
#eval s!"k=3: red3 candidates = {((red3Candidates 3).map xRepr)}"

-- Sanity: print Z and invX Z for reference.
#eval s!"k=1: Z = {xRepr (Z 1 3)}, invX Z = {xRepr (invX 1 3 (Z 1 3))}"
#eval s!"k=2: Z = {xRepr (Z 2 3)}, invX Z = {xRepr (invX 2 3 (Z 2 3))}"
#eval s!"k=3: Z = {xRepr (Z 3 3)}, invX Z = {xRepr (invX 3 3 (Z 3 3))}"

end N3Sanity
end Extraspecial
