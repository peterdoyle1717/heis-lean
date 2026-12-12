/-
# Heisenberg.WordMetric — word-based root red candidates (Phase 4, steps 4A + 4C)

Word-based black-distance certificates, with NO graph/BFS layer.  A point is
at "word distance ≤ r" from the identity iff it is `evalWord w` for some black
word `w : H.Word` with `w.length ≤ r`.  Everything is `Bool`/`List`-valued and
discharged by `native_decide`.  No `Mathlib`, no `Fintype`.

Two enumerations of the radius-4 red sphere at the *root* (identity):

  * **4A** — in the finite quotient `Q n` (n = 5,6,7,8).  `n = 5,6,7` are the
    load-bearing finite certs; `n = 8` is a cross-check of the general case.
  * **4C** — in the infinite integer Heisenberg cover `H`, enumerating only
    over the finitely many word endpoints of length ≤ 4 (NOT over all `q : H`).

The red predicate matches the committed `Heisenberg.Graph.red`: a candidate is
at distance exactly 4 from the identity, and all four of its black neighbours
(`x * a, x * a⁻¹, x * c, x * c⁻¹` — right-multiplication) are at distance
exactly 3.  Black neighbours use right-multiplication, exactly as in
`Graph.blackNeighbors`.

This file `import`s only `Heisenberg.Q` and `Heisenberg.Words`.  The shared
`wordsUpToLength` lives at the `Heisenberg` namespace level so both the `Q` and
`H` sub-namespaces can reuse it.
-/

import Heisenberg.Q
import Heisenberg.Words

namespace Heisenberg

/-- All black words of length `≤ r` (length 0, 1, …, r), over the four-symbol
alphabet `{Ap, Am, Cp, Cm}`.  `H.Word = List H.Step`. -/
def wordsUpToLength (r : Nat) : List H.Word :=
  (List.range (r + 1)).flatMap H.wordsOfLength

/-- Order-insensitive set equality on lists: compare deduped lists by mutual
`BEq`-membership (which also forces equal deduped lengths).  Defined locally to
avoid importing `Graph.lean`. -/
def sameSet [BEq α] (xs ys : List α) : Bool :=
  let xs' := xs.eraseDups
  let ys' := ys.eraseDups
  (xs'.length == ys'.length)
    && xs'.all (ys'.contains ·)
    && ys'.all (xs'.contains ·)

/-! ## 4A — finite quotient `Q n`: word-based root red candidates -/

namespace Q

variable {n : Nat}

/-- Evaluate one black step into `Q n`: `Ap ↦ a`, `Am ↦ a⁻¹`, `Cp ↦ c`,
`Cm ↦ c⁻¹`. -/
def evalStep [NeZero n] : H.Step → Q n
  | H.Step.Ap => a n
  | H.Step.Am => inv (a n)
  | H.Step.Cp => c n
  | H.Step.Cm => inv (c n)

/-- Evaluate a black word into `Q n`.  Same left-product shape as
`H.evalWord`: `evalWord [] = one`, `evalWord (s :: ss) = evalStep s * evalWord
ss`. -/
def evalWord [NeZero n] : H.Word → Q n
  | [] => one n
  | s :: ss => evalStep s * evalWord ss

/-- Endpoints in `Q n` of all black words of length `≤ r`. -/
def qEndpointsUpTo (n : Nat) [NeZero n] (r : Nat) : List (Q n) :=
  (wordsUpToLength r).map evalWord

/-- Word-distance predicate: `x` is reachable by a black word of length `≤ r`. -/
def qDistLe (n : Nat) [NeZero n] (r : Nat) (x : Q n) : Bool :=
  (qEndpointsUpTo n r).contains x

/-- Word-distance equals `r` (for `r ≥ 1`): reachable in `≤ r` but not `≤ r-1`. -/
def qDistEq (n : Nat) [NeZero n] (r : Nat) (x : Q n) : Bool :=
  qDistLe n r x && ! qDistLe n (r - 1) x

/-- The four black neighbours of `x` (right-multiplication by the four black
generators `a, a⁻¹, c, c⁻¹`), matching `Graph.blackNeighbors`. -/
def qBlackNeighbors [NeZero n] (x : Q n) : List (Q n) :=
  [x * a n, x * inv (a n), x * c n, x * inv (c n)]

/-- Root red candidates (word-based), matching the committed `Graph.red`
predicate: distance exactly 4 from the identity, and all four black neighbours
at distance exactly 3.  The endpoint list is deduped so the candidates form a
set. -/
def rootRedCandidates (n : Nat) [NeZero n] : List (Q n) :=
  ((qEndpointsUpTo n 4).eraseDups.filter (fun q => qDistEq n 4 q)).filter
    (fun q => (qBlackNeighbors q).all (fun r => qDistEq n 3 r))

/-! ### Finite certificates

`n = 5,6,7` are the load-bearing finite certs; `n = 8` is a CROSS-CHECK of the
general case.  In each case the word-based root red candidates equal
`{z, z⁻¹}`. -/

theorem root_red_candidates_Q5 :
    sameSet (rootRedCandidates 5) [z 5, inv (z 5)] = true := by native_decide
theorem root_red_candidates_Q6 :
    sameSet (rootRedCandidates 6) [z 6, inv (z 6)] = true := by native_decide
theorem root_red_candidates_Q7 :
    sameSet (rootRedCandidates 7) [z 7, inv (z 7)] = true := by native_decide
-- CROSS-CHECK of the general case (n = 8):
theorem root_red_candidates_Q8 :
    sameSet (rootRedCandidates 8) [z 8, inv (z 8)] = true := by native_decide

end Q

/-! ## 4C — infinite cover `H`: word-based root red enumeration -/

namespace H

/-- `H` has `DecidableEq` (derived) but no `BEq`; add it locally for list
membership / dedup. -/
instance : BEq H := ⟨fun x y => decide (x = y)⟩

/-- Endpoints in `H` of all black words of length `≤ r` (reuses `H.evalWord`). -/
def hEndpointsUpTo (r : Nat) : List H :=
  (wordsUpToLength r).map evalWord

/-- Word-distance predicate in `H`: reachable by a black word of length `≤ r`. -/
def hDistLe (r : Nat) (x : H) : Bool := (hEndpointsUpTo r).contains x

/-- Word-distance equals `r` (for `r ≥ 1`): reachable in `≤ r` but not `≤ r-1`. -/
def hDistEq (r : Nat) (x : H) : Bool := hDistLe r x && ! hDistLe (r - 1) x

/-- The four black neighbours of `x` in `H` (right-multiplication by
`A, A⁻¹, C, C⁻¹`). -/
def hBlackNeighbors (x : H) : List H := [x * A, x * A⁻¹, x * C, x * C⁻¹]

/-- Root red candidates in the infinite cover, enumerated over the finitely
many length-≤4 word endpoints (NOT over all `q : H`): distance exactly 4, all
four black neighbours at distance exactly 3. -/
def redCandidatesInf : List H :=
  ((hEndpointsUpTo 4).eraseDups.filter (fun q => hDistEq 4 q)).filter
    (fun q => (hBlackNeighbors q).all (fun r => hDistEq 3 r))

/-! ### Infinite-cover certificate

The word-based root red candidates in `H` equal `{Z, Z⁻¹}` (`Z⁻¹` is `Z` under
`H`'s `Inv`).  The enumeration ranges over finitely many word ENDPOINTS only. -/

theorem redCandidatesInf_eq :
    sameSet redCandidatesInf [Z, Z⁻¹] = true := by native_decide

end H

end Heisenberg
