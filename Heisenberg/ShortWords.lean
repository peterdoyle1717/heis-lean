/-
# Heisenberg.ShortWords — finite facts about short words in the infinite cover (Phase 4B, step 1)

Finite `native_decide` facts about the endpoints of all black words of length
`≤ 8` in the infinite integer Heisenberg cover `H`.  NO `Q n`, NO `reduce_n`,
NO structural/transfer proof: this file records only `Bool`-valued checks over
the (finite) list of length-`≤8` word endpoints, each discharged by
`native_decide`.

`shortEndpoints` is the list of `evalWord w` for every black word `w` of length
`≤ 8` (87381 = 1 + 4 + 4² + … + 4⁸ entries, with duplicates).

Three checks:

  1. **Coordinate bounds** — every length-`≤8` endpoint has `|i| ≤ 8`, `|j| ≤ 8`.
  2. **Central k-bound** — every CLOSED (`i = 0 ∧ j = 0`) length-`≤8` endpoint
     has `|k| ≤ 4`.
  3. **No short kernel relation at n = 8** — no nontrivial length-`≤8` endpoint
     lies in the n = 8 kernel lattice `N₈ = ⟨(8,0,-1),(0,8,1),(0,0,8)⟩`.

No `Mathlib`, no `Fintype`; `Int`/`Bool`/`List`-valued.
-/

import Heisenberg.WordMetric

namespace Heisenberg.H

/-- Endpoints in `H` of all black words of length `≤ 8`. -/
def shortEndpoints : List H := (Heisenberg.wordsUpToLength 8).map evalWord

/-! ### 1. Coordinate bounds -/

/-- Every length-`≤8` endpoint has `|i| ≤ 8` and `|j| ≤ 8`. -/
def checkCoordBoundsLe8 : Bool :=
  shortEndpoints.all (fun x => decide (-8 ≤ x.i ∧ x.i ≤ 8 ∧ -8 ≤ x.j ∧ x.j ≤ 8))

/-! ### 2. Central k-bound -/

/-- Every CLOSED (`i = 0 ∧ j = 0`) length-`≤8` endpoint has `|k| ≤ 4`. -/
def checkCentralKBoundLe8 : Bool :=
  shortEndpoints.all (fun x => if x.i = 0 ∧ x.j = 0 then decide (-4 ≤ x.k ∧ x.k ≤ 4) else true)

/-! ### 3. No short kernel relation at n = 8

Membership of `(i,j,k)` in `N₈ = ⟨(8,0,-1),(0,8,1),(0,0,8)⟩`:
`i ≡ 0 (mod 8)`, `j ≡ 0 (mod 8)`, and `k + i/8 - j/8 ≡ 0 (mod 8)`.  Uses
`Int.emod`/`Int.ediv` (Euclidean) for a sign-clean `≡ 0` test; for multiples of
8 the Euclidean division is exact. -/
def inKernel8 (x : H) : Bool :=
  (Int.emod x.i 8 == 0) && (Int.emod x.j 8 == 0)
    && (Int.emod (x.k + Int.ediv x.i 8 - Int.ediv x.j 8) 8 == 0)

/-- No nontrivial length-`≤8` endpoint lies in `N₈`: any endpoint in `N₈` must
be the identity `(0,0,0)`. -/
def checkNoKernel8ExceptOne : Bool :=
  shortEndpoints.all (fun x => ! inKernel8 x || x == (1 : H))

/-! ### Theorems -/

theorem shortWords_le8_coord_bounds : checkCoordBoundsLe8 = true := by native_decide
theorem shortWords_le8_central_k_bound : checkCentralKBoundLe8 = true := by native_decide
theorem shortWords_le8_no_kernel8_except_one : checkNoKernel8ExceptOne = true := by native_decide

end Heisenberg.H
