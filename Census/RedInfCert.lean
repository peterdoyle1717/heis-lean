/-
# Census.RedInfCert — the one `m`-independent cover-side certificate

Implements the G1-APPROVED P3 design (consult `20260611-p3-red17-g1-*`,
items II and III.1–3): the `Bool` word metric on the infinite cover
`H` over the Census word alphabet, and the SINGLE `native_decide`
certificate of the campaign's large-`m` red layer —

    the distance-4 sink set of `H`'s black Cayley graph,
    enumerated over length-≤4 word endpoints, is exactly {Z, Z⁻¹}.

This one finite computation covers ALL census lattices with m ≥ 17 at
once (the structural transfer lives in Census/Red17.lean, which is
the only file importing this one — Census/Basic.lean and
Census/Words.lean stay certificate-free).  The content mirrors the
frozen Heisenberg/WordMetric.lean (`redCandidatesInf_eq`), re-declared
over the Census step alphabet for import isolation.
-/

import Census.Words

namespace Census

open Heisenberg

namespace QC

/-- `H` gets a decide-based `BEq` locally (the frozen instance lives
in the un-imported Heisenberg/WordMetric.lean). -/
instance : BEq H := ⟨fun x y => decide (x = y)⟩

instance : LawfulBEq H where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-- Order-insensitive set equality on lists (local copy of the frozen
WordMetric `sameSet`). -/
def sameSet [BEq α] (xs ys : List α) : Bool :=
  let xs' := xs.eraseDups
  let ys' := ys.eraseDups
  (xs'.length == ys'.length)
    && xs'.all (ys'.contains ·)
    && ys'.all (xs'.contains ·)

/-! ### The `Bool` word metric on the cover -/

/-- Endpoints in `H` of all black words of length `≤ r`. -/
def hEndpointsUpTo (r : Nat) : List H :=
  (wordsUpToLength r).map evalWordH

/-- Cover word-distance `≤ r`. -/
def hDistLe (r : Nat) (x : H) : Bool := (hEndpointsUpTo r).contains x

/-- Cover word-distance exactly `r` (for `r ≥ 1`). -/
def hDistEq (r : Nat) (x : H) : Bool := hDistLe r x && ! hDistLe (r - 1) x

/-- The four black neighbours of `x` in `H`. -/
def hBlackNeighbors (x : H) : List H := [x * H.A, x * H.A⁻¹, x * H.C, x * H.C⁻¹]

/-- Cover root red predicate: the distance-4 sink. -/
def hRootRedPred (x : H) : Bool :=
  hDistEq 4 x && (hBlackNeighbors x).all fun r => hDistEq 3 r

/-- Cover root red candidates, enumerated over the (finite) length-≤4
word endpoints. -/
def redCandidatesInf : List H :=
  ((hEndpointsUpTo 4).eraseDups.filter (fun q => hDistEq 4 q)).filter
    (fun q => (hBlackNeighbors q).all fun r => hDistEq 3 r)

/-! ### THE certificate -/

/-- **The cover-side sink enumeration**: the distance-4 sinks of `H`'s
black Cayley graph are exactly `{Z, Z⁻¹}`.  One finite computation,
`m`-independent; the only `native_decide` in the Census path. -/
theorem redCandidatesInf_eq :
    sameSet redCandidatesInf [H.Z, H.Z⁻¹] = true := by native_decide

/-- **The closed-loop area certificate**: every length-≤8 black word
whose cover endpoint is plane-closed (`i = j = 0`) has central
coordinate in `[-4, 4]`.  The second (and last) `m`-independent cover
certificate (quarry: ShortWords.checkCentralKBoundLe8); consumed in
Census/Red17.lean to kill central kernel elements for all `m ≥ 5`. -/
theorem closedKBound :
    ((wordsUpToLength 8).map evalWordH).all
      (fun x => !(decide (x.i = 0) && decide (x.j = 0))
        || decide (-4 ≤ x.k ∧ x.k ≤ 4)) = true := by native_decide

/-! ### Pair extraction (AllP port) -/

/-- If `sameSet xs [a, b]` holds, membership in `xs` is exactly being
`a` or `b`. -/
theorem mem_of_sameSet_pair {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (a b x : α) (h : sameSet xs [a, b] = true) :
    x ∈ xs ↔ x = a ∨ x = b := by
  unfold sameSet at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have hfwd := h.1.2
  have hback := h.2
  rw [List.all_eq_true] at hfwd hback
  constructor
  · intro hx
    have hx' : x ∈ xs.eraseDups := List.mem_eraseDups.mpr hx
    have hc := hfwd x hx'
    rw [List.contains_eq_mem, decide_eq_true_iff] at hc
    have : x ∈ ([a, b] : List α) := List.mem_eraseDups.mp hc
    rcases List.mem_cons.mp this with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_singleton.mp h2)
  · intro hx
    have hmem2 : x ∈ ([a, b] : List α) := by
      rcases hx with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_singleton_self x)
    have hx' : x ∈ ([a, b] : List α).eraseDups := List.mem_eraseDups.mpr hmem2
    have hc := hback x hx'
    rw [List.contains_eq_mem, decide_eq_true_iff] at hc
    exact List.mem_eraseDups.mp hc

end QC

end Census
