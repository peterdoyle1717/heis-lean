import Extraspecial.RedShapeCert
import Extraspecial.RedShapeSound
import Extraspecial.HalfTransitive

/-!
# Extraspecial.RedRoot — cert-unpacking helpers (packet 7c6a)

Self-contained.  No Mathlib.  Core Lean 4 only.  No `native_decide`, no `sorry`.

This file is the FIRST sub-packet of 7c6 (root red gate).  It exposes the 16
shape red certificates from `Extraspecial.RedShapeCert` as reusable lemmas:

* **`activeRank` bounds.**  `1 ≤ activeRank k` (for `NeZero k`) and
  `activeRank k ≤ 8`.

* **Per-`m` cert dispatchers.**  A single `m`-parameterized theorem that
  `interval_cases m`-dispatches over `m ∈ {1,…,8}` and applies the matching
  `shape_root_red_inf_m{M}_cert` / `shape_root_red_small_m{M}_cert`.

* **`sameSet` unpacking.**  From `sameSet A [shapeZ, shapeZinv] = true` we extract
  both directions: every element of `A` is `shapeZ` or `shapeZinv`, and conversely
  both central elements lie in `A`.

* **Filter-condition unpacking.**  `mem_shapeRedCandidatesInf_iff` and
  `mem_shapeRedCandidatesMod_iff` expose the underlying `filter` predicate so
  later packets can reason on the per-candidate condition without re-unfolding
  the definition every time.

All theorems here are pure Lean (no `native_decide`); they consume the 16
existing certificates from `RedShapeCert.lean`.  The axiom footprint of any
theorem reachable from these helpers therefore includes
`Lean.ofReduceBool` / `Lean.ofReduceNat` from the underlying certs — which is
the intended (and Codex-approved) trust base for this packet.
-/

namespace Extraspecial

/-! ## Part 1 — `activeRank` bounds -/

/-- `activeRank k = min k 8` is at least `1` when `k ≠ 0`. -/
theorem activeRank_pos {k : Nat} [NeZero k] : 1 ≤ activeRank k := by
  unfold activeRank
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  exact Nat.le_min.mpr ⟨hk, by decide⟩

/-- `activeRank k = min k 8` is always at most `8`. -/
theorem activeRank_le_8 (k : Nat) : activeRank k ≤ 8 := by
  unfold activeRank
  exact Nat.min_le_right k 8

/-! ## Part 2 — Per-`m` cert dispatchers

Combine the 8 named `shape_root_red_inf_m{M}_cert` lemmas into one
`m`-parameterized theorem dispatched on `m ∈ {1,…,8}` via `interval_cases`.
Similarly for the 8 named `shape_root_red_small_m{M}_cert` lemmas.

DESIGN CHOICE.  The mod-cert statements use a per-`m` helper `def`
`shapeSmallM{M}Check : Bool` of the form
  `(List.range' 5 12).all (fun n => sameSet (shapeRedCandidatesModFromCover m n E4 E3 E2) …)`
with the cover endpoint lists `E4 E3 E2 := shapeEndpointsUpTo m {4,3,2}` `let`-bound
locally.  By definitional equality, `shapeRedCandidatesMod m n` unfolds to
`shapeRedCandidatesModFromCover m n (shapeEndpointsUpTo m 4) (shapeEndpointsUpTo m 3)
(shapeEndpointsUpTo m 2)`, so the cert's body is the same `Bool` expression as the
desired statement.  We extract a single `(m, n)` instance via `unfold` and
`List.all_eq_true` applied to the membership `n ∈ List.range' 5 12`.

Path chosen: state the mod dispatcher in the `shapeRedCandidatesMod m n` (wrapper)
form — this is what downstream packets actually want, and the `unfold`
equality reduces it to the `FromCover` cert form without intermediate lemmas. -/

theorem sameSet_inf_cert (m : Nat) (hm : 1 ≤ m) (hm8 : m ≤ 8) :
    sameSet (shapeRedCandidatesInf m) [shapeZ, shapeZinv] = true := by
  match m, hm, hm8 with
  | 1, _, _ => exact shape_root_red_inf_m1_cert
  | 2, _, _ => exact shape_root_red_inf_m2_cert
  | 3, _, _ => exact shape_root_red_inf_m3_cert
  | 4, _, _ => exact shape_root_red_inf_m4_cert
  | 5, _, _ => exact shape_root_red_inf_m5_cert
  | 6, _, _ => exact shape_root_red_inf_m6_cert
  | 7, _, _ => exact shape_root_red_inf_m7_cert
  | 8, _, _ => exact shape_root_red_inf_m8_cert

/-- Helper: from `(List.range' 5 12).all P = true` and `5 ≤ n ≤ 16`, extract `P n = true`. -/
private theorem all_range'_5_12_apply {P : Nat → Bool}
    (hall : (List.range' 5 12).all P = true) {n : Nat} (hn5 : 5 ≤ n) (hn16 : n ≤ 16) :
    P n = true := by
  rw [List.all_eq_true] at hall
  apply hall
  -- mem_range' : m ∈ range' s n step ↔ ∃ i < n, m = s + step * i.
  -- With s=5, n=12, step=1: ∃ i < 12, n = 5 + i.  Take i = n - 5.
  rw [List.mem_range']
  refine ⟨n - 5, ?_, ?_⟩
  · omega
  · omega

/-- Per-`m` mod cert dispatcher: combines the 8 named `shape_root_red_small_m{M}_cert`
lemmas (each a `(List.range' 5 12).all (…)` cert) into a single statement
parameterized by both `m ∈ {1,…,8}` and `n ∈ {5,…,16}`.  The `shapeRedCandidatesMod
m n` wrapper unfolds (defeq) to the `FromCover` form used inside the certs. -/
theorem sameSet_mod_cert (m n : Nat) (hm : 1 ≤ m) (hm8 : m ≤ 8)
    (hn5 : 5 ≤ n) (hn16 : n ≤ 16) :
    sameSet (shapeRedCandidatesMod m n)
        [shapeZ.reduceMod n, shapeZinv.reduceMod n] = true := by
  -- Convert wrapper to FromCover (definitional unfolding).
  show sameSet
      (shapeRedCandidatesModFromCover m n
        (shapeEndpointsUpTo m 4) (shapeEndpointsUpTo m 3) (shapeEndpointsUpTo m 2))
      [shapeZ.reduceMod n, shapeZinv.reduceMod n] = true
  match m, hm, hm8 with
  | 1, _, _ =>
    exact all_range'_5_12_apply (P := fun n =>
        sameSet (shapeRedCandidatesModFromCover 1 n
          (shapeEndpointsUpTo 1 4) (shapeEndpointsUpTo 1 3) (shapeEndpointsUpTo 1 2))
          [shapeZ.reduceMod n, shapeZinv.reduceMod n])
      shape_root_red_small_m1_cert hn5 hn16
  | 2, _, _ =>
    exact all_range'_5_12_apply (P := fun n =>
        sameSet (shapeRedCandidatesModFromCover 2 n
          (shapeEndpointsUpTo 2 4) (shapeEndpointsUpTo 2 3) (shapeEndpointsUpTo 2 2))
          [shapeZ.reduceMod n, shapeZinv.reduceMod n])
      shape_root_red_small_m2_cert hn5 hn16
  | 3, _, _ =>
    exact all_range'_5_12_apply (P := fun n =>
        sameSet (shapeRedCandidatesModFromCover 3 n
          (shapeEndpointsUpTo 3 4) (shapeEndpointsUpTo 3 3) (shapeEndpointsUpTo 3 2))
          [shapeZ.reduceMod n, shapeZinv.reduceMod n])
      shape_root_red_small_m3_cert hn5 hn16
  | 4, _, _ =>
    exact all_range'_5_12_apply (P := fun n =>
        sameSet (shapeRedCandidatesModFromCover 4 n
          (shapeEndpointsUpTo 4 4) (shapeEndpointsUpTo 4 3) (shapeEndpointsUpTo 4 2))
          [shapeZ.reduceMod n, shapeZinv.reduceMod n])
      shape_root_red_small_m4_cert hn5 hn16
  | 5, _, _ =>
    exact all_range'_5_12_apply (P := fun n =>
        sameSet (shapeRedCandidatesModFromCover 5 n
          (shapeEndpointsUpTo 5 4) (shapeEndpointsUpTo 5 3) (shapeEndpointsUpTo 5 2))
          [shapeZ.reduceMod n, shapeZinv.reduceMod n])
      shape_root_red_small_m5_cert hn5 hn16
  | 6, _, _ =>
    exact all_range'_5_12_apply (P := fun n =>
        sameSet (shapeRedCandidatesModFromCover 6 n
          (shapeEndpointsUpTo 6 4) (shapeEndpointsUpTo 6 3) (shapeEndpointsUpTo 6 2))
          [shapeZ.reduceMod n, shapeZinv.reduceMod n])
      shape_root_red_small_m6_cert hn5 hn16
  | 7, _, _ =>
    exact all_range'_5_12_apply (P := fun n =>
        sameSet (shapeRedCandidatesModFromCover 7 n
          (shapeEndpointsUpTo 7 4) (shapeEndpointsUpTo 7 3) (shapeEndpointsUpTo 7 2))
          [shapeZ.reduceMod n, shapeZinv.reduceMod n])
      shape_root_red_small_m7_cert hn5 hn16
  | 8, _, _ =>
    exact all_range'_5_12_apply (P := fun n =>
        sameSet (shapeRedCandidatesModFromCover 8 n
          (shapeEndpointsUpTo 8 4) (shapeEndpointsUpTo 8 3) (shapeEndpointsUpTo 8 2))
          [shapeZ.reduceMod n, shapeZinv.reduceMod n])
      shape_root_red_small_m8_cert hn5 hn16

/-! ## Part 3 — `sameSet` unpacking

`sameSet A B = A.all (fun x => B.any (beq x)) && B.all (fun y => A.any (beq y))`.
With `B = [shapeZ, shapeZinv]` (resp. `[shapeZ.reduceMod n, shapeZinv.reduceMod n]`),
each direction is a concrete unpacking.
-/

/-- Generic unpacking of `sameSet A [b₁, b₂]` in the forward direction: every
element of `A` is `b₁` or `b₂`.  The `[b₁, b₂].any (beq x)` evaluates to
`x.beq b₁ || x.beq b₂`, which `eq_of_beq` converts to `x = b₁ ∨ x = b₂`. -/
private theorem sameSet_pair_forward
    {A : List ShapeNF} {b₁ b₂ : ShapeNF}
    (h : sameSet A [b₁, b₂] = true) {x : ShapeNF} (hx : x ∈ A) :
    x = b₁ ∨ x = b₂ := by
  unfold sameSet at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hfwd, _⟩ := h
  rw [List.all_eq_true] at hfwd
  have hxb : [b₁, b₂].any (ShapeNF.beq x) = true := hfwd x hx
  -- [b₁, b₂].any (beq x) unfolds to beq x b₁ || (beq x b₂ || false) = beq x b₁ || beq x b₂.
  simp only [List.any_cons, List.any_nil, Bool.or_false] at hxb
  rw [Bool.or_eq_true] at hxb
  rcases hxb with h1 | h2
  · exact Or.inl (ShapeNF.eq_of_beq h1)
  · exact Or.inr (ShapeNF.eq_of_beq h2)

/-- Generic unpacking of `sameSet A [b₁, b₂]` in the reverse direction: both
`b₁` and `b₂` lie in `A`. -/
private theorem sameSet_pair_reverse
    {A : List ShapeNF} {b₁ b₂ : ShapeNF}
    (h : sameSet A [b₁, b₂] = true) :
    b₁ ∈ A ∧ b₂ ∈ A := by
  unfold sameSet at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, hrev⟩ := h
  rw [List.all_eq_true] at hrev
  refine ⟨?_, ?_⟩
  · have hb1 : [b₁, b₂].any (ShapeNF.beq b₁) = true ∨ True := Or.inr trivial
    have h1 : A.any (ShapeNF.beq b₁) = true :=
      hrev b₁ (by simp)
    rw [List.any_eq_true] at h1
    obtain ⟨e, he_mem, he_beq⟩ := h1
    have he_eq : b₁ = e := ShapeNF.eq_of_beq he_beq
    rw [he_eq]; exact he_mem
  · have h2 : A.any (ShapeNF.beq b₂) = true :=
      hrev b₂ (by simp)
    rw [List.any_eq_true] at h2
    obtain ⟨e, he_mem, he_beq⟩ := h2
    have he_eq : b₂ = e := ShapeNF.eq_of_beq he_beq
    rw [he_eq]; exact he_mem

/-! ### Inf variant -/

/-- From `x ∈ shapeRedCandidatesInf m` (with `1 ≤ m ≤ 8`), conclude
`x = shapeZ ∨ x = shapeZinv`.  Uses `sameSet_inf_cert m hm hm8`. -/
theorem mem_shapeRedCandidatesInf_of_cert {m : Nat} (hm : 1 ≤ m) (hm8 : m ≤ 8)
    {x : ShapeNF} (hx : x ∈ shapeRedCandidatesInf m) :
    x = shapeZ ∨ x = shapeZinv :=
  sameSet_pair_forward (sameSet_inf_cert m hm hm8) hx

/-- `shapeZ` lies in `shapeRedCandidatesInf m` (for `1 ≤ m ≤ 8`). -/
theorem shapeZ_mem_shapeRedCandidatesInf {m : Nat} (hm : 1 ≤ m) (hm8 : m ≤ 8) :
    shapeZ ∈ shapeRedCandidatesInf m :=
  (sameSet_pair_reverse (sameSet_inf_cert m hm hm8)).1

/-- `shapeZinv` lies in `shapeRedCandidatesInf m` (for `1 ≤ m ≤ 8`). -/
theorem shapeZinv_mem_shapeRedCandidatesInf {m : Nat} (hm : 1 ≤ m) (hm8 : m ≤ 8) :
    shapeZinv ∈ shapeRedCandidatesInf m :=
  (sameSet_pair_reverse (sameSet_inf_cert m hm hm8)).2

/-! ### Mod variant -/

/-- From `x ∈ shapeRedCandidatesMod m n` (with `1 ≤ m ≤ 8`, `5 ≤ n ≤ 16`),
conclude `x = shapeZ.reduceMod n ∨ x = shapeZinv.reduceMod n`. -/
theorem mem_shapeRedCandidatesMod_of_cert {m n : Nat} (hm : 1 ≤ m) (hm8 : m ≤ 8)
    (hn5 : 5 ≤ n) (hn16 : n ≤ 16) {x : ShapeNF} (hx : x ∈ shapeRedCandidatesMod m n) :
    x = shapeZ.reduceMod n ∨ x = shapeZinv.reduceMod n := by
  -- shapeRedCandidatesMod m n unfolds to FromCover; sameSet_mod_cert is stated
  -- on the wrapper, so its forward unpacking applies directly.
  exact sameSet_pair_forward (sameSet_mod_cert m n hm hm8 hn5 hn16) hx

/-- `shapeZ.reduceMod n` lies in `shapeRedCandidatesMod m n`. -/
theorem shapeZ_reduceMod_mem_shapeRedCandidatesMod {m n : Nat} (hm : 1 ≤ m)
    (hm8 : m ≤ 8) (hn5 : 5 ≤ n) (hn16 : n ≤ 16) :
    shapeZ.reduceMod n ∈ shapeRedCandidatesMod m n :=
  (sameSet_pair_reverse (sameSet_mod_cert m n hm hm8 hn5 hn16)).1

/-- `shapeZinv.reduceMod n` lies in `shapeRedCandidatesMod m n`. -/
theorem shapeZinv_reduceMod_mem_shapeRedCandidatesMod {m n : Nat} (hm : 1 ≤ m)
    (hm8 : m ≤ 8) (hn5 : 5 ≤ n) (hn16 : n ≤ 16) :
    shapeZinv.reduceMod n ∈ shapeRedCandidatesMod m n :=
  (sameSet_pair_reverse (sameSet_mod_cert m n hm hm8 hn5 hn16)).2

/-! ## Part 4 — filter-condition unpacking

`shapeRedCandidatesInf m = E4.filter P` where `E4 = shapeEndpointsUpTo m 4` and
`P x = shapeDistEqInfIn E4 E3 x && (activeSteps m).all (fun s => shapeDistEqInfIn E3 E2 (mul x s.eval))`.
The `iff` below exposes both halves directly. -/

/-- Membership in `shapeRedCandidatesInf m`: `x` is a length-≤4 canonical endpoint
satisfying the `=4` distance check and, for every active step, the `=3` distance
check on `mul x s.eval`. -/
theorem mem_shapeRedCandidatesInf_iff (m : Nat) (x : ShapeNF) :
    x ∈ shapeRedCandidatesInf m ↔
      x ∈ shapeEndpointsUpTo m 4 ∧
      shapeDistEqInfIn (shapeEndpointsUpTo m 4) (shapeEndpointsUpTo m 3) x = true ∧
      (activeSteps m).all (fun s =>
        shapeDistEqInfIn (shapeEndpointsUpTo m 3) (shapeEndpointsUpTo m 2)
          (ShapeNF.mul x s.eval)) = true := by
  unfold shapeRedCandidatesInf
  rw [List.mem_filter]
  constructor
  · rintro ⟨hmem, hcond⟩
    rw [Bool.and_eq_true] at hcond
    exact ⟨hmem, hcond.1, hcond.2⟩
  · rintro ⟨hmem, h1, h2⟩
    refine ⟨hmem, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨h1, h2⟩

/-- Membership in `shapeRedCandidatesMod m n`: `x` is the canonicalized
reduction-mod-`n` of a length-≤4 canonical endpoint, satisfying the `=4` mod-`n`
distance check and, for every active step, the `=3` mod-`n` distance check on
`mul x s.eval` (reduced+canonicalized again inside `shapeDistEqModIn`). -/
theorem mem_shapeRedCandidatesMod_iff (m n : Nat) (x : ShapeNF) :
    x ∈ shapeRedCandidatesMod m n ↔
      x ∈ (shapeEndpointsUpTo m 4).map (fun y => (y.reduceMod n).canon) ∧
      shapeDistEqModIn
        ((shapeEndpointsUpTo m 4).map (fun y => (y.reduceMod n).canon))
        ((shapeEndpointsUpTo m 3).map (fun y => (y.reduceMod n).canon))
        n x = true ∧
      (activeSteps m).all (fun s =>
        shapeDistEqModIn
          ((shapeEndpointsUpTo m 3).map (fun y => (y.reduceMod n).canon))
          ((shapeEndpointsUpTo m 2).map (fun y => (y.reduceMod n).canon))
          n (ShapeNF.mul x s.eval)) = true := by
  -- shapeRedCandidatesMod m n unfolds (defeq) to shapeRedCandidatesModFromCover m n
  -- (shapeEndpointsUpTo m 4) (shapeEndpointsUpTo m 3) (shapeEndpointsUpTo m 2),
  -- which is M4.filter (...) with M4/M3/M2 the let-bound reduced endpoint lists.
  show x ∈ shapeRedCandidatesModFromCover m n
        (shapeEndpointsUpTo m 4) (shapeEndpointsUpTo m 3) (shapeEndpointsUpTo m 2) ↔ _
  unfold shapeRedCandidatesModFromCover
  rw [List.mem_filter]
  constructor
  · rintro ⟨hmem, hcond⟩
    rw [Bool.and_eq_true] at hcond
    exact ⟨hmem, hcond.1, hcond.2⟩
  · rintro ⟨hmem, h1, h2⟩
    refine ⟨hmem, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨h1, h2⟩

/-! ## Part 5 — Central endpoint descent (packet 7c6b)

When `shapeEndpointInfOfWord w = shapeZ` (resp. `shapeZinv`), we want to descend
to the actual equality `evalWord k n w = Z k n` (resp. `invX (Z k n)`).  Likewise
for the mod variants with hypothesis `shapeEndpointModOfWord n w = shapeZ.reduceMod n`
(resp. `shapeZinv.reduceMod n`).

The crux is a **central canon descent helper**: from `x.canon = ⟨0, 0, z₀⟩`,
conclude `x.a = 0`, `x.c = 0` (so `interpNF x` is centrally-canonical too).  Then
`interpNF (eval sw) = ⟨0, 0, (eval sw).z⟩`, and the actual evaluation follows from
`encodeWord_eval_correspondence` + `reduce_evalWord` + `reduce_Z` (inf) / a small
mod adjustment using `lift_reduce_interpNF_eq_interpNF_reduceMod`.

The four targets all use `w.length ≤ 4` for API alignment with red candidate
witnesses (the inf variant only requires `≤ 8`; we accept the tighter bound). -/

/-! ### Tiny pair-list infrastructure (length and membership)

`canon_nonzeroPairs_eq` and `sortPairs_perm` from RedShapeSound are `private` to
that file, so we re-derive the two facts we need (length preservation and
membership preservation of `sortPairs`) directly from the defs. -/

/-- `insertPair p xs` has length `xs.length + 1`. -/
private theorem length_insertPair (p : Int × Int) :
    ∀ xs : List (Int × Int), (insertPair p xs).length = xs.length + 1
  | [] => rfl
  | q :: qs => by
    unfold insertPair
    by_cases h : pairLe p q = true
    · rw [if_pos h]; rfl
    · rw [if_neg h]
      show (q :: insertPair p qs).length = (q :: qs).length + 1
      rw [List.length_cons, length_insertPair p qs, List.length_cons]

/-- `sortPairs xs` has the same length as `xs`. -/
private theorem length_sortPairs :
    ∀ xs : List (Int × Int), (sortPairs xs).length = xs.length
  | [] => rfl
  | p :: ps => by
    show (insertPair p (sortPairs ps)).length = (p :: ps).length
    rw [length_insertPair, length_sortPairs ps, List.length_cons]

/-- Membership in `insertPair p xs`: either equal to `p`, or already in `xs`. -/
private theorem mem_insertPair {p q : Int × Int} :
    ∀ {xs : List (Int × Int)}, q ∈ insertPair p xs ↔ q = p ∨ q ∈ xs
  | [] => by
    show q ∈ [p] ↔ q = p ∨ q ∈ ([] : List (Int × Int))
    constructor
    · intro h
      exact Or.inl (List.mem_singleton.mp h)
    · intro h
      cases h with
      | inl heq => exact List.mem_singleton.mpr heq
      | inr hmem => exact absurd hmem (List.not_mem_nil)
  | r :: rs => by
    unfold insertPair
    by_cases hpr : pairLe p r = true
    · rw [if_pos hpr]
      show q ∈ p :: r :: rs ↔ q = p ∨ q ∈ r :: rs
      constructor
      · intro h
        cases List.mem_cons.mp h with
        | inl heq => exact Or.inl heq
        | inr hin =>
          cases List.mem_cons.mp hin with
          | inl heqr => exact Or.inr (List.mem_cons.mpr (Or.inl heqr))
          | inr hin_rs => exact Or.inr (List.mem_cons.mpr (Or.inr hin_rs))
      · intro h
        cases h with
        | inl heq => exact List.mem_cons.mpr (Or.inl heq)
        | inr hin => exact List.mem_cons.mpr (Or.inr hin)
    · rw [if_neg hpr]
      show q ∈ r :: insertPair p rs ↔ q = p ∨ q ∈ r :: rs
      rw [List.mem_cons, @mem_insertPair p q rs, List.mem_cons]
      constructor
      · intro h
        cases h with
        | inl heq => exact Or.inr (Or.inl heq)
        | inr h2 =>
          cases h2 with
          | inl heq => exact Or.inl heq
          | inr hmem => exact Or.inr (Or.inr hmem)
      · intro h
        cases h with
        | inl heq => exact Or.inr (Or.inl heq)
        | inr h2 =>
          cases h2 with
          | inl heqr => exact Or.inl heqr
          | inr hmem => exact Or.inr (Or.inr hmem)

/-- Membership in `sortPairs xs` is equivalent to membership in `xs`. -/
private theorem mem_sortPairs {q : Int × Int} :
    ∀ {xs : List (Int × Int)}, q ∈ sortPairs xs ↔ q ∈ xs
  | [] => Iff.rfl
  | p :: ps => by
    show q ∈ insertPair p (sortPairs ps) ↔ q ∈ p :: ps
    rw [@mem_insertPair p q (sortPairs ps), @mem_sortPairs q ps, List.mem_cons]

/-! ### Central canon descent helper -/

/-- **Central canon descent.**  If `x.canon = ⟨fun _ => 0, fun _ => 0, z₀⟩`
(a *centrally-canonical* shape: all horizontal coordinates zero), then `x` itself
has `x.a ≡ 0` and `x.c ≡ 0`.  (Equivalently, `x = ⟨0, 0, x.z⟩`, with
`x.z = z₀` by canon's z-preservation.)

Reasoning: the filtered nonzero pair list of `shapeZ`-like shapes is empty.
`canon` populates the first `(sortPairs nz).length` labels of the result with
nonzero pairs and the rest with `(0, 0)`.  If `canon x = central` (with empty
filtered list), then `nz` must be empty too — otherwise the very first sorted
entry would be a nonzero pair, but the canon's first coordinate is `0`. -/
private theorem central_canon_zero_pairs {x : ShapeNF} {z₀ : Int}
    (h : x.canon = ⟨fun _ => 0, fun _ => 0, z₀⟩) :
    (∀ l : Fin 8, x.a l = 0) ∧ (∀ l : Fin 8, x.c l = 0) := by
  -- Local abbreviation for the filtered nonzero pair list of x.
  let nz : List (Int × Int) :=
    ((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
      (fun p => decide (p ≠ (0, 0)))
  have hnz_def : nz = ((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
      (fun p => decide (p ≠ (0, 0))) := rfl
  -- Goal reduces to: nz = []. Then for any l, (x.a l, x.c l) is NOT in nz, hence is (0,0).
  suffices hnz : nz = [] by
    have hall : ∀ l : Fin 8, (x.a l, x.c l) = ((0 : Int), (0 : Int)) := by
      intro l
      -- by_cases on decidable equality of the pair to (0,0).
      by_cases hne : (x.a l, x.c l) = ((0 : Int), (0 : Int))
      · exact hne
      · exfalso
        have hmem_map : (x.a l, x.c l) ∈ (List.finRange 8).map (fun l => (x.a l, x.c l)) :=
          List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩
        have hmem_nz : (x.a l, x.c l) ∈ nz := by
          rw [hnz_def, List.mem_filter]
          exact ⟨hmem_map, decide_eq_true hne⟩
        rw [hnz] at hmem_nz
        exact absurd hmem_nz (List.not_mem_nil)
    refine ⟨fun l => ?_, fun l => ?_⟩
    · have hp := hall l
      have : (x.a l, x.c l).1 = ((0 : Int), (0 : Int)).1 := by rw [hp]
      exact this
    · have hp := hall l
      have : (x.a l, x.c l).2 = ((0 : Int), (0 : Int)).2 := by rw [hp]
      exact this
  -- Establish nz = []. Suppose nz nonempty; derive contradiction.
  by_cases hneq : nz = []
  · exact hneq
  · -- nz ≠ [], derive contradiction.
    exfalso
    have h_nz_pos : 0 < nz.length := by
      cases hnz_case : nz with
      | nil => exact absurd hnz_case hneq
      | cons _ _ => simp [List.length_cons]
    have h_sorted_pos : 0 < (sortPairs nz).length := by
      rw [length_sortPairs]; exact h_nz_pos
    -- sortPairs nz [0]? = some (sortPairs nz)[0].
    have h_get : (sortPairs nz)[0]? = some ((sortPairs nz)[0]'h_sorted_pos) :=
      List.getElem?_eq_getElem h_sorted_pos
    -- x.canon.a ⟨0,_⟩ = (sortPairs nz)[0].1 (from canon def + h_get).
    have h0_lt : 0 < 8 := by decide
    have h_canon_a : x.canon.a ⟨0, h0_lt⟩ = ((sortPairs nz)[0]'h_sorted_pos).1 := by
      show (match (sortPairs nz)[(⟨0, h0_lt⟩ : Fin 8).val]? with
              | some p => p.1
              | none => 0) = ((sortPairs nz)[0]'h_sorted_pos).1
      rw [h_get]
    have h_canon_c : x.canon.c ⟨0, h0_lt⟩ = ((sortPairs nz)[0]'h_sorted_pos).2 := by
      show (match (sortPairs nz)[(⟨0, h0_lt⟩ : Fin 8).val]? with
              | some p => p.2
              | none => 0) = ((sortPairs nz)[0]'h_sorted_pos).2
      rw [h_get]
    -- h : x.canon = ⟨0, 0, z₀⟩, so x.canon.a ⟨0,_⟩ = 0 and x.canon.c ⟨0,_⟩ = 0.
    have h_a0 : x.canon.a ⟨0, h0_lt⟩ = 0 := by rw [h]
    have h_c0 : x.canon.c ⟨0, h0_lt⟩ = 0 := by rw [h]
    -- Combine: (sortPairs nz)[0].1 = 0 and .2 = 0, so [0] = (0, 0).
    have hp1 : ((sortPairs nz)[0]'h_sorted_pos).1 = 0 := by rw [← h_canon_a, h_a0]
    have hp2 : ((sortPairs nz)[0]'h_sorted_pos).2 = 0 := by rw [← h_canon_c, h_c0]
    have hp_zero : ((sortPairs nz)[0]'h_sorted_pos) = ((0 : Int), (0 : Int)) :=
      Prod.ext hp1 hp2
    -- But (sortPairs nz)[0] ∈ sortPairs nz, hence ∈ nz, hence satisfies the filter (≠ (0,0)).
    have h_mem_sorted : ((sortPairs nz)[0]'h_sorted_pos) ∈ sortPairs nz :=
      List.getElem_mem _
    rw [mem_sortPairs] at h_mem_sorted
    -- h_mem_sorted : (sortPairs nz)[0] ∈ nz.  Use hnz_def at the definitional level.
    have h_mem_filter : ((sortPairs nz)[0]'h_sorted_pos) ∈
        ((List.finRange 8).map (fun l => (x.a l, x.c l))).filter
          (fun p => decide (p ≠ (0, 0))) := h_mem_sorted
    rw [List.mem_filter] at h_mem_filter
    have h_nonzero : decide (((sortPairs nz)[0]'h_sorted_pos) ≠ ((0 : Int), (0 : Int))) = true :=
      h_mem_filter.2
    rw [hp_zero] at h_nonzero
    exact absurd h_nonzero (by decide)

/-- Canon preserves `z`: by definition (the third field is just `x.z`). -/
private theorem canon_z (x : ShapeNF) : x.canon.z = x.z := rfl

/-! ### Central canon → interpNF helper -/

/-- **Central canon → interpNF.**  If `x.canon = ⟨0, 0, z₀⟩` is a centrally-
canonical shape, then `env.interpNF x = ⟨0, 0, z₀⟩` (matching the same H value
under the canonical embedding).  Combines `central_canon_zero_pairs` (descent
of a/c to zero functions) with canon's z-preservation. -/
private theorem central_canon_to_interpNF {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {x : ShapeNF} {z₀ : Int}
    (h : x.canon = ⟨fun _ => 0, fun _ => 0, z₀⟩) :
    env.interpNF x = ⟨fun _ => 0, fun _ => 0, z₀⟩ := by
  obtain ⟨ha_zero, hc_zero⟩ := central_canon_zero_pairs h
  have hz : x.z = z₀ := by
    have := canon_z x
    rw [h] at this
    exact this.symm
  apply H.ext
  · funext j
    show sumFinInt 8 (fun i => if env.toIndex8 i = j then x.a i else 0) = (0 : Int)
    apply sumFinInt_eq_zero
    intro i
    rw [ha_zero i]
    by_cases hi : env.toIndex8 i = j
    · rw [if_pos hi]
    · rw [if_neg hi]
  · funext j
    show sumFinInt 8 (fun i => if env.toIndex8 i = j then x.c i else 0) = (0 : Int)
    apply sumFinInt_eq_zero
    intro i
    rw [hc_zero i]
    by_cases hi : env.toIndex8 i = j
    · rw [if_pos hi]
    · rw [if_neg hi]
  · show x.z = z₀; exact hz

/-- If `x.canon = shapeZ`, then `env.interpNF x = H.Z k`. -/
private theorem interpNF_of_canon_eq_shapeZ {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {x : ShapeNF} (h : x.canon = shapeZ) :
    env.interpNF x = H.Z k := by
  have h' : x.canon = ⟨fun _ => 0, fun _ => 0, 1⟩ := by rw [h]; rfl
  exact central_canon_to_interpNF env h'

/-- If `x.canon = shapeZinv`, then `env.interpNF x = H.inv (H.Z k)`. -/
private theorem interpNF_of_canon_eq_shapeZinv {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {x : ShapeNF} (h : x.canon = shapeZinv) :
    env.interpNF x = H.inv (H.Z k) := by
  have h' : x.canon = ⟨fun _ => 0, fun _ => 0, -1⟩ := by rw [h]; rfl
  rw [H.inv_Z]
  exact central_canon_to_interpNF env h'

/-! ### Inf target theorems -/

/-- **Inf central descent (Z direction).**  If `w` has length ≤ 4 and its
infinite shape endpoint is `shapeZ`, then `evalWord k n w = Z k n`. -/
theorem shapeEndpointInf_eq_shapeZ_actual
    {k n : Nat} [NeZero k] [NeZero n] {w : Word k}
    (hw : w.length ≤ 4)
    (h : shapeEndpointInfOfWord w = shapeZ) :
    evalWord k n w = Z k n := by
  have hw8 : w.length ≤ 8 := Nat.le_trans hw (by decide)
  obtain ⟨sw, data, hcount, henc, _hlen, _hactive, _, hinterpNF⟩ :=
    encodeWord_eval_correspondence w hw8
  -- shapeEndpointInfOfWord w = (eval sw).canon (via henc).
  rw [shapeEndpointInfOfWord_eq henc] at h
  -- h : (eval sw).canon = shapeZ.  Apply the central helper.
  have hH : (data.toShapeEnv hcount).interpNF (ShapeWord.eval sw) = H.Z k :=
    interpNF_of_canon_eq_shapeZ (data.toShapeEnv hcount) h
  -- hinterpNF : interpNF (eval sw) = H.evalWord w.
  rw [hinterpNF] at hH
  -- Now evalWord k n w = reduce k n (H.evalWord w) = reduce k n (H.Z k) = Z k n.
  calc evalWord k n w
      = reduce k n (H.evalWord w) := (reduce_evalWord k n w).symm
    _ = reduce k n (H.Z k) := by rw [hH]
    _ = Z k n := reduce_Z k n

/-- **Inf central descent (Zinv direction).**  If `w` has length ≤ 4 and its
infinite shape endpoint is `shapeZinv`, then `evalWord k n w = invX k n (Z k n)`. -/
theorem shapeEndpointInf_eq_shapeZinv_actual
    {k n : Nat} [NeZero k] [NeZero n] {w : Word k}
    (hw : w.length ≤ 4)
    (h : shapeEndpointInfOfWord w = shapeZinv) :
    evalWord k n w = invX k n (Z k n) := by
  have hw8 : w.length ≤ 8 := Nat.le_trans hw (by decide)
  obtain ⟨sw, data, hcount, henc, _hlen, _hactive, _, hinterpNF⟩ :=
    encodeWord_eval_correspondence w hw8
  rw [shapeEndpointInfOfWord_eq henc] at h
  have hH : (data.toShapeEnv hcount).interpNF (ShapeWord.eval sw) = H.inv (H.Z k) :=
    interpNF_of_canon_eq_shapeZinv (data.toShapeEnv hcount) h
  rw [hinterpNF] at hH
  calc evalWord k n w
      = reduce k n (H.evalWord w) := (reduce_evalWord k n w).symm
    _ = reduce k n (H.inv (H.Z k)) := by rw [hH]
    _ = invX k n (reduce k n (H.Z k)) := reduce_inv k n (H.Z k)
    _ = invX k n (Z k n) := by rw [reduce_Z]

/-! ### Mod target theorems

The mod variants are slightly more involved: the hypothesis is at the
`reduceMod n` canon level.  Strategy: apply `central_canon_zero_pairs` to
`(eval sw).reduceMod n` (the canon of which equals `shapeZ.reduceMod n`, also
a centrally-zero shape).  This gives `(eval sw).reduceMod n` has `a ≡ 0`,
`c ≡ 0`.  Then `env.interpNF ((eval sw).reduceMod n) = ⟨0, 0, ·⟩`, and
`lift_reduce_interpNF_eq_interpNF_reduceMod` translates this to
`lift (reduce k n (env.interpNF (eval sw))) = ⟨0, 0, ·⟩`.  Applying `reduce`
again (via `reduce_lift`) yields `reduce k n (env.interpNF (eval sw)) = Z k n`
(resp. `invX (Z k n)`). -/

/-- The foldr `(0).ediv n` carries sum to 0 (used for both shapeZ and shapeZinv). -/
private theorem foldr_zero_ediv (n : Nat) :
    (List.finRange 8).foldr (fun (_ : Fin 8) acc => Int.ediv (0 : Int) n + acc) 0 = 0 := by
  have h_zero_ediv : Int.ediv (0 : Int) (n : Int) = 0 := Int.zero_ediv _
  have h_eq : (fun (_ : Fin 8) acc => Int.ediv (0 : Int) n + acc)
            = (fun (_ : Fin 8) acc => (0 : Int) + acc) := by
    funext i acc; rw [h_zero_ediv]
  rw [h_eq]
  induction (List.finRange 8) with
  | nil => rfl
  | cons x xs ih =>
    show (0 : Int) + xs.foldr (fun (_ : Fin 8) acc => 0 + acc) 0 = 0
    rw [ih]; rfl

/-- For any centrally-canonical shape `y = ⟨0, 0, z₀⟩`, `y.reduceMod n` is
also centrally canonical, with `z`-coordinate `z₀.emod n`.  Used to unfold
`shapeZ.reduceMod n` and `shapeZinv.reduceMod n` to their concrete form. -/
private theorem central_reduceMod (n : Nat) (z₀ : Int) :
    (⟨fun _ => 0, fun _ => 0, z₀⟩ : ShapeNF).reduceMod n
      = ⟨fun _ => 0, fun _ => 0, z₀.emod n⟩ := by
  unfold ShapeNF.reduceMod
  apply ShapeNF.ext
  · intro i; show Int.emod (0 : Int) (n : Int) = 0; exact Int.zero_emod _
  · intro i; show Int.emod (0 : Int) (n : Int) = 0; exact Int.zero_emod _
  · show Int.emod (z₀
          + (List.finRange 8).foldr (fun i acc => Int.ediv (0 : Int) n + acc) 0
          - (List.finRange 8).foldr (fun i acc => Int.ediv (0 : Int) n + acc) 0) n
       = z₀.emod n
    rw [foldr_zero_ediv n]
    show (z₀ + 0 - 0).emod (n : Int) = z₀.emod (n : Int)
    have : z₀ + 0 - 0 = z₀ := by omega
    rw [this]

/-- `shapeZ.reduceMod n` is centrally canonical: `⟨fun _ => 0, fun _ => 0, (1 : Int).emod n⟩`. -/
private theorem shapeZ_reduceMod_central (n : Nat) :
    shapeZ.reduceMod n = ⟨fun _ => 0, fun _ => 0, (1 : Int).emod n⟩ :=
  central_reduceMod n 1

/-- `shapeZinv.reduceMod n` is centrally canonical: `⟨0, 0, (-1 : Int).emod n⟩`. -/
private theorem shapeZinv_reduceMod_central (n : Nat) :
    shapeZinv.reduceMod n = ⟨fun _ => 0, fun _ => 0, (-1 : Int).emod n⟩ :=
  central_reduceMod n (-1)

/-- `reduce k n ⟨0, 0, z₀⟩ = ⟨0, 0, intToFin n z₀⟩` for `n ≥ 1`. -/
private theorem reduce_central (k n : Nat) [NeZero n] (z₀ : Int) :
    reduce k n ⟨fun _ => 0, fun _ => 0, z₀⟩
      = ⟨fun _ => 0, fun _ => 0, intToFin n z₀⟩ := by
  show ({a := fun i => intToFin n (0 : Int), c := fun i => intToFin n (0 : Int),
         z := intToFin n (z₀ + sumFinInt k (fun i => (0 : Int).ediv n)
                              - sumFinInt k (fun i => (0 : Int).ediv n))} : X k n)
       = ⟨fun _ => 0, fun _ => 0, intToFin n z₀⟩
  apply X.ext
  · funext i; exact intToFin_zero n
  · funext i; exact intToFin_zero n
  · have h0 : sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun _ => Int.zero_ediv _)
    rw [h0]; show intToFin n (z₀ + 0 - 0) = intToFin n z₀
    have hz : z₀ + 0 - 0 = z₀ := by omega
    rw [hz]

/-- `intToFin n (Int.emod m n) = intToFin n m` (emod is idempotent for intToFin). -/
private theorem intToFin_emod_self (n : Nat) [NeZero n] (m : Int) :
    intToFin n (m.emod n) = intToFin n m := by
  apply Fin.ext
  rw [intToFin_val, intToFin_val]
  congr 1
  exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)

/-- `intToFin n (Int.emod 1 n) = (1 : Fin n)`. -/
private theorem intToFin_emod_one (n : Nat) [NeZero n] :
    intToFin n ((1 : Int).emod n) = (1 : Fin n) := by
  rw [intToFin_emod_self]; exact intToFin_one n

/-- `intToFin n (Int.emod (-1) n)` equals the `z`-value of `reduce k n (H.inv (H.Z k))`,
which is the `z`-value of `invX k n (Z k n)`. -/
private theorem reduce_central_inv (k n : Nat) [NeZero n] :
    reduce k n ⟨fun _ => 0, fun _ => 0, (-1 : Int).emod n⟩ = invX k n (Z k n) := by
  -- invX k n (Z k n) = reduce k n (H.inv (lift (Z k n))).  But we use the
  -- explicit chain reduce_inv ∘ reduce_Z via H.inv_Z applied to H.Z k.
  have h1 : reduce k n (H.Z k) = Z k n := reduce_Z k n
  have h2 : reduce k n (H.inv (H.Z k)) = invX k n (Z k n) := by
    rw [reduce_inv, h1]
  -- H.inv (H.Z k) = ⟨0, 0, -1⟩ by H.inv_Z.
  rw [← h2, H.inv_Z]
  -- Goal: reduce k n ⟨0, 0, (-1).emod n⟩ = reduce k n ⟨0, 0, -1⟩.
  rw [reduce_central, reduce_central, intToFin_emod_self]

/-- **Mod central descent skeleton.**  Common machinery for both mod variants:
from `((eval sw).reduceMod n).canon = ⟨0, 0, z₀⟩` (a centrally-canonical mod
shape), derive `reduce k n (env.interpNF (eval sw)) = reduce k n ⟨0, 0, z₀⟩`.
Then the variant theorems just identify the concrete RHS. -/
private theorem reduce_interpNF_eval_of_central_reduceMod
    {k n : Nat} [NeZero k] [NeZero n] {sw : ShapeWord} {data : EnvData k}
    {hcount : data.count ≤ activeRank k} {z₀ : Int}
    (hactive : ShapeWord.Active (activeRank k) sw)
    (h : ((ShapeWord.eval sw).reduceMod n).canon = ⟨fun _ => 0, fun _ => 0, z₀⟩) :
    reduce k n ((data.toShapeEnv hcount).interpNF (ShapeWord.eval sw))
      = reduce k n ⟨fun _ => 0, fun _ => 0, z₀⟩ := by
  -- env.interpNF ((eval sw).reduceMod n) = ⟨0, 0, z₀⟩ via central_canon_to_interpNF.
  have hinterp_reduce :
      (data.toShapeEnv hcount).interpNF ((ShapeWord.eval sw).reduceMod n)
        = ⟨fun _ => 0, fun _ => 0, z₀⟩ :=
    central_canon_to_interpNF (data.toShapeEnv hcount) h
  -- lift (reduce (env.interpNF (eval sw))) = env.interpNF ((eval sw).reduceMod n).
  have hactive_eval : ShapeNF.activeSupport (activeRank k) (ShapeWord.eval sw) :=
    ShapeWord.eval_activeSupport hactive
  have hbridge :
      lift (reduce k n ((data.toShapeEnv hcount).interpNF (ShapeWord.eval sw)))
        = (data.toShapeEnv hcount).interpNF ((ShapeWord.eval sw).reduceMod n) :=
    lift_reduce_interpNF_eq_interpNF_reduceMod (data.toShapeEnv hcount) hactive_eval
  rw [hinterp_reduce] at hbridge
  have := congrArg (reduce k n) hbridge
  rwa [reduce_lift] at this

/-- **Mod central descent (Z direction).**  If `w` has length ≤ 4 and its mod-`n`
shape endpoint is `shapeZ.reduceMod n`, then `evalWord k n w = Z k n`. -/
theorem shapeEndpointMod_eq_shapeZ_actual
    {k n : Nat} [NeZero k] [NeZero n] {w : Word k}
    (hw : w.length ≤ 4)
    (h : shapeEndpointModOfWord n w = shapeZ.reduceMod n) :
    evalWord k n w = Z k n := by
  have hw8 : w.length ≤ 8 := Nat.le_trans hw (by decide)
  obtain ⟨sw, data, hcount, henc, _hlen, hactive, _, hinterpNF⟩ :=
    encodeWord_eval_correspondence w hw8
  rw [shapeEndpointModOfWord_eq henc] at h
  rw [shapeZ_reduceMod_central] at h
  have hreduced := reduce_interpNF_eval_of_central_reduceMod (hcount := hcount) hactive h
  rw [reduce_central, intToFin_emod_one] at hreduced
  rw [hinterpNF, reduce_evalWord] at hreduced
  exact hreduced

/-- **Mod central descent (Zinv direction).**  If `w` has length ≤ 4 and its
mod-`n` shape endpoint is `shapeZinv.reduceMod n`, then
`evalWord k n w = invX k n (Z k n)`. -/
theorem shapeEndpointMod_eq_shapeZinv_actual
    {k n : Nat} [NeZero k] [NeZero n] {w : Word k}
    (hw : w.length ≤ 4)
    (h : shapeEndpointModOfWord n w = shapeZinv.reduceMod n) :
    evalWord k n w = invX k n (Z k n) := by
  have hw8 : w.length ≤ 8 := Nat.le_trans hw (by decide)
  obtain ⟨sw, data, hcount, henc, _hlen, hactive, _, hinterpNF⟩ :=
    encodeWord_eval_correspondence w hw8
  rw [shapeEndpointModOfWord_eq henc] at h
  rw [shapeZinv_reduceMod_central] at h
  have hreduced := reduce_interpNF_eval_of_central_reduceMod (hcount := hcount) hactive h
  rw [reduce_central_inv] at hreduced
  rw [hinterpNF, reduce_evalWord] at hreduced
  exact hreduced

/-! ## Part 7 — root red forward (packet 7c6c)

The forward direction of the root-red gate: every black `redPred`-neighbour of
`1` lands on the central pair `{Z k n, invX k n (Z k n)}`.

Strategy: extract a length-≤4 word `wq` from the `distLe k n 1 4 q` half of
`redPred`, split on `n ≤ 16`, apply the matching shape transfer lemma
(`actual_redPred_to_shapeRed_inf_large` for `17 ≤ n`,
`actual_redPred_to_shapeRed_mod` otherwise), use the cert dispatcher
(`mem_shapeRedCandidates{Inf,Mod}_of_cert`) to reduce the candidate set to the
two central shapes, then use the central-descent lemmas
(`shapeEndpoint{Inf,Mod}_eq_shape{Z,Zinv}_actual`) to identify
`evalWord k n wq` as either `Z k n` or `invX k n (Z k n)`.  Rewriting `q`
yields the disjunction. -/

/-- **Root red forward.**  If `q` is a black `redPred`-neighbour of `1` in
`X k n` (with `5 ≤ n`, `k ≠ 0`, `n ≠ 0`), then `q` is one of the two central
elements `Z k n` or `invX k n (Z k n)`.

This is the forward half of the root-red gate.  It says the shape red
certificates fully characterize the red-set at the origin: only the centre
appears. -/
theorem root_red_forward {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    {q : X k n} (hred : redPred k n 1 q) :
    q = Z k n ∨ q = invX k n (Z k n) := by
  -- Step 1: extract the length-≤4 word witnessing distLe k n 1 4 q.
  obtain ⟨wq, hwq, hq_raw⟩ := hred.1.1
  -- hq_raw : q = (1 : X k n) * evalWord k n wq.  Normalize to q = evalWord k n wq.
  rw [one_mul_X] at hq_raw
  have hq : q = evalWord k n wq := hq_raw
  -- Step 2: branch on n ≤ 16.
  by_cases hsmall : n ≤ 16
  · -- Small branch: 5 ≤ n ≤ 16.  Use the mod-variant transfer.
    have hcand_b :
        (shapeRedCandidatesMod (activeRank k) n).contains
            (shapeEndpointModOfWord n wq) = true :=
      actual_redPred_to_shapeRed_mod hwq hq hred
    have hcand : shapeEndpointModOfWord n wq
        ∈ shapeRedCandidatesMod (activeRank k) n :=
      (ShapeNF.contains_eq_true_iff_mem).mp hcand_b
    have hdisj := mem_shapeRedCandidatesMod_of_cert
        activeRank_pos (activeRank_le_8 k) hn hsmall hcand
    rcases hdisj with hZ | hZinv
    · -- shapeEndpointModOfWord n wq = shapeZ.reduceMod n.
      have hval : evalWord k n wq = Z k n :=
        shapeEndpointMod_eq_shapeZ_actual hwq hZ
      exact Or.inl (by rw [hq, hval])
    · -- shapeEndpointModOfWord n wq = shapeZinv.reduceMod n.
      have hval : evalWord k n wq = invX k n (Z k n) :=
        shapeEndpointMod_eq_shapeZinv_actual hwq hZinv
      exact Or.inr (by rw [hq, hval])
  · -- Large branch: 17 ≤ n.  Use the inf-variant transfer.
    have hlarge : 17 ≤ n := by omega
    have hcand_b :
        (shapeRedCandidatesInf (activeRank k)).contains
            (shapeEndpointInfOfWord wq) = true :=
      actual_redPred_to_shapeRed_inf_large hlarge hwq hq hred
    have hcand : shapeEndpointInfOfWord wq
        ∈ shapeRedCandidatesInf (activeRank k) :=
      (ShapeNF.contains_eq_true_iff_mem).mp hcand_b
    have hdisj := mem_shapeRedCandidatesInf_of_cert
        activeRank_pos (activeRank_le_8 k) hcand
    rcases hdisj with hZ | hZinv
    · -- shapeEndpointInfOfWord wq = shapeZ.
      have hval : evalWord k n wq = Z k n :=
        shapeEndpointInf_eq_shapeZ_actual hwq hZ
      exact Or.inl (by rw [hq, hval])
    · -- shapeEndpointInfOfWord wq = shapeZinv.
      have hval : evalWord k n wq = invX k n (Z k n) :=
        shapeEndpointInf_eq_shapeZinv_actual hwq hZinv
      exact Or.inr (by rw [hq, hval])

/-! ## Part 8 — reverse root red (packet 7c6d)

The reverse direction of the root-red gate: `Z k n` and `invX k n (Z k n)` both
satisfy `redPred k n 1`.

Strategy (uniform cert-route — NOT explicit length-3 enumeration):

* **Block-permutation fix points.** `permX ρ` (the rank-`k` block-relabel
  automorphism) fixes `Z k n` and `invX k n (Z k n)` because both are central
  (`a = c = 0`, only `z` nonzero). The `BlackAut` form `blockPermAut k n ρ`
  inherits this and preserves `distEq` (`maps_distEq_iff`).

* **Witness words → shape endpoints.** From `evalWord_comm0`, the word
  `[Ap 0, Cp 0, Am 0, Cm 0]` evaluates to `Z k n`. Via
  `encodeWord_eval_correspondence` + `interpNF_shapeZ` (which sends `shapeZ` to
  `H.Z k`) + `canon_eq_of_interpNF_eq`, its inf shape endpoint canonicalises to
  `shapeZ`. Same chain for `[Cp 0, Ap 0, Cm 0, Am 0]` → `invX k n (Z k n)` →
  `shapeZinv`.

* **Root distEq via shape cert.** `shapeZ ∈ shapeRedCandidatesInf m` (via
  `shapeZ_mem_shapeRedCandidatesInf`); by `mem_shapeRedCandidatesInf_iff`,
  `shapeDistEqInfIn E4 E3 shapeZ = true`, i.e. `shapeDistEqInf m 4 shapeZ`.
  Apply `shapeDistEq_to_actual_distEq_inf` with `wq = w_Z` to get
  `distEq k n 1 4 (Z k n)`. Same for mod when `5 ≤ n ≤ 16`.

* **Per-step distEq via shape cert + block permutation.** For each `s : Step k`
  with `s = Ap i / Am i / Cp i / Cm i`, use `blockPermAut (moveToZero i)`
  (which fixes `Z`/`invX Z` and sends block-0 step to block-`i` step) to reduce
  to the four block-0 cases. For each block-0 actual step (e.g. `Step.Ap 0`),
  the appended word `w_Z ++ [Step.Ap 0]` of length 5 has inf shape endpoint
  equal to `(mul shapeZ (ShapeStep.Ap 0).eval).canon` (proved via the same
  `interpNF`-equality bridge using `interpNF_mul_step_active_right`). The
  per-step cert fact extracted from the neighbour `all` then transfers via
  `shapeDistEq_to_actual_distEq_inf` to give the desired actual distEq 3.
  Mod variant parallels.

The shape cert is unconditional in `m` (`1 ≤ m ≤ 8`) for inf and parameterised
by `n ∈ {5,…,16}` for mod, so the inf branch covers `17 ≤ n` and the mod
branch covers `5 ≤ n ≤ 16`. -/

/-! ### Block-permutation fix points for `Z k n` and `invX k n (Z k n)` -/

/-- **`permX ρ` fixes `Z k n`.**  `Z k n = ⟨0, 0, 1⟩` has all-zero horizontal
coordinates; the relabelled `a (ρ.invFun ·) = 0` and `c (ρ.invFun ·) = 0`; the
`z` is unchanged. -/
theorem permX_Z (k n : Nat) [NeZero n] (ρ : IndexPerm k) :
    permX k n ρ (Z k n) = Z k n := by
  rw [permX_eq]
  apply X.ext
  · funext i; rfl
  · funext i; rfl
  · rfl

/-- **`permX ρ` fixes `invX k n (Z k n)`.**  From `permX_inv` and `permX_Z`. -/
theorem permX_invX_Z (k n : Nat) [NeZero n] (ρ : IndexPerm k) :
    permX k n ρ (invX k n (Z k n)) = invX k n (Z k n) := by
  rw [permX_inv, permX_Z]

/-- **`blockPermAut` fixes `Z k n`.** -/
theorem blockPermAut_Z (k n : Nat) [NeZero n] (ρ : IndexPerm k) :
    (blockPermAut k n ρ).toFun (Z k n) = Z k n :=
  permX_Z k n ρ

/-- **`blockPermAut` fixes `invX k n (Z k n)`.** -/
theorem blockPermAut_invX_Z (k n : Nat) [NeZero n] (ρ : IndexPerm k) :
    (blockPermAut k n ρ).toFun (invX k n (Z k n)) = invX k n (Z k n) :=
  permX_invX_Z k n ρ

/-- **`blockPermAut` fixes `1 : X k n`.** -/
theorem blockPermAut_one (k n : Nat) [NeZero n] (ρ : IndexPerm k) :
    (blockPermAut k n ρ).toFun (1 : X k n) = 1 :=
  permX_one k n ρ

/-! ### Shape endpoint of the central commutator word

We show `shapeEndpointInfOfWord [Ap 0, Cp 0, Am 0, Cm 0] = shapeZ` (and similarly
for the mod variant) via the `interpNF`-equality bridge: the encoded shape word
interprets to `H.Z k` (by `evalWord_comm0`), and `shapeZ.interpNF` is also
`H.Z k`, so the canons agree by `canon_eq_of_interpNF_eq`.  Same idea for
`[Cp 0, Ap 0, Cm 0, Am 0]` → `shapeZinv`. -/

/-- The witness word for `Z k n`: `[Ap 0, Cp 0, Am 0, Cm 0]`. -/
private def wZ (k : Nat) [NeZero k] : Word k :=
  [Step.Ap (0 : Fin k), Step.Cp 0, Step.Am 0, Step.Cm 0]

/-- The witness word for `invX k n (Z k n)`: `[Cp 0, Ap 0, Cm 0, Am 0]`. -/
private def wZinv (k : Nat) [NeZero k] : Word k :=
  [Step.Cp (0 : Fin k), Step.Ap 0, Step.Cm 0, Step.Am 0]

/-- `wZ` has length 4. -/
private theorem wZ_length (k : Nat) [NeZero k] : (wZ k).length = 4 := rfl

/-- `wZinv` has length 4. -/
private theorem wZinv_length (k : Nat) [NeZero k] : (wZinv k).length = 4 := rfl

/-- `evalWord k n (wZ k) = Z k n`. -/
private theorem evalWord_wZ (k n : Nat) [NeZero k] [NeZero n] :
    evalWord k n (wZ k) = Z k n :=
  evalWord_comm0 k n

/-- `evalWord k n (wZinv k) = invX k n (Z k n)`. -/
private theorem evalWord_wZinv (k n : Nat) [NeZero k] [NeZero n] :
    evalWord k n (wZinv k) = invX k n (Z k n) :=
  evalWord_comm0_inv k n

/-- `shapeZ.activeSupport m` for any `m`. -/
private theorem shapeZ_activeSupport (m : Nat) : shapeZ.activeSupport m := by
  intro i _; exact ⟨rfl, rfl⟩

/-- `shapeZinv.activeSupport m` for any `m`. -/
private theorem shapeZinv_activeSupport (m : Nat) : shapeZinv.activeSupport m := by
  intro i _; exact ⟨rfl, rfl⟩

/-- **Shape endpoint of `wZ`: equals `shapeZ`.**

We use the `interpNF` bridge: `(eval sw_wZ).interpNF = H.evalWord (wZ k) = H.Z k`
(by `evalWord_comm0` at the H-level via `interpNF_encodeWord` correspondence),
while `shapeZ.interpNF = H.Z k` (by `interpNF_shapeZ`).  Then
`canon_eq_of_interpNF_eq` gives `(eval sw_wZ).canon = shapeZ.canon = shapeZ`. -/
private theorem shapeEndpointInfOfWord_wZ (k : Nat) [NeZero k] :
    shapeEndpointInfOfWord (wZ k) = shapeZ := by
  have hw_len : (wZ k).length ≤ 8 := by rw [wZ_length]; omega
  obtain ⟨sw, data, hcount, henc, _hlen, hactive, _, hinterpNF⟩ :=
    encodeWord_eval_correspondence (wZ k) hw_len
  -- H.evalWord (wZ k) = H.Z k from evalWord_comm0's H-version.
  have hH : H.evalWord (wZ k) = H.Z k := H.evalWord_comm0
  rw [hH] at hinterpNF
  -- hinterpNF : interpNF (eval sw) = H.Z k.
  let env := data.toShapeEnv hcount
  -- shapeZ.interpNF = H.Z k.
  have hZ_interp : env.interpNF shapeZ = H.Z k := env.interpNF_shapeZ
  -- Equal interpNF: (eval sw).interpNF = shapeZ.interpNF.
  have heq : env.interpNF (ShapeWord.eval sw) = env.interpNF shapeZ := by
    rw [hinterpNF, hZ_interp]
  -- Apply canon_eq_of_interpNF_eq.
  have hactive_eval : (ShapeWord.eval sw).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive
  have hcanon : (ShapeWord.eval sw).canon = shapeZ.canon :=
    ShapeNF.canon_eq_of_interpNF_eq env env hactive_eval
      (shapeZ_activeSupport (activeRank k)) heq
  -- shapeEndpointInfOfWord (wZ k) = (eval sw).canon = shapeZ.canon = shapeZ.
  rw [shapeEndpointInfOfWord_eq henc, hcanon, ShapeNF.canon_shapeZ]

/-- **Shape endpoint of `wZinv`: equals `shapeZinv`.**  Same as `shapeEndpointInfOfWord_wZ`
with `H.inv (H.Z k)` and `shapeZinv` in place. -/
private theorem shapeEndpointInfOfWord_wZinv (k : Nat) [NeZero k] :
    shapeEndpointInfOfWord (wZinv k) = shapeZinv := by
  have hw_len : (wZinv k).length ≤ 8 := by rw [wZinv_length]; omega
  obtain ⟨sw, data, hcount, henc, _hlen, hactive, _, hinterpNF⟩ :=
    encodeWord_eval_correspondence (wZinv k) hw_len
  have hH : H.evalWord (wZinv k) = H.inv (H.Z k) := H.evalWord_comm0_inv
  rw [hH] at hinterpNF
  let env := data.toShapeEnv hcount
  have hZinv_interp : env.interpNF shapeZinv = H.inv (H.Z k) := env.interpNF_shapeZinv
  have heq : env.interpNF (ShapeWord.eval sw) = env.interpNF shapeZinv := by
    rw [hinterpNF, hZinv_interp]
  have hactive_eval : (ShapeWord.eval sw).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive
  have hcanon : (ShapeWord.eval sw).canon = shapeZinv.canon :=
    ShapeNF.canon_eq_of_interpNF_eq env env hactive_eval
      (shapeZinv_activeSupport (activeRank k)) heq
  rw [shapeEndpointInfOfWord_eq henc, hcanon, ShapeNF.canon_shapeZinv]

/-- **Mod shape endpoint of `wZ`: equals `(shapeZ.reduceMod n).canon`.** -/
private theorem shapeEndpointModOfWord_wZ (k n : Nat) [NeZero k] [NeZero n] :
    shapeEndpointModOfWord n (wZ k) = (shapeZ.reduceMod n).canon := by
  have hw_len : (wZ k).length ≤ 8 := by rw [wZ_length]; omega
  obtain ⟨sw, data, hcount, henc, _hlen, hactive, _, hinterpNF⟩ :=
    encodeWord_eval_correspondence (wZ k) hw_len
  have hH : H.evalWord (wZ k) = H.Z k := H.evalWord_comm0
  rw [hH] at hinterpNF
  let env := data.toShapeEnv hcount
  have hZ_interp : env.interpNF shapeZ = H.Z k := env.interpNF_shapeZ
  -- Strategy: use canon_reduceMod_eq_of_reduce_interpNF_eq with reduce-equal interpNFs.
  -- reduce k n (interpNF (eval sw)) = reduce k n (H.Z k) = Z k n = reduce k n (interpNF shapeZ).
  have hreduce : reduce k n (env.interpNF (ShapeWord.eval sw)) = reduce k n (env.interpNF shapeZ) := by
    rw [hinterpNF, hZ_interp]
  have hactive_eval : (ShapeWord.eval sw).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive
  have hcanon : ((ShapeWord.eval sw).reduceMod n).canon = (shapeZ.reduceMod n).canon :=
    ShapeNF.canon_reduceMod_eq_of_reduce_interpNF_eq env env hactive_eval
      (shapeZ_activeSupport (activeRank k)) hreduce
  rw [shapeEndpointModOfWord_eq henc, hcanon]

/-- **Mod shape endpoint of `wZinv`: equals `(shapeZinv.reduceMod n).canon`.** -/
private theorem shapeEndpointModOfWord_wZinv (k n : Nat) [NeZero k] [NeZero n] :
    shapeEndpointModOfWord n (wZinv k) = (shapeZinv.reduceMod n).canon := by
  have hw_len : (wZinv k).length ≤ 8 := by rw [wZinv_length]; omega
  obtain ⟨sw, data, hcount, henc, _hlen, hactive, _, hinterpNF⟩ :=
    encodeWord_eval_correspondence (wZinv k) hw_len
  have hH : H.evalWord (wZinv k) = H.inv (H.Z k) := H.evalWord_comm0_inv
  rw [hH] at hinterpNF
  let env := data.toShapeEnv hcount
  have hZinv_interp : env.interpNF shapeZinv = H.inv (H.Z k) := env.interpNF_shapeZinv
  have hreduce : reduce k n (env.interpNF (ShapeWord.eval sw)) = reduce k n (env.interpNF shapeZinv) := by
    rw [hinterpNF, hZinv_interp]
  have hactive_eval : (ShapeWord.eval sw).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive
  have hcanon : ((ShapeWord.eval sw).reduceMod n).canon = (shapeZinv.reduceMod n).canon :=
    ShapeNF.canon_reduceMod_eq_of_reduce_interpNF_eq env env hactive_eval
      (shapeZinv_activeSupport (activeRank k)) hreduce
  rw [shapeEndpointModOfWord_eq henc, hcanon]

/-! ### Root distance-4 facts from the cert -/

/-- **Root distEq 4 for Z (inf branch, `17 ≤ n`).**  From `shapeZ ∈ shapeRedCandidatesInf`
extract the root shape-distEq fact, then transfer via `shapeDistEq_to_actual_distEq_inf`. -/
private theorem distEq_4_Z_inf {k n : Nat} [NeZero k] [NeZero n] (hn : 17 ≤ n) :
    distEq k n 1 4 (Z k n) := by
  -- Extract shapeDistEqInfIn from cert.
  have hmem : shapeZ ∈ shapeRedCandidatesInf (activeRank k) :=
    shapeZ_mem_shapeRedCandidatesInf activeRank_pos (activeRank_le_8 k)
  obtain ⟨_, hroot, _⟩ := (mem_shapeRedCandidatesInf_iff (activeRank k) shapeZ).mp hmem
  -- hroot : shapeDistEqInfIn E4 E3 shapeZ = true.  This unfolds to shapeDistEqInf m 4 shapeZ.
  have hroot_eq : shapeDistEqInf (activeRank k) 4 shapeZ = true := hroot
  -- Connect via shape endpoint.
  have hsep : shapeEndpointInfOfWord (wZ k) = shapeZ := shapeEndpointInfOfWord_wZ k
  -- Apply shape distEq transfer to wZ.
  have hbudget : 4 + (wZ k).length ≤ 8 := by rw [wZ_length]; omega
  have hq : Z k n = evalWord k n (wZ k) := (evalWord_wZ k n).symm
  have hshape : shapeDistEqInf (activeRank k) 4 (shapeEndpointInfOfWord (wZ k)) = true := by
    rw [hsep]; exact hroot_eq
  exact shapeDistEq_to_actual_distEq_inf hn hbudget hq hshape

/-- **Root distEq 4 for Zinv (inf branch, `17 ≤ n`).** -/
private theorem distEq_4_Zinv_inf {k n : Nat} [NeZero k] [NeZero n] (hn : 17 ≤ n) :
    distEq k n 1 4 (invX k n (Z k n)) := by
  have hmem : shapeZinv ∈ shapeRedCandidatesInf (activeRank k) :=
    shapeZinv_mem_shapeRedCandidatesInf activeRank_pos (activeRank_le_8 k)
  obtain ⟨_, hroot, _⟩ := (mem_shapeRedCandidatesInf_iff (activeRank k) shapeZinv).mp hmem
  have hroot_eq : shapeDistEqInf (activeRank k) 4 shapeZinv = true := hroot
  have hsep : shapeEndpointInfOfWord (wZinv k) = shapeZinv := shapeEndpointInfOfWord_wZinv k
  have hbudget : 4 + (wZinv k).length ≤ 8 := by rw [wZinv_length]; omega
  have hq : invX k n (Z k n) = evalWord k n (wZinv k) := (evalWord_wZinv k n).symm
  have hshape : shapeDistEqInf (activeRank k) 4 (shapeEndpointInfOfWord (wZinv k)) = true := by
    rw [hsep]; exact hroot_eq
  exact shapeDistEq_to_actual_distEq_inf hn hbudget hq hshape

/-- **`shapeDistLeMod` is invariant under canonicalisation of the query.**
The query `x` enters as `(x.reduceMod n).canon`; for the canonicalised query
`x.canon`, this is `((x.canon).reduceMod n).canon = (x.reduceMod n).canon`
by `canon_reduceMod_canon`. -/
private theorem shapeDistLeMod_canon_invariant (m n r : Nat) (x : ShapeNF) :
    shapeDistLeMod m n r x.canon = shapeDistLeMod m n r x := by
  unfold shapeDistLeMod shapeDistLeModIn
  rw [canon_reduceMod_canon]

/-- **`shapeDistEqMod` is invariant under canonicalisation of the query.** -/
private theorem shapeDistEqMod_canon_invariant (m n r : Nat) (x : ShapeNF) :
    shapeDistEqMod m n r x.canon = shapeDistEqMod m n r x := by
  unfold shapeDistEqMod
  rw [shapeDistLeMod_canon_invariant, shapeDistLeMod_canon_invariant]

/-- **Root distEq 4 for Z (mod branch, `5 ≤ n ≤ 16`).** -/
private theorem distEq_4_Z_mod {k n : Nat} [NeZero k] [NeZero n] (hn5 : 5 ≤ n) (hn16 : n ≤ 16) :
    distEq k n 1 4 (Z k n) := by
  have hmem : shapeZ.reduceMod n ∈ shapeRedCandidatesMod (activeRank k) n :=
    shapeZ_reduceMod_mem_shapeRedCandidatesMod activeRank_pos (activeRank_le_8 k) hn5 hn16
  obtain ⟨_, hroot, _⟩ :=
    (mem_shapeRedCandidatesMod_iff (activeRank k) n (shapeZ.reduceMod n)).mp hmem
  -- hroot : shapeDistEqModIn M4 M3 n (shapeZ.reduceMod n) = true.
  -- Note: shapeDistEqModIn M4 M3 n = shapeDistEqMod m n 4 (definitionally),
  -- since M4 = shapeEndpointsUpToMod m n 4 and M3 = shapeEndpointsUpToMod m n 3.
  have hroot' : shapeDistEqMod (activeRank k) n 4 (shapeZ.reduceMod n) = true := hroot
  -- Connect via shape endpoint.  shapeEndpointModOfWord n (wZ k) = (shapeZ.reduceMod n).canon.
  -- Use canon invariance of shapeDistEqMod.
  have hsep : shapeEndpointModOfWord n (wZ k) = (shapeZ.reduceMod n).canon :=
    shapeEndpointModOfWord_wZ k n
  have hshape : shapeDistEqMod (activeRank k) n 4 (shapeEndpointModOfWord n (wZ k)) = true := by
    rw [hsep]
    rw [shapeDistEqMod_canon_invariant]
    exact hroot'
  -- Apply shape distEq transfer.
  have hwq : (wZ k).length ≤ 8 := by rw [wZ_length]; omega
  have hr4 : (4 : Nat) ≤ 8 := by omega
  have hq : Z k n = evalWord k n (wZ k) := (evalWord_wZ k n).symm
  exact shapeDistEq_to_actual_distEq_mod hr4 hwq hq hshape

/-- **Root distEq 4 for Zinv (mod branch, `5 ≤ n ≤ 16`).** -/
private theorem distEq_4_Zinv_mod {k n : Nat} [NeZero k] [NeZero n] (hn5 : 5 ≤ n) (hn16 : n ≤ 16) :
    distEq k n 1 4 (invX k n (Z k n)) := by
  have hmem : shapeZinv.reduceMod n ∈ shapeRedCandidatesMod (activeRank k) n :=
    shapeZinv_reduceMod_mem_shapeRedCandidatesMod activeRank_pos (activeRank_le_8 k) hn5 hn16
  obtain ⟨_, hroot, _⟩ :=
    (mem_shapeRedCandidatesMod_iff (activeRank k) n (shapeZinv.reduceMod n)).mp hmem
  have hroot' : shapeDistEqMod (activeRank k) n 4 (shapeZinv.reduceMod n) = true := hroot
  have hsep : shapeEndpointModOfWord n (wZinv k) = (shapeZinv.reduceMod n).canon :=
    shapeEndpointModOfWord_wZinv k n
  have hshape : shapeDistEqMod (activeRank k) n 4 (shapeEndpointModOfWord n (wZinv k)) = true := by
    rw [hsep]
    rw [shapeDistEqMod_canon_invariant]
    exact hroot'
  have hwq : (wZinv k).length ≤ 8 := by rw [wZinv_length]; omega
  have hr4 : (4 : Nat) ≤ 8 := by omega
  have hq : invX k n (Z k n) = evalWord k n (wZinv k) := (evalWord_wZinv k n).symm
  exact shapeDistEq_to_actual_distEq_mod hr4 hwq hq hshape

/-! ### Block-symmetry transport for actual step neighbours

For each `s : Step k`, we reduce `distEq k n 1 r (q * evalStep s)` for a
central `q` (Z or invX Z) to one of 4 block-0 cases via `blockPermAut`.

The key reduction: if `s = Step.Ap i` (resp. Am/Cp/Cm), then
`relabelStep (moveToZero i) (Step.Ap 0) = Step.Ap i` (since `moveToZero i`
sends `0 ↦ i`).  By `permX_evalStep`,
`permX (moveToZero i) (evalStep (Step.Ap 0)) = evalStep (Step.Ap i)`.
Combined with `permX_mul` and `permX_Z`/`permX_invX_Z`, this lets us transport
the block-0 distEq to the block-`i` distEq via `BlackAut.maps_distEq_iff`. -/

/-- The block-0 step matching an arbitrary step `s : Step k`: same kind, label 0. -/
private def stepToBlock0 {k : Nat} [NeZero k] : Step k → Step k
  | Step.Ap _ => Step.Ap 0
  | Step.Am _ => Step.Am 0
  | Step.Cp _ => Step.Cp 0
  | Step.Cm _ => Step.Cm 0

/-- The block index of an arbitrary step `s : Step k`. -/
private def stepIndex {k : Nat} : Step k → Fin k
  | Step.Ap i => i
  | Step.Am i => i
  | Step.Cp i => i
  | Step.Cm i => i

/-- **Step factorisation.**  For any `s : Step k`,
`evalStep s = permX (moveToZero (stepIndex s)) (evalStep (stepToBlock0 s))`. -/
private theorem evalStep_factorisation {k n : Nat} [NeZero k] [NeZero n] (s : Step k) :
    evalStep s = permX k n (moveToZero (stepIndex s)) (evalStep (stepToBlock0 s)) := by
  cases s with
  | Ap i =>
    -- relabelStep (moveToZero i) (Step.Ap 0) = Step.Ap ((moveToZero i).toFun 0) = Step.Ap i.
    show evalStep (Step.Ap i) =
      permX k n (moveToZero i) (evalStep (Step.Ap (0 : Fin k)))
    rw [permX_evalStep]
    show evalStep (Step.Ap i) = evalStep (Step.Ap ((moveToZero i).toFun 0))
    rw [moveToZero_toFun_zero]
  | Am i =>
    show evalStep (Step.Am i) =
      permX k n (moveToZero i) (evalStep (Step.Am (0 : Fin k)))
    rw [permX_evalStep]
    show evalStep (Step.Am i) = evalStep (Step.Am ((moveToZero i).toFun 0))
    rw [moveToZero_toFun_zero]
  | Cp i =>
    show evalStep (Step.Cp i) =
      permX k n (moveToZero i) (evalStep (Step.Cp (0 : Fin k)))
    rw [permX_evalStep]
    show evalStep (Step.Cp i) = evalStep (Step.Cp ((moveToZero i).toFun 0))
    rw [moveToZero_toFun_zero]
  | Cm i =>
    show evalStep (Step.Cm i) =
      permX k n (moveToZero i) (evalStep (Step.Cm (0 : Fin k)))
    rw [permX_evalStep]
    show evalStep (Step.Cm i) = evalStep (Step.Cm ((moveToZero i).toFun 0))
    rw [moveToZero_toFun_zero]

/-- **Block-symmetry transport for Z neighbours.**  If `distEq k n 1 r (Z k n * evalStep (stepToBlock0 s))`
holds for the block-0 image of `s`, then it holds for `s` itself. -/
private theorem distEq_Z_neighbour_transport {k n r : Nat} [NeZero k] [NeZero n] (s : Step k)
    (h : distEq k n 1 r (Z k n * evalStep (stepToBlock0 s))) :
    distEq k n 1 r (Z k n * evalStep s) := by
  let ρ : IndexPerm k := moveToZero (stepIndex s)
  let φ : BlackAut k n := blockPermAut k n ρ
  -- Apply maps_distEq_iff: distEq k n 1 r q ↔ distEq k n (φ 1) r (φ q).
  -- φ 1 = 1 and φ (Z * evalStep s0) = Z * permX ρ (evalStep s0) = Z * evalStep s.
  have hφ_one : φ.toFun (1 : X k n) = 1 := blockPermAut_one k n ρ
  have hφ_Z : φ.toFun (Z k n) = Z k n := blockPermAut_Z k n ρ
  have hφ_step : φ.toFun (Z k n * evalStep (stepToBlock0 s))
      = Z k n * evalStep s := by
    show permX k n ρ (Z k n * evalStep (stepToBlock0 s)) = Z k n * evalStep s
    rw [permX_mul]
    show permX k n ρ (Z k n) * permX k n ρ (evalStep (stepToBlock0 s)) = Z k n * evalStep s
    rw [permX_Z]
    show Z k n * permX k n ρ (evalStep (stepToBlock0 s)) = Z k n * evalStep s
    rw [← evalStep_factorisation s]
  -- Transport via maps_distEq_iff.
  have hd_image : distEq k n (φ.toFun (1 : X k n)) r (φ.toFun (Z k n * evalStep (stepToBlock0 s))) :=
    (φ.maps_distEq_iff k n).mp h
  rw [hφ_one, hφ_step] at hd_image
  exact hd_image

/-- **Block-symmetry transport for Zinv neighbours.** -/
private theorem distEq_Zinv_neighbour_transport {k n r : Nat} [NeZero k] [NeZero n] (s : Step k)
    (h : distEq k n 1 r (invX k n (Z k n) * evalStep (stepToBlock0 s))) :
    distEq k n 1 r (invX k n (Z k n) * evalStep s) := by
  let ρ : IndexPerm k := moveToZero (stepIndex s)
  let φ : BlackAut k n := blockPermAut k n ρ
  have hφ_one : φ.toFun (1 : X k n) = 1 := blockPermAut_one k n ρ
  have hφ_invZ : φ.toFun (invX k n (Z k n)) = invX k n (Z k n) := blockPermAut_invX_Z k n ρ
  have hφ_step : φ.toFun (invX k n (Z k n) * evalStep (stepToBlock0 s))
      = invX k n (Z k n) * evalStep s := by
    show permX k n ρ (invX k n (Z k n) * evalStep (stepToBlock0 s))
        = invX k n (Z k n) * evalStep s
    rw [permX_mul]
    show permX k n ρ (invX k n (Z k n)) * permX k n ρ (evalStep (stepToBlock0 s))
        = invX k n (Z k n) * evalStep s
    rw [permX_invX_Z]
    show invX k n (Z k n) * permX k n ρ (evalStep (stepToBlock0 s))
        = invX k n (Z k n) * evalStep s
    rw [← evalStep_factorisation s]
  have hd_image : distEq k n (φ.toFun (1 : X k n)) r (φ.toFun (invX k n (Z k n) * evalStep (stepToBlock0 s))) :=
    (φ.maps_distEq_iff k n).mp h
  rw [hφ_one, hφ_step] at hd_image
  exact hd_image

/-! ### Shape endpoint identification for block-0 neighbours

For each block-0 step `s_block0 : Step k`, we identify the inf/mod shape
endpoint of `wZ k ++ [s_block0]` (resp. `wZinv k ++ [s_block0]`) with the
canonicalised cover product `(ShapeNF.mul shapeZ (matchingShapeStep).eval).canon`
(resp. `shapeZinv`).  The proof uses the same `interpNF`-bridge as the
single-word endpoint identifications above. -/

/-- The matching active ShapeStep for a block-0 `Step k`: same kind, label 0. -/
private def stepBlock0ToShapeStep : Step k → ShapeStep
  | Step.Ap _ => ShapeStep.Ap 0
  | Step.Am _ => ShapeStep.Am 0
  | Step.Cp _ => ShapeStep.Cp 0
  | Step.Cm _ => ShapeStep.Cm 0

/-- The matching ShapeStep is active for any `m ≥ 1`. -/
private theorem stepBlock0ToShapeStep_active {k : Nat} (m : Nat) (hm : 1 ≤ m) (s : Step k) :
    ShapeStep.Active m (stepBlock0ToShapeStep s) := by
  cases s with
  | Ap _ => show (0 : Fin 8).val < m; omega
  | Am _ => show (0 : Fin 8).val < m; omega
  | Cp _ => show (0 : Fin 8).val < m; omega
  | Cm _ => show (0 : Fin 8).val < m; omega

/-- **Single-env canon bridge.**  If two active-supported shape NFs interpret
to the same H-value under the SAME env, then multiplied with an active step's
eval, their canons agree. -/
private theorem canon_mul_step_eq_of_same_env_interpNF_eq {k m : Nat} [NeZero k]
    (env : ShapeEnv k m) {x y : ShapeNF}
    (hx : x.activeSupport m) (hy : y.activeSupport m)
    {t : ShapeStep} (ht : ShapeStep.Active m t)
    (h : env.interpNF x = env.interpNF y) :
    (ShapeNF.mul x t.eval).canon = (ShapeNF.mul y t.eval).canon := by
  have ht_eval : t.eval.activeSupport m := ShapeStep.eval_activeSupport ht
  have hmul_x : (ShapeNF.mul x t.eval).activeSupport m :=
    ShapeNF.activeSupport_mul hx ht_eval
  have hmul_y : (ShapeNF.mul y t.eval).activeSupport m :=
    ShapeNF.activeSupport_mul hy ht_eval
  have hLHS : env.interpNF (ShapeNF.mul x t.eval)
      = env.interpNF x * env.interpNF t.eval :=
    env.interpNF_mul_step_active_right hx ht
  have hRHS : env.interpNF (ShapeNF.mul y t.eval)
      = env.interpNF y * env.interpNF t.eval :=
    env.interpNF_mul_step_active_right hy ht
  have heq : env.interpNF (ShapeNF.mul x t.eval) = env.interpNF (ShapeNF.mul y t.eval) := by
    rw [hLHS, hRHS, h]
  exact ShapeNF.canon_eq_of_interpNF_eq env env hmul_x hmul_y heq

/-! ### Tracking the env's block-0 assignment through `encodeWord (wZ k)`

After encoding `wZ k = [Ap 0, Cp 0, Am 0, Cm 0]`, the resulting env has
`assign 0 = some 0` because:
* `EnvData.empty k` starts with all-none assignments and count 0.
* The first step `Step.Ap 0` triggers a fresh `touch` on block `(0 : Fin k)`,
  allocating label `(0 : Fin 8)` and producing an env with `assign 0 = some 0`.
* Subsequent steps `Cp 0, Am 0, Cm 0` all reuse the existing label 0 (since
  `lookup 0 = some 0` after step 1), leaving `assign 0 = some 0` unchanged.

We make this concrete by unfolding `encodeWord` step by step and tracking the
invariant `data.assign 0 = some 0`. -/

/-- `EnvData.empty k` has `assign i = none` for all `i`. -/
private theorem empty_assign_none (k : Nat) (i : Fin 8) :
    (EnvData.empty k).assign i = none := rfl

/-- `EnvData.empty k` has `lookup b = none` for all `b`. -/
private theorem empty_lookup_none (k : Nat) (b : Fin k) :
    (EnvData.empty k).lookup b = none := by
  show ((List.finRange 8).filter (fun j => decide ((EnvData.empty k).assign j = some b))).head?
      = none
  have h_filter : (List.finRange 8).filter
      (fun j => decide ((EnvData.empty k).assign j = some b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j _ hd
    have hh : (EnvData.empty k).assign j = some b := of_decide_eq_true hd
    rw [empty_assign_none] at hh
    exact nomatch hh
  rw [h_filter]
  rfl

/-- After one fresh touch on block 0 from empty, `assign 0 = some 0`. -/
private theorem touch_empty_zero {k : Nat} [NeZero k] :
    ∃ d', (EnvData.empty k).touch (0 : Fin k) = some (⟨0, by decide⟩, d')
        ∧ d'.assign ⟨0, by decide⟩ = some (0 : Fin k)
        ∧ d'.count = 1
        ∧ d'.lookup (0 : Fin k) = some ⟨0, by decide⟩ := by
  have h_lookup : (EnvData.empty k).lookup 0 = none := empty_lookup_none k 0
  have h_not_some : ¬ ((EnvData.empty k).lookup 0).isSome := by
    rw [h_lookup]; intro hh; exact Bool.noConfusion hh
  have h_count : (EnvData.empty k).count < 8 := by show (0 : Nat) < 8; omega
  -- Use definition of touch.
  show ∃ d', (if h : ((EnvData.empty k).lookup (0 : Fin k)).isSome
              then some (((EnvData.empty k).lookup 0).get h, EnvData.empty k)
              else if hcount : (EnvData.empty k).count < 8 then
                some (⟨(EnvData.empty k).count, hcount⟩,
                  (EnvData.empty k).addFresh 0
                    (EnvData.lookup_none_no_assign _ _
                      (Option.not_isSome_iff_eq_none.mp h_not_some)) hcount)
              else none)
      = some (⟨0, _⟩, d')
        ∧ d'.assign ⟨0, _⟩ = some 0
        ∧ d'.count = 1
        ∧ d'.lookup 0 = some ⟨0, _⟩
  rw [dif_neg h_not_some, dif_pos h_count]
  have h_fresh : ∀ j : Fin 8, (EnvData.empty k).assign j ≠ some 0 := by
    intro j; rw [empty_assign_none]; intro h; exact nomatch h
  refine ⟨(EnvData.empty k).addFresh 0 h_fresh h_count, rfl, ?_, ?_, ?_⟩
  · -- addFresh assigns ⟨0, _⟩ ↦ some 0.
    show (if (⟨0, by decide⟩ : Fin 8) = ⟨(EnvData.empty k).count, h_count⟩
          then some (0 : Fin k) else (EnvData.empty k).assign ⟨0, by decide⟩)
        = some 0
    have h_eq : (⟨0, by decide⟩ : Fin 8) = ⟨(EnvData.empty k).count, h_count⟩ := by
      apply Fin.ext
      show (0 : Nat) = (EnvData.empty k).count
      rfl
    rw [if_pos h_eq]
  · -- count grows by 1.
    show (EnvData.empty k).count + 1 = 1
    rfl
  · -- lookup recovers ⟨0, _⟩.
    -- The filter predicate evaluates each j : Fin 8 against assign j = some 0.
    -- After addFresh, assign ⟨0, _⟩ = some 0; for other j, assign j = empty.assign j = none.
    -- So only ⟨0, _⟩ passes the filter.  We prove this directly.
    show ((List.finRange 8).filter (fun j =>
        decide (((EnvData.empty k).addFresh 0 h_fresh h_count).assign j = some (0 : Fin k)))).head?
      = some ⟨0, by decide⟩
    -- For an arbitrary j : Fin 8, (addFresh).assign j = if j = ⟨0,_⟩ then some 0 else none.
    -- We compute the filter manually.
    have h_assign_addFresh : ∀ j : Fin 8,
        ((EnvData.empty k).addFresh 0 h_fresh h_count).assign j
          = if j.val = 0 then some (0 : Fin k) else none := by
      intro j
      show (if j = ⟨(EnvData.empty k).count, h_count⟩ then some (0 : Fin k)
             else (EnvData.empty k).assign j)
          = if j.val = 0 then some 0 else none
      by_cases hj : j.val = 0
      · have hj_eq : j = ⟨(EnvData.empty k).count, h_count⟩ := by
          apply Fin.ext; show j.val = (EnvData.empty k).count
          rw [hj]; rfl
        rw [if_pos hj_eq, if_pos hj]
      · have hj_ne : j ≠ ⟨(EnvData.empty k).count, h_count⟩ := by
          intro h
          apply hj
          show j.val = 0
          rw [h]; rfl
        rw [if_neg hj_ne, if_neg hj]; rfl
    -- Now compute the filter.  We use congr to rewrite assign j first.
    have h_eq : (fun j : Fin 8 =>
        decide (((EnvData.empty k).addFresh 0 h_fresh h_count).assign j = some (0 : Fin k)))
      = (fun j : Fin 8 => decide (j.val = 0)) := by
      funext j
      rw [h_assign_addFresh j]
      by_cases hj : j.val = 0
      · rw [if_pos hj]
        show decide (some (0 : Fin k) = some 0) = decide (j.val = 0)
        rw [decide_eq_true rfl, decide_eq_true hj]
      · rw [if_neg hj]
        show decide ((none : Option (Fin k)) = some 0) = decide (j.val = 0)
        have hne : (none : Option (Fin k)) ≠ some 0 := by intro h; exact nomatch h
        rw [decide_eq_false hne]
        rw [decide_eq_false hj]
    rw [h_eq]
    -- Now: ((List.finRange 8).filter (fun j => decide (j.val = 0))).head? = some ⟨0,_⟩.
    -- This is purely a Fin 8 computation.
    decide

/-- `EnvData.touch data 0` when `data.lookup 0 = some 0` (block 0 already assigned to label 0)
returns `(⟨0, _⟩, data)` (no env change). -/
private theorem touch_reuse_zero {k : Nat} [NeZero k] (data : EnvData k)
    (h : data.lookup 0 = some ⟨0, by decide⟩) :
    data.touch (0 : Fin k) = some (⟨0, by decide⟩, data) := by
  have h_some : (data.lookup 0).isSome := by rw [h]; rfl
  show (if h' : (data.lookup (0 : Fin k)).isSome
        then some ((data.lookup 0).get h', data)
        else _) = some (⟨0, by decide⟩, data)
  rw [dif_pos h_some]
  have hget : (data.lookup 0).get h_some = ⟨0, by decide⟩ := by
    apply Option.some.inj
    rw [Option.some_get]
    exact h
  rw [hget]

/-- `encodeStep data (Step.Ap 0)` when block 0 is assigned to label 0:
returns `(ShapeStep.Ap 0, data)`. -/
private theorem encodeStep_Ap0_of_lookup {k : Nat} [NeZero k] (data : EnvData k)
    (h : data.lookup 0 = some ⟨0, by decide⟩) :
    encodeStep data (Step.Ap (0 : Fin k)) = some (ShapeStep.Ap ⟨0, by decide⟩, data) := by
  show (data.touch 0).map (fun p => (ShapeStep.Ap p.1, p.2))
      = some (ShapeStep.Ap ⟨0, by decide⟩, data)
  rw [touch_reuse_zero data h]
  rfl

/-- `encodeStep data (Step.Am 0)` when block 0 is assigned to label 0. -/
private theorem encodeStep_Am0_of_lookup {k : Nat} [NeZero k] (data : EnvData k)
    (h : data.lookup 0 = some ⟨0, by decide⟩) :
    encodeStep data (Step.Am (0 : Fin k)) = some (ShapeStep.Am ⟨0, by decide⟩, data) := by
  show (data.touch 0).map (fun p => (ShapeStep.Am p.1, p.2))
      = some (ShapeStep.Am ⟨0, by decide⟩, data)
  rw [touch_reuse_zero data h]
  rfl

/-- `encodeStep data (Step.Cp 0)` when block 0 is assigned to label 0. -/
private theorem encodeStep_Cp0_of_lookup {k : Nat} [NeZero k] (data : EnvData k)
    (h : data.lookup 0 = some ⟨0, by decide⟩) :
    encodeStep data (Step.Cp (0 : Fin k)) = some (ShapeStep.Cp ⟨0, by decide⟩, data) := by
  show (data.touch 0).map (fun p => (ShapeStep.Cp p.1, p.2))
      = some (ShapeStep.Cp ⟨0, by decide⟩, data)
  rw [touch_reuse_zero data h]
  rfl

/-- `encodeStep data (Step.Cm 0)` when block 0 is assigned to label 0. -/
private theorem encodeStep_Cm0_of_lookup {k : Nat} [NeZero k] (data : EnvData k)
    (h : data.lookup 0 = some ⟨0, by decide⟩) :
    encodeStep data (Step.Cm (0 : Fin k)) = some (ShapeStep.Cm ⟨0, by decide⟩, data) := by
  show (data.touch 0).map (fun p => (ShapeStep.Cm p.1, p.2))
      = some (ShapeStep.Cm ⟨0, by decide⟩, data)
  rw [touch_reuse_zero data h]
  rfl

/-- After encoding `wZ k`, the resulting env has `lookup 0 = some 0`.

We unfold step by step: starting from `EnvData.empty`, the first step `Step.Ap 0`
triggers a fresh `touch` which allocates label `0` to block `0`.  Subsequent
steps `Cp 0, Am 0, Cm 0` all reuse label 0 (preserving `lookup 0 = some 0`). -/
private theorem encodeWord_wZ_data_lookup_zero {k : Nat} [NeZero k] :
    ∃ sw : ShapeWord, ∃ data : EnvData k,
      encodeWord (wZ k) = some (sw, data) ∧ data.lookup 0 = some ⟨0, by decide⟩ := by
  -- Unfold encodeWord step by step.
  -- wZ k = [Ap 0, Cp 0, Am 0, Cm 0].
  -- Step 1: encodeStep empty (Ap 0) → (Ap 0, env_1) with env_1.lookup 0 = some 0.
  obtain ⟨env_1, htouch_1, _, _, hlookup_1⟩ := touch_empty_zero (k := k)
  have henc_1 : encodeStep (EnvData.empty k) (Step.Ap (0 : Fin k))
      = some (ShapeStep.Ap ⟨0, by decide⟩, env_1) := by
    show ((EnvData.empty k).touch 0).map (fun p => (ShapeStep.Ap p.1, p.2))
        = some (ShapeStep.Ap ⟨0, by decide⟩, env_1)
    rw [htouch_1]
    rfl
  -- Step 2: encodeStep env_1 (Cp 0) → (Cp 0, env_1) [env unchanged].
  have henc_2 : encodeStep env_1 (Step.Cp (0 : Fin k))
      = some (ShapeStep.Cp ⟨0, by decide⟩, env_1) :=
    encodeStep_Cp0_of_lookup env_1 hlookup_1
  -- Step 3: encodeStep env_1 (Am 0) → (Am 0, env_1).
  have henc_3 : encodeStep env_1 (Step.Am (0 : Fin k))
      = some (ShapeStep.Am ⟨0, by decide⟩, env_1) :=
    encodeStep_Am0_of_lookup env_1 hlookup_1
  -- Step 4: encodeStep env_1 (Cm 0) → (Cm 0, env_1).
  have henc_4 : encodeStep env_1 (Step.Cm (0 : Fin k))
      = some (ShapeStep.Cm ⟨0, by decide⟩, env_1) :=
    encodeStep_Cm0_of_lookup env_1 hlookup_1
  -- Combine via encodeWordAux unfolding.
  refine ⟨[ShapeStep.Ap ⟨0, by decide⟩, ShapeStep.Cp ⟨0, by decide⟩,
           ShapeStep.Am ⟨0, by decide⟩, ShapeStep.Cm ⟨0, by decide⟩],
          env_1, ?_, hlookup_1⟩
  -- encodeWord wZ = encodeWordAux [Ap 0, Cp 0, Am 0, Cm 0] empty.
  show encodeWordAux ([Step.Ap (0 : Fin k), Step.Cp 0, Step.Am 0, Step.Cm 0] : Word k)
        (EnvData.empty k)
      = some _
  -- Unfold encodeWordAux: match encodeStep empty (Ap 0) with ...
  show (match encodeStep (EnvData.empty k) (Step.Ap (0 : Fin k)) with
        | none => none
        | some (sw, d') =>
          match encodeWordAux [Step.Cp (0:Fin k), Step.Am 0, Step.Cm 0] d' with
          | none => none
          | some (rest, d'') => some (sw :: rest, d''))
      = some _
  rw [henc_1]
  show (match encodeWordAux [Step.Cp (0:Fin k), Step.Am 0, Step.Cm 0] env_1 with
        | none => none
        | some (rest, d'') => some (ShapeStep.Ap ⟨0, by decide⟩ :: rest, d''))
      = some _
  show (match (match encodeStep env_1 (Step.Cp (0:Fin k)) with
              | none => none
              | some (sw, d') =>
                match encodeWordAux [Step.Am (0:Fin k), Step.Cm 0] d' with
                | none => none
                | some (rest, d'') => some (sw :: rest, d''))
        with
        | none => none
        | some (rest, d'') => some (ShapeStep.Ap ⟨0, by decide⟩ :: rest, d''))
      = some _
  rw [henc_2]
  show (match (match encodeWordAux [Step.Am (0:Fin k), Step.Cm 0] env_1 with
              | none => none
              | some (rest, d'') => some (ShapeStep.Cp ⟨0, by decide⟩ :: rest, d''))
        with
        | none => none
        | some (rest, d'') => some (ShapeStep.Ap ⟨0, by decide⟩ :: rest, d''))
      = some _
  show (match (match (match encodeStep env_1 (Step.Am (0:Fin k)) with
                    | none => none
                    | some (sw, d') =>
                      match encodeWordAux [Step.Cm (0:Fin k)] d' with
                      | none => none
                      | some (rest, d'') => some (sw :: rest, d''))
              with
              | none => none
              | some (rest, d'') => some (ShapeStep.Cp ⟨0, by decide⟩ :: rest, d''))
        with
        | none => none
        | some (rest, d'') => some (ShapeStep.Ap ⟨0, by decide⟩ :: rest, d''))
      = some _
  rw [henc_3]
  -- Continue: now Cm 0.
  show (match (match (match encodeWordAux [Step.Cm (0:Fin k)] env_1 with
                    | none => none
                    | some (rest, d'') => some (ShapeStep.Am ⟨0, by decide⟩ :: rest, d''))
              with
              | none => none
              | some (rest, d'') => some (ShapeStep.Cp ⟨0, by decide⟩ :: rest, d''))
        with
        | none => none
        | some (rest, d'') => some (ShapeStep.Ap ⟨0, by decide⟩ :: rest, d''))
      = some _
  show (match (match (match (match encodeStep env_1 (Step.Cm (0:Fin k)) with
                            | none => none
                            | some (sw, d') =>
                              match encodeWordAux ([] : Word k) d' with
                              | none => none
                              | some (rest, d'') => some (sw :: rest, d''))
                    with
                    | none => none
                    | some (rest, d'') => some (ShapeStep.Am ⟨0, by decide⟩ :: rest, d''))
              with
              | none => none
              | some (rest, d'') => some (ShapeStep.Cp ⟨0, by decide⟩ :: rest, d''))
        with
        | none => none
        | some (rest, d'') => some (ShapeStep.Ap ⟨0, by decide⟩ :: rest, d''))
      = some _
  rw [henc_4]
  -- encodeWordAux [] env_1 = some ([], env_1).
  rfl

/-! ### Per-step shape endpoint identification for block-0 actual steps

For each block-0 step `s_block0 : Step k`, we show the inf shape endpoint of
`wZ k ++ [s_block0]` equals the canon of `mul shapeZ (matching ShapeStep).eval`.

The proof: after encoding wZ k, the env has `lookup 0 = some 0`, so encoding
the appended `Step.X 0` produces shape step `ShapeStep.X 0` with no env
change.  By `shapeEndpointInf_append_active_step`, the resulting endpoint
canonicalises to `(mul (eval sw_wZ) (ShapeStep.X 0).eval).canon`.  Under the
post-wZ env, `(eval sw_wZ).interpNF = H.Z k = shapeZ.interpNF`, so by
`canon_mul_step_eq_of_same_env_interpNF_eq`, we get
`(mul (eval sw_wZ) (...).eval).canon = (mul shapeZ (...).eval).canon`. -/

/-- The matching active block-0 ShapeStep for an actual block-0 step. -/
private def block0ShapeStep : Step k → ShapeStep
  | Step.Ap _ => ShapeStep.Ap ⟨0, by decide⟩
  | Step.Am _ => ShapeStep.Am ⟨0, by decide⟩
  | Step.Cp _ => ShapeStep.Cp ⟨0, by decide⟩
  | Step.Cm _ => ShapeStep.Cm ⟨0, by decide⟩

/-- `block0ShapeStep` produces an active step for any `m ≥ 1`. -/
private theorem block0ShapeStep_active {k m : Nat} (hm : 1 ≤ m) (s : Step k) :
    ShapeStep.Active m (block0ShapeStep s) := by
  cases s with
  | Ap _ => show (0 : Nat) < m; omega
  | Am _ => show (0 : Nat) < m; omega
  | Cp _ => show (0 : Nat) < m; omega
  | Cm _ => show (0 : Nat) < m; omega

/-- `block0ShapeStep` produces a member of `activeSteps m` for any `m ≥ 1`. -/
private theorem block0ShapeStep_mem_activeSteps {k m : Nat} (hm : 1 ≤ m) (s : Step k) :
    block0ShapeStep s ∈ activeSteps m :=
  mem_activeSteps_of_active (block0ShapeStep_active hm s)

/-- After encoding `wZ k`, encoding a subsequent `stepToBlock0 s` produces shape
step `block0ShapeStep s` with no env change. -/
private theorem encodeStep_stepToBlock0_after_wZ {k : Nat} [NeZero k] (data : EnvData k)
    (h : data.lookup 0 = some ⟨0, by decide⟩) (s : Step k) :
    encodeStep data (stepToBlock0 s) = some (block0ShapeStep s, data) := by
  cases s with
  | Ap _ => exact encodeStep_Ap0_of_lookup data h
  | Am _ => exact encodeStep_Am0_of_lookup data h
  | Cp _ => exact encodeStep_Cp0_of_lookup data h
  | Cm _ => exact encodeStep_Cm0_of_lookup data h

/-- **Shape endpoint identification for `wZ k ++ [stepToBlock0 s]`.**

After encoding wZ k, block 0 is already assigned to label 0, so the appended
step `stepToBlock0 s` (a block-0 actual step) gets encoded to the matching
`block0ShapeStep s` shape step with no env change.  The combined encoded shape
word is `sw_wZ ++ [block0ShapeStep s]`.

Under the (unchanged) post-wZ env, both `(eval sw_wZ)` and `shapeZ` interpret
to `H.Z k`, so the canon equality holds via the single-env canon bridge. -/
private theorem shapeEndpointInfOfWord_wZ_append_block0 {k : Nat} [NeZero k] (s : Step k) :
    shapeEndpointInfOfWord (wZ k ++ [stepToBlock0 s])
      = (ShapeNF.mul shapeZ (block0ShapeStep s).eval).canon := by
  -- Step 1: get encodeWord wZ data with lookup 0 = some 0.
  obtain ⟨sw_wZ, data_wZ, henc_wZ, hlookup_wZ⟩ := encodeWord_wZ_data_lookup_zero (k := k)
  -- Step 2: encode the appended step.
  have henc_step : encodeStep data_wZ (stepToBlock0 s) = some (block0ShapeStep s, data_wZ) :=
    encodeStep_stepToBlock0_after_wZ data_wZ hlookup_wZ s
  -- Step 3: Apply shapeEndpointInf_append_active_step.
  have hsep : shapeEndpointInfOfWord (wZ k ++ [stepToBlock0 s])
      = (ShapeNF.mul (ShapeWord.eval sw_wZ) (block0ShapeStep s).eval).canon :=
    shapeEndpointInf_append_active_step henc_wZ henc_step
  rw [hsep]
  -- Step 4: Use canon bridge to equate with (mul shapeZ ...).
  -- Need: (eval sw_wZ).interpNF env = shapeZ.interpNF env (both = H.Z k).
  -- Establish hcount and the env.
  have hwZ_len : (wZ k).length ≤ 8 := by rw [wZ_length]; omega
  obtain ⟨sw_wZ', data_wZ', hcount', henc_wZ', _, hactive_wZ', _, hinterpNF_wZ'⟩ :=
    encodeWord_eval_correspondence (wZ k) hwZ_len
  -- The unique encodeWord ensures sw_wZ' = sw_wZ and data_wZ' = data_wZ.
  have huniq : sw_wZ = sw_wZ' ∧ data_wZ = data_wZ' := by
    have h1 : some (sw_wZ', data_wZ') = some (sw_wZ, data_wZ) := by rw [← henc_wZ', henc_wZ]
    have := Option.some.inj h1
    refine ⟨?_, ?_⟩
    · exact (congrArg Prod.fst this).symm
    · exact (congrArg Prod.snd this).symm
  obtain ⟨hsw_eq, hdata_eq⟩ := huniq
  subst hsw_eq
  subst hdata_eq
  -- Now hinterpNF_wZ' : interpNF (eval sw_wZ) = H.evalWord (wZ k) = H.Z k.
  have hH : H.evalWord (wZ k) = H.Z k := H.evalWord_comm0
  rw [hH] at hinterpNF_wZ'
  -- env := data_wZ.toShapeEnv hcount'
  have hZ_interp : (data_wZ.toShapeEnv hcount').interpNF shapeZ = H.Z k :=
    (data_wZ.toShapeEnv hcount').interpNF_shapeZ
  have h_interp_eq : (data_wZ.toShapeEnv hcount').interpNF (ShapeWord.eval sw_wZ)
      = (data_wZ.toShapeEnv hcount').interpNF shapeZ := by
    rw [hinterpNF_wZ', hZ_interp]
  have hactive_eval_wZ : (ShapeWord.eval sw_wZ).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive_wZ'
  -- block0ShapeStep s is active.
  have hb0_active : ShapeStep.Active (activeRank k) (block0ShapeStep s) :=
    block0ShapeStep_active activeRank_pos s
  exact canon_mul_step_eq_of_same_env_interpNF_eq (data_wZ.toShapeEnv hcount')
    hactive_eval_wZ
    (shapeZ_activeSupport (activeRank k)) hb0_active h_interp_eq

/-- **Shape endpoint identification for `wZinv k ++ [stepToBlock0 s]`.** -/
private theorem shapeEndpointInfOfWord_wZinv_append_block0 {k : Nat} [NeZero k] (s : Step k) :
    shapeEndpointInfOfWord (wZinv k ++ [stepToBlock0 s])
      = (ShapeNF.mul shapeZinv (block0ShapeStep s).eval).canon := by
  -- Same structure as Z case but with wZinv and shapeZinv.
  -- After encoding wZinv k = [Cp 0, Ap 0, Cm 0, Am 0], block 0 is also assigned to label 0.
  -- The first step Cp 0 triggers fresh touch (same as wZ).
  obtain ⟨env_1, htouch_1, _, _, hlookup_1⟩ := touch_empty_zero (k := k)
  -- Step 1: encodeStep empty (Cp 0) → (Cp 0, env_1).
  have henc_1 : encodeStep (EnvData.empty k) (Step.Cp (0 : Fin k))
      = some (ShapeStep.Cp ⟨0, by decide⟩, env_1) := by
    show ((EnvData.empty k).touch 0).map (fun p => (ShapeStep.Cp p.1, p.2))
        = some (ShapeStep.Cp ⟨0, by decide⟩, env_1)
    rw [htouch_1]
    rfl
  have henc_2 := encodeStep_Ap0_of_lookup env_1 hlookup_1
  have henc_3 := encodeStep_Cm0_of_lookup env_1 hlookup_1
  have henc_4 := encodeStep_Am0_of_lookup env_1 hlookup_1
  -- Combine.
  have henc_wZinv : encodeWord (wZinv k)
      = some ([ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
               ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩], env_1) := by
    show encodeWordAux ([Step.Cp (0 : Fin k), Step.Ap 0, Step.Cm 0, Step.Am 0] : Word k)
          (EnvData.empty k)
        = some _
    show (match encodeStep (EnvData.empty k) (Step.Cp (0 : Fin k)) with
          | none => none
          | some (sw, d') =>
            match encodeWordAux [Step.Ap (0:Fin k), Step.Cm 0, Step.Am 0] d' with
            | none => none
            | some (rest, d'') => some (sw :: rest, d''))
        = some _
    rw [henc_1]
    show (match (match encodeStep env_1 (Step.Ap (0:Fin k)) with
                | none => none
                | some (sw, d') =>
                  match encodeWordAux [Step.Cm (0:Fin k), Step.Am 0] d' with
                  | none => none
                  | some (rest, d'') => some (sw :: rest, d''))
          with
          | none => none
          | some (rest, d'') => some (ShapeStep.Cp ⟨0, by decide⟩ :: rest, d''))
        = some _
    rw [henc_2]
    show (match (match (match encodeStep env_1 (Step.Cm (0:Fin k)) with
                      | none => none
                      | some (sw, d') =>
                        match encodeWordAux [Step.Am (0:Fin k)] d' with
                        | none => none
                        | some (rest, d'') => some (sw :: rest, d''))
                with
                | none => none
                | some (rest, d'') => some (ShapeStep.Ap ⟨0, by decide⟩ :: rest, d''))
          with
          | none => none
          | some (rest, d'') => some (ShapeStep.Cp ⟨0, by decide⟩ :: rest, d''))
        = some _
    rw [henc_3]
    show (match (match (match (match encodeStep env_1 (Step.Am (0:Fin k)) with
                            | none => none
                            | some (sw, d') =>
                              match encodeWordAux ([] : Word k) d' with
                              | none => none
                              | some (rest, d'') => some (sw :: rest, d''))
                      with
                      | none => none
                      | some (rest, d'') => some (ShapeStep.Cm ⟨0, by decide⟩ :: rest, d''))
                with
                | none => none
                | some (rest, d'') => some (ShapeStep.Ap ⟨0, by decide⟩ :: rest, d''))
          with
          | none => none
          | some (rest, d'') => some (ShapeStep.Cp ⟨0, by decide⟩ :: rest, d''))
        = some _
    rw [henc_4]
    rfl
  -- Now apply append_active_step.
  have henc_step : encodeStep env_1 (stepToBlock0 s) = some (block0ShapeStep s, env_1) :=
    encodeStep_stepToBlock0_after_wZ env_1 hlookup_1 s
  have hsep : shapeEndpointInfOfWord (wZinv k ++ [stepToBlock0 s])
      = (ShapeNF.mul (ShapeWord.eval
          [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
           ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩]) (block0ShapeStep s).eval).canon :=
    shapeEndpointInf_append_active_step henc_wZinv henc_step
  rw [hsep]
  -- Now use canon bridge: env_1 = (extracted env), and interpNF gives H.inv (H.Z k) on both sides.
  have hwZinv_len : (wZinv k).length ≤ 8 := by rw [wZinv_length]; omega
  obtain ⟨sw', data', hcount', henc', _, hactive', _, hinterpNF'⟩ :=
    encodeWord_eval_correspondence (wZinv k) hwZinv_len
  have huniq : [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
                ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩] = sw'
              ∧ env_1 = data' := by
    have h1 : some ([ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
                     ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩], env_1)
            = some (sw', data') := by
      rw [← henc_wZinv, henc']
    have := Option.some.inj h1
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  obtain ⟨hsw_eq, hdata_eq⟩ := huniq
  subst hsw_eq
  subst hdata_eq
  have hH : H.evalWord (wZinv k) = H.inv (H.Z k) := H.evalWord_comm0_inv
  rw [hH] at hinterpNF'
  have hZinv_interp : (env_1.toShapeEnv hcount').interpNF shapeZinv = H.inv (H.Z k) :=
    (env_1.toShapeEnv hcount').interpNF_shapeZinv
  have h_interp_eq : (env_1.toShapeEnv hcount').interpNF
      (ShapeWord.eval [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
                       ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩])
      = (env_1.toShapeEnv hcount').interpNF shapeZinv := by
    rw [hinterpNF', hZinv_interp]
  have hactive_eval_wZinv : (ShapeWord.eval
      [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
       ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩]).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive'
  have hb0_active : ShapeStep.Active (activeRank k) (block0ShapeStep s) :=
    block0ShapeStep_active activeRank_pos s
  exact canon_mul_step_eq_of_same_env_interpNF_eq (env_1.toShapeEnv hcount')
    hactive_eval_wZinv
    (shapeZinv_activeSupport (activeRank k)) hb0_active h_interp_eq

/-! ### Per-step distEq 3 for block-0 neighbours (inf branch)

For each block-0 actual step `s_block0`, derive `distEq k n 1 3 (Z * evalStep s_block0)`
from the cert + shape endpoint identification.

The cert's neighbour fact gives `shapeDistEqInfIn E3 E2 (mul shapeZ u.eval) = true`
for every active shape step `u` (in particular for `u = block0ShapeStep s_block0`).
This is the same as `shapeDistEqInf m 3 (mul shapeZ u.eval) = true`.

By canon invariance + shape endpoint identification, this equals
`shapeDistEqInf m 3 (shapeEndpointInfOfWord (wZ k ++ [stepToBlock0 s])) = true`.

Then `shapeDistEq_to_actual_distEq_inf` with `wq = wZ k ++ [stepToBlock0 s]`,
`r = 3`, gives `distEq k n 1 3 (evalWord k n (wZ k ++ [stepToBlock0 s])) =
distEq k n 1 3 (Z k n * evalStep (stepToBlock0 s))`. -/

/-- `shapeDistLeInf` is canon-invariant in its query argument. -/
private theorem shapeDistLeInf_canon_query_invariant (m r : Nat) (x : ShapeNF) :
    shapeDistLeInf m r x.canon = shapeDistLeInf m r x := by
  unfold shapeDistLeInf shapeDistLeInfIn
  rw [ShapeNF.canon_canon]

/-- **`reduceMod` is idempotent.**  `(x.reduceMod n).reduceMod n = x.reduceMod n` for `n ≥ 1`.
The horizontal coordinates use `Int.emod_emod_of_dvd`; the z-coordinate cancels
the carry sums (`((emod n).ediv n = 0`) and reduces to the inner expression. -/
private theorem reduceMod_reduceMod {n : Nat} (hn : 1 ≤ n) (x : ShapeNF) :
    (x.reduceMod n).reduceMod n = x.reduceMod n := by
  apply ShapeNF.ext
  · intro i
    show Int.emod (Int.emod (x.a i) n) n = Int.emod (x.a i) n
    exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)
  · intro i
    show Int.emod (Int.emod (x.c i) n) n = Int.emod (x.c i) n
    exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)
  · -- z-coordinate.
    show Int.emod
        (Int.emod (x.z + (List.finRange 8).foldr (fun i acc => (x.a i).ediv n + acc) 0
                       - (List.finRange 8).foldr (fun i acc => (x.c i).ediv n + acc) 0) n
          + (List.finRange 8).foldr (fun i acc => ((x.reduceMod n).a i).ediv n + acc) 0
          - (List.finRange 8).foldr (fun i acc => ((x.reduceMod n).c i).ediv n + acc) 0) n
      = Int.emod
        (x.z + (List.finRange 8).foldr (fun i acc => (x.a i).ediv n + acc) 0
             - (List.finRange 8).foldr (fun i acc => (x.c i).ediv n + acc) 0) n
    -- Inner sums collapse: ((x.reduceMod n).a i).ediv n = ((x.a i).emod n).ediv n = 0.
    have hn_pos : (0 : Int) < n := by exact_mod_cast hn
    have ha_ediv : ∀ i, ((x.reduceMod n).a i).ediv (n : Int) = 0 := by
      intro i
      show ((x.a i).emod (n : Int)).ediv (n : Int) = 0
      apply Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ (by exact_mod_cast Nat.pos_iff_ne_zero.mp (by omega)))
      exact Int.emod_lt_of_pos _ hn_pos
    have hc_ediv : ∀ i, ((x.reduceMod n).c i).ediv (n : Int) = 0 := by
      intro i
      show ((x.c i).emod (n : Int)).ediv (n : Int) = 0
      apply Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ (by exact_mod_cast Nat.pos_iff_ne_zero.mp (by omega)))
      exact Int.emod_lt_of_pos _ hn_pos
    have hsum_a : (List.finRange 8).foldr (fun i acc => ((x.reduceMod n).a i).ediv n + acc) 0 = 0 := by
      have : (fun i (acc : Int) => ((x.reduceMod n).a i).ediv n + acc)
            = (fun (_ : Fin 8) acc => (0 : Int) + acc) := by
        funext i acc; rw [ha_ediv]
      rw [this]
      induction (List.finRange 8) with
      | nil => rfl
      | cons _ xs ih => show (0 : Int) + xs.foldr _ 0 = 0; rw [ih]; rfl
    have hsum_c : (List.finRange 8).foldr (fun i acc => ((x.reduceMod n).c i).ediv n + acc) 0 = 0 := by
      have : (fun i (acc : Int) => ((x.reduceMod n).c i).ediv n + acc)
            = (fun (_ : Fin 8) acc => (0 : Int) + acc) := by
        funext i acc; rw [hc_ediv]
      rw [this]
      induction (List.finRange 8) with
      | nil => rfl
      | cons _ xs ih => show (0 : Int) + xs.foldr _ 0 = 0; rw [ih]; rfl
    rw [hsum_a, hsum_c]
    show Int.emod
        (Int.emod (x.z + _ - _) n + 0 - 0) n
      = Int.emod (x.z + _ - _) n
    have hsimp : Int.emod (x.z + (List.finRange 8).foldr (fun i acc => (x.a i).ediv n + acc) 0
                       - (List.finRange 8).foldr (fun i acc => (x.c i).ediv n + acc) 0) n + 0 - 0
            = Int.emod (x.z + (List.finRange 8).foldr (fun i acc => (x.a i).ediv n + acc) 0
                       - (List.finRange 8).foldr (fun i acc => (x.c i).ediv n + acc) 0) n := by
      omega
    rw [hsimp]
    exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)

/-- `shapeDistEqInf` is canon-invariant in its query argument. -/
private theorem shapeDistEqInf_canon_query_invariant (m r : Nat) (x : ShapeNF) :
    shapeDistEqInf m r x.canon = shapeDistEqInf m r x := by
  unfold shapeDistEqInf
  rw [shapeDistLeInf_canon_query_invariant, shapeDistLeInf_canon_query_invariant]

/-- **Per-step distEq 3 for Z block-0 neighbours (inf branch).**

For each block-0 actual step `s_block0`, `distEq k n 1 3 (Z k n * evalStep s_block0)`. -/
private theorem distEq_3_Z_block0_inf {k n : Nat} [NeZero k] [NeZero n] (hn : 17 ≤ n) (s : Step k) :
    distEq k n 1 3 (Z k n * evalStep (stepToBlock0 s)) := by
  -- Cert: shapeZ ∈ shapeRedCandidatesInf m, so neighbour all-list holds.
  have hmem : shapeZ ∈ shapeRedCandidatesInf (activeRank k) :=
    shapeZ_mem_shapeRedCandidatesInf activeRank_pos (activeRank_le_8 k)
  obtain ⟨_, _, hnbr⟩ := (mem_shapeRedCandidatesInf_iff (activeRank k) shapeZ).mp hmem
  -- Extract the cert fact for u := block0ShapeStep s.
  rw [List.all_eq_true] at hnbr
  have hu_mem : block0ShapeStep s ∈ activeSteps (activeRank k) :=
    block0ShapeStep_mem_activeSteps activeRank_pos s
  have hu_shape_in : shapeDistEqInfIn (shapeEndpointsUpTo (activeRank k) 3)
      (shapeEndpointsUpTo (activeRank k) 2)
      (ShapeNF.mul shapeZ (block0ShapeStep s).eval) = true :=
    hnbr (block0ShapeStep s) hu_mem
  -- This is the same as shapeDistEqInf m 3 (mul shapeZ ...) by definition.
  have hu_shape : shapeDistEqInf (activeRank k) 3
      (ShapeNF.mul shapeZ (block0ShapeStep s).eval) = true := hu_shape_in
  -- Shape endpoint identification.
  have hsep : shapeEndpointInfOfWord (wZ k ++ [stepToBlock0 s])
      = (ShapeNF.mul shapeZ (block0ShapeStep s).eval).canon :=
    shapeEndpointInfOfWord_wZ_append_block0 s
  -- Use canon invariance.
  have hshape : shapeDistEqInf (activeRank k) 3
      (shapeEndpointInfOfWord (wZ k ++ [stepToBlock0 s])) = true := by
    rw [hsep, shapeDistEqInf_canon_query_invariant]
    exact hu_shape
  -- Apply shape distEq transfer to wq := wZ k ++ [stepToBlock0 s].
  have hwq_len : (wZ k ++ [stepToBlock0 s]).length = 5 := by
    rw [List.length_append, wZ_length]; rfl
  have hbudget : 3 + (wZ k ++ [stepToBlock0 s]).length ≤ 8 := by rw [hwq_len]; omega
  have hq : Z k n * evalStep (stepToBlock0 s)
      = evalWord k n (wZ k ++ [stepToBlock0 s]) := by
    rw [evalWord_append, evalWord_wZ]
    show Z k n * evalStep (stepToBlock0 s)
        = Z k n * evalWord k n [stepToBlock0 s]
    show Z k n * evalStep (stepToBlock0 s)
        = Z k n * (evalStep (stepToBlock0 s) * evalWord k n [])
    rw [evalWord_nil, mul_one_X]
  exact shapeDistEq_to_actual_distEq_inf hn hbudget hq hshape

/-- **Per-step distEq 3 for Zinv block-0 neighbours (inf branch).** -/
private theorem distEq_3_Zinv_block0_inf {k n : Nat} [NeZero k] [NeZero n] (hn : 17 ≤ n) (s : Step k) :
    distEq k n 1 3 (invX k n (Z k n) * evalStep (stepToBlock0 s)) := by
  have hmem : shapeZinv ∈ shapeRedCandidatesInf (activeRank k) :=
    shapeZinv_mem_shapeRedCandidatesInf activeRank_pos (activeRank_le_8 k)
  obtain ⟨_, _, hnbr⟩ := (mem_shapeRedCandidatesInf_iff (activeRank k) shapeZinv).mp hmem
  rw [List.all_eq_true] at hnbr
  have hu_mem : block0ShapeStep s ∈ activeSteps (activeRank k) :=
    block0ShapeStep_mem_activeSteps activeRank_pos s
  have hu_shape_in : shapeDistEqInfIn (shapeEndpointsUpTo (activeRank k) 3)
      (shapeEndpointsUpTo (activeRank k) 2)
      (ShapeNF.mul shapeZinv (block0ShapeStep s).eval) = true :=
    hnbr (block0ShapeStep s) hu_mem
  have hu_shape : shapeDistEqInf (activeRank k) 3
      (ShapeNF.mul shapeZinv (block0ShapeStep s).eval) = true := hu_shape_in
  have hsep : shapeEndpointInfOfWord (wZinv k ++ [stepToBlock0 s])
      = (ShapeNF.mul shapeZinv (block0ShapeStep s).eval).canon :=
    shapeEndpointInfOfWord_wZinv_append_block0 s
  have hshape : shapeDistEqInf (activeRank k) 3
      (shapeEndpointInfOfWord (wZinv k ++ [stepToBlock0 s])) = true := by
    rw [hsep, shapeDistEqInf_canon_query_invariant]
    exact hu_shape
  have hwq_len : (wZinv k ++ [stepToBlock0 s]).length = 5 := by
    rw [List.length_append, wZinv_length]; rfl
  have hbudget : 3 + (wZinv k ++ [stepToBlock0 s]).length ≤ 8 := by rw [hwq_len]; omega
  have hq : invX k n (Z k n) * evalStep (stepToBlock0 s)
      = evalWord k n (wZinv k ++ [stepToBlock0 s]) := by
    rw [evalWord_append, evalWord_wZinv]
    show invX k n (Z k n) * evalStep (stepToBlock0 s)
        = invX k n (Z k n) * (evalStep (stepToBlock0 s) * evalWord k n [])
    rw [evalWord_nil, mul_one_X]
  exact shapeDistEq_to_actual_distEq_inf hn hbudget hq hshape

/-- **Mod shape endpoint identification for `wZ k ++ [stepToBlock0 s]`.** -/
private theorem shapeEndpointModOfWord_wZ_append_block0 {k n : Nat} [NeZero k] [NeZero n] (s : Step k) :
    shapeEndpointModOfWord n (wZ k ++ [stepToBlock0 s])
      = ((ShapeNF.mul shapeZ (block0ShapeStep s).eval).reduceMod n).canon := by
  obtain ⟨sw_wZ, data_wZ, henc_wZ, hlookup_wZ⟩ := encodeWord_wZ_data_lookup_zero (k := k)
  have henc_step : encodeStep data_wZ (stepToBlock0 s) = some (block0ShapeStep s, data_wZ) :=
    encodeStep_stepToBlock0_after_wZ data_wZ hlookup_wZ s
  have hsep : shapeEndpointModOfWord n (wZ k ++ [stepToBlock0 s])
      = ((ShapeNF.mul (ShapeWord.eval sw_wZ) (block0ShapeStep s).eval).reduceMod n).canon :=
    shapeEndpointMod_append_active_step n henc_wZ henc_step
  rw [hsep]
  -- Now use canon bridge for mod variant.
  have hwZ_len : (wZ k).length ≤ 8 := by rw [wZ_length]; omega
  obtain ⟨sw_wZ', data_wZ', hcount', henc_wZ', _, hactive_wZ', _, hinterpNF_wZ'⟩ :=
    encodeWord_eval_correspondence (wZ k) hwZ_len
  have huniq : sw_wZ = sw_wZ' ∧ data_wZ = data_wZ' := by
    have h1 : some (sw_wZ', data_wZ') = some (sw_wZ, data_wZ) := by rw [← henc_wZ', henc_wZ]
    have := Option.some.inj h1
    refine ⟨?_, ?_⟩
    · exact (congrArg Prod.fst this).symm
    · exact (congrArg Prod.snd this).symm
  obtain ⟨hsw_eq, hdata_eq⟩ := huniq
  subst hsw_eq
  subst hdata_eq
  have hH : H.evalWord (wZ k) = H.Z k := H.evalWord_comm0
  rw [hH] at hinterpNF_wZ'
  -- env_wZ.interpNF (eval sw_wZ) = H.Z k = env_wZ.interpNF shapeZ.
  -- So reduce of both is equal.
  have hZ_interp : (data_wZ.toShapeEnv hcount').interpNF shapeZ = H.Z k :=
    (data_wZ.toShapeEnv hcount').interpNF_shapeZ
  have h_interp_eq : (data_wZ.toShapeEnv hcount').interpNF (ShapeWord.eval sw_wZ)
      = (data_wZ.toShapeEnv hcount').interpNF shapeZ := by
    rw [hinterpNF_wZ', hZ_interp]
  -- Apply mul-step right form for both sides, then reduce, then canon.
  have hactive_eval_wZ : (ShapeWord.eval sw_wZ).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive_wZ'
  have hb0_active : ShapeStep.Active (activeRank k) (block0ShapeStep s) :=
    block0ShapeStep_active activeRank_pos s
  have hb0_eval_active : (block0ShapeStep s).eval.activeSupport (activeRank k) :=
    ShapeStep.eval_activeSupport hb0_active
  have hmul_eval_active : (ShapeNF.mul (ShapeWord.eval sw_wZ) (block0ShapeStep s).eval).activeSupport
      (activeRank k) := ShapeNF.activeSupport_mul hactive_eval_wZ hb0_eval_active
  have hmul_shapeZ_active : (ShapeNF.mul shapeZ (block0ShapeStep s).eval).activeSupport
      (activeRank k) :=
    ShapeNF.activeSupport_mul (shapeZ_activeSupport (activeRank k)) hb0_eval_active
  -- LHS: env.interpNF (mul (eval sw_wZ) b0s.eval) = env.interpNF (eval sw_wZ) * env.interpNF b0s.eval
  have hLHS_factor : (data_wZ.toShapeEnv hcount').interpNF
      (ShapeNF.mul (ShapeWord.eval sw_wZ) (block0ShapeStep s).eval)
      = (data_wZ.toShapeEnv hcount').interpNF (ShapeWord.eval sw_wZ)
        * (data_wZ.toShapeEnv hcount').interpNF (block0ShapeStep s).eval :=
    (data_wZ.toShapeEnv hcount').interpNF_mul_step_active_right hactive_eval_wZ hb0_active
  have hRHS_factor : (data_wZ.toShapeEnv hcount').interpNF
      (ShapeNF.mul shapeZ (block0ShapeStep s).eval)
      = (data_wZ.toShapeEnv hcount').interpNF shapeZ
        * (data_wZ.toShapeEnv hcount').interpNF (block0ShapeStep s).eval :=
    (data_wZ.toShapeEnv hcount').interpNF_mul_step_active_right
      (shapeZ_activeSupport (activeRank k)) hb0_active
  have hmul_interp_eq : (data_wZ.toShapeEnv hcount').interpNF
      (ShapeNF.mul (ShapeWord.eval sw_wZ) (block0ShapeStep s).eval)
      = (data_wZ.toShapeEnv hcount').interpNF
      (ShapeNF.mul shapeZ (block0ShapeStep s).eval) := by
    rw [hLHS_factor, hRHS_factor, h_interp_eq]
  -- Reduce of both is equal.
  have hreduce : reduce k n ((data_wZ.toShapeEnv hcount').interpNF
      (ShapeNF.mul (ShapeWord.eval sw_wZ) (block0ShapeStep s).eval))
      = reduce k n ((data_wZ.toShapeEnv hcount').interpNF
      (ShapeNF.mul shapeZ (block0ShapeStep s).eval)) := by
    rw [hmul_interp_eq]
  exact ShapeNF.canon_reduceMod_eq_of_reduce_interpNF_eq
    (data_wZ.toShapeEnv hcount') (data_wZ.toShapeEnv hcount')
    hmul_eval_active hmul_shapeZ_active hreduce

/-- **Mod shape endpoint identification for `wZinv k ++ [stepToBlock0 s]`.** -/
private theorem shapeEndpointModOfWord_wZinv_append_block0 {k n : Nat} [NeZero k] [NeZero n] (s : Step k) :
    shapeEndpointModOfWord n (wZinv k ++ [stepToBlock0 s])
      = ((ShapeNF.mul shapeZinv (block0ShapeStep s).eval).reduceMod n).canon := by
  -- Same structure as Z case with wZinv.  Reuse the encoding extraction from before.
  -- Recreate the env extraction.
  obtain ⟨env_1, htouch_1, _, _, hlookup_1⟩ := touch_empty_zero (k := k)
  have henc_1 : encodeStep (EnvData.empty k) (Step.Cp (0 : Fin k))
      = some (ShapeStep.Cp ⟨0, by decide⟩, env_1) := by
    show ((EnvData.empty k).touch 0).map (fun p => (ShapeStep.Cp p.1, p.2))
        = some (ShapeStep.Cp ⟨0, by decide⟩, env_1)
    rw [htouch_1]
    rfl
  have henc_2 := encodeStep_Ap0_of_lookup env_1 hlookup_1
  have henc_3 := encodeStep_Cm0_of_lookup env_1 hlookup_1
  have henc_4 := encodeStep_Am0_of_lookup env_1 hlookup_1
  have henc_wZinv : encodeWord (wZinv k)
      = some ([ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
               ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩], env_1) := by
    show encodeWordAux ([Step.Cp (0 : Fin k), Step.Ap 0, Step.Cm 0, Step.Am 0] : Word k)
          (EnvData.empty k)
        = some _
    show (match encodeStep (EnvData.empty k) (Step.Cp (0 : Fin k)) with
          | none => none
          | some (sw, d') =>
            match encodeWordAux [Step.Ap (0:Fin k), Step.Cm 0, Step.Am 0] d' with
            | none => none
            | some (rest, d'') => some (sw :: rest, d''))
        = some _
    rw [henc_1]
    show (match (match encodeStep env_1 (Step.Ap (0:Fin k)) with
                | none => none
                | some (sw, d') =>
                  match encodeWordAux [Step.Cm (0:Fin k), Step.Am 0] d' with
                  | none => none
                  | some (rest, d'') => some (sw :: rest, d''))
          with
          | none => none
          | some (rest, d'') => some (ShapeStep.Cp ⟨0, by decide⟩ :: rest, d''))
        = some _
    rw [henc_2]
    show (match (match (match encodeStep env_1 (Step.Cm (0:Fin k)) with
                      | none => none
                      | some (sw, d') =>
                        match encodeWordAux [Step.Am (0:Fin k)] d' with
                        | none => none
                        | some (rest, d'') => some (sw :: rest, d''))
                with
                | none => none
                | some (rest, d'') => some (ShapeStep.Ap ⟨0, by decide⟩ :: rest, d''))
          with
          | none => none
          | some (rest, d'') => some (ShapeStep.Cp ⟨0, by decide⟩ :: rest, d''))
        = some _
    rw [henc_3]
    show (match (match (match (match encodeStep env_1 (Step.Am (0:Fin k)) with
                            | none => none
                            | some (sw, d') =>
                              match encodeWordAux ([] : Word k) d' with
                              | none => none
                              | some (rest, d'') => some (sw :: rest, d''))
                      with
                      | none => none
                      | some (rest, d'') => some (ShapeStep.Cm ⟨0, by decide⟩ :: rest, d''))
                with
                | none => none
                | some (rest, d'') => some (ShapeStep.Ap ⟨0, by decide⟩ :: rest, d''))
          with
          | none => none
          | some (rest, d'') => some (ShapeStep.Cp ⟨0, by decide⟩ :: rest, d''))
        = some _
    rw [henc_4]
    rfl
  have henc_step : encodeStep env_1 (stepToBlock0 s) = some (block0ShapeStep s, env_1) :=
    encodeStep_stepToBlock0_after_wZ env_1 hlookup_1 s
  have hsep : shapeEndpointModOfWord n (wZinv k ++ [stepToBlock0 s])
      = ((ShapeNF.mul (ShapeWord.eval
          [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
           ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩]) (block0ShapeStep s).eval).reduceMod n).canon :=
    shapeEndpointMod_append_active_step n henc_wZinv henc_step
  rw [hsep]
  -- Canon bridge.
  have hwZinv_len : (wZinv k).length ≤ 8 := by rw [wZinv_length]; omega
  obtain ⟨sw', data', hcount', henc', _, hactive', _, hinterpNF'⟩ :=
    encodeWord_eval_correspondence (wZinv k) hwZinv_len
  have huniq : [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
                ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩] = sw'
              ∧ env_1 = data' := by
    have h1 : some ([ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
                     ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩], env_1)
            = some (sw', data') := by
      rw [← henc_wZinv, henc']
    have := Option.some.inj h1
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  obtain ⟨hsw_eq, hdata_eq⟩ := huniq
  subst hsw_eq
  subst hdata_eq
  have hH : H.evalWord (wZinv k) = H.inv (H.Z k) := H.evalWord_comm0_inv
  rw [hH] at hinterpNF'
  have hZinv_interp : (env_1.toShapeEnv hcount').interpNF shapeZinv = H.inv (H.Z k) :=
    (env_1.toShapeEnv hcount').interpNF_shapeZinv
  have h_interp_eq : (env_1.toShapeEnv hcount').interpNF
      (ShapeWord.eval [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
                       ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩])
      = (env_1.toShapeEnv hcount').interpNF shapeZinv := by
    rw [hinterpNF', hZinv_interp]
  have hactive_eval_wZinv : (ShapeWord.eval
      [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
       ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩]).activeSupport (activeRank k) :=
    ShapeWord.eval_activeSupport hactive'
  have hb0_active : ShapeStep.Active (activeRank k) (block0ShapeStep s) :=
    block0ShapeStep_active activeRank_pos s
  have hb0_eval_active : (block0ShapeStep s).eval.activeSupport (activeRank k) :=
    ShapeStep.eval_activeSupport hb0_active
  have hmul_eval_active : (ShapeNF.mul (ShapeWord.eval
      [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
       ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩]) (block0ShapeStep s).eval).activeSupport
      (activeRank k) := ShapeNF.activeSupport_mul hactive_eval_wZinv hb0_eval_active
  have hmul_shapeZinv_active : (ShapeNF.mul shapeZinv (block0ShapeStep s).eval).activeSupport
      (activeRank k) :=
    ShapeNF.activeSupport_mul (shapeZinv_activeSupport (activeRank k)) hb0_eval_active
  have hLHS_factor : (env_1.toShapeEnv hcount').interpNF
      (ShapeNF.mul (ShapeWord.eval
          [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
           ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩]) (block0ShapeStep s).eval)
      = (env_1.toShapeEnv hcount').interpNF (ShapeWord.eval
          [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
           ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩])
        * (env_1.toShapeEnv hcount').interpNF (block0ShapeStep s).eval :=
    (env_1.toShapeEnv hcount').interpNF_mul_step_active_right hactive_eval_wZinv hb0_active
  have hRHS_factor : (env_1.toShapeEnv hcount').interpNF
      (ShapeNF.mul shapeZinv (block0ShapeStep s).eval)
      = (env_1.toShapeEnv hcount').interpNF shapeZinv
        * (env_1.toShapeEnv hcount').interpNF (block0ShapeStep s).eval :=
    (env_1.toShapeEnv hcount').interpNF_mul_step_active_right
      (shapeZinv_activeSupport (activeRank k)) hb0_active
  have hmul_interp_eq : (env_1.toShapeEnv hcount').interpNF
      (ShapeNF.mul (ShapeWord.eval
          [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
           ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩]) (block0ShapeStep s).eval)
      = (env_1.toShapeEnv hcount').interpNF
      (ShapeNF.mul shapeZinv (block0ShapeStep s).eval) := by
    rw [hLHS_factor, hRHS_factor, h_interp_eq]
  have hreduce : reduce k n ((env_1.toShapeEnv hcount').interpNF
      (ShapeNF.mul (ShapeWord.eval
          [ShapeStep.Cp ⟨0, by decide⟩, ShapeStep.Ap ⟨0, by decide⟩,
           ShapeStep.Cm ⟨0, by decide⟩, ShapeStep.Am ⟨0, by decide⟩]) (block0ShapeStep s).eval))
      = reduce k n ((env_1.toShapeEnv hcount').interpNF
      (ShapeNF.mul shapeZinv (block0ShapeStep s).eval)) := by
    rw [hmul_interp_eq]
  exact ShapeNF.canon_reduceMod_eq_of_reduce_interpNF_eq
    (env_1.toShapeEnv hcount') (env_1.toShapeEnv hcount')
    hmul_eval_active hmul_shapeZinv_active hreduce

/-- **Per-step distEq 3 for Z block-0 neighbours (mod branch).** -/
private theorem distEq_3_Z_block0_mod {k n : Nat} [NeZero k] [NeZero n]
    (hn5 : 5 ≤ n) (hn16 : n ≤ 16) (s : Step k) :
    distEq k n 1 3 (Z k n * evalStep (stepToBlock0 s)) := by
  have hmem : shapeZ.reduceMod n ∈ shapeRedCandidatesMod (activeRank k) n :=
    shapeZ_reduceMod_mem_shapeRedCandidatesMod activeRank_pos (activeRank_le_8 k) hn5 hn16
  obtain ⟨_, _, hnbr⟩ :=
    (mem_shapeRedCandidatesMod_iff (activeRank k) n (shapeZ.reduceMod n)).mp hmem
  rw [List.all_eq_true] at hnbr
  have hu_mem : block0ShapeStep s ∈ activeSteps (activeRank k) :=
    block0ShapeStep_mem_activeSteps activeRank_pos s
  have hu_shape_in := hnbr (block0ShapeStep s) hu_mem
  -- hu_shape_in : shapeDistEqModIn M3 M2 n (mul (shapeZ.reduceMod n) (block0ShapeStep s).eval) = true
  -- This is shapeDistEqMod m n 3 of that argument.
  have hu_shape : shapeDistEqMod (activeRank k) n 3
      (ShapeNF.mul (shapeZ.reduceMod n) (block0ShapeStep s).eval) = true := hu_shape_in
  -- We want shapeDistEqMod m n 3 (shapeEndpointModOfWord n (wZ ++ [s0])) = true.
  -- shapeEndpointModOfWord n (wZ ++ [s0]) = ((mul shapeZ b0s.eval).reduceMod n).canon.
  -- By canon invariance of shapeDistEqMod, we need:
  -- shapeDistEqMod m n 3 ((mul shapeZ b0s.eval).reduceMod n)
  --   = shapeDistEqMod m n 3 (mul (shapeZ.reduceMod n) b0s.eval).
  -- These differ in WHICH order we reduceMod/mul.  Both eventually need (·.reduceMod n).canon.
  -- The first does (mul shapeZ b0s.eval).reduceMod n; the second does (shapeZ.reduceMod n) * b0s.eval.
  -- These have the same (·.reduceMod n).canon by a small argument:
  --   ((mul shapeZ b0s.eval).reduceMod n).canon = ?
  --   ((mul (shapeZ.reduceMod n) b0s.eval).reduceMod n).canon = ?
  -- They should both reduce to ((mul shapeZ b0s.eval).reduceMod n).canon since reduceMod twice = reduceMod.
  -- Let me use the same env bridge.
  have hsep : shapeEndpointModOfWord n (wZ k ++ [stepToBlock0 s])
      = ((ShapeNF.mul shapeZ (block0ShapeStep s).eval).reduceMod n).canon :=
    shapeEndpointModOfWord_wZ_append_block0 s
  -- Show: shapeDistEqMod m n 3 (shapeEndpointModOfWord n (wZ ++ [s0])) = true.
  -- = shapeDistEqMod m n 3 ((mul shapeZ b0s.eval).reduceMod n).canon
  -- By canon invariance: = shapeDistEqMod m n 3 ((mul shapeZ b0s.eval).reduceMod n)
  -- We need to compare with hu_shape.  The 'mul' in hu_shape is at the reduced level.
  -- Let me prove an equivalence at the level of (· .reduceMod n).canon.
  have hcanon_eq : ((ShapeNF.mul shapeZ (block0ShapeStep s).eval).reduceMod n).canon
      = ((ShapeNF.mul (shapeZ.reduceMod n) (block0ShapeStep s).eval).reduceMod n).canon := by
    -- Both have same reduceMod-canon via canon_reduceMod_eq_of_reduce_interpNF_eq under any env.
    -- Use the dummy env data from encodeWord_eval_correspondence on wZ k.
    have hwZ_len : (wZ k).length ≤ 8 := by rw [wZ_length]; omega
    obtain ⟨_, data, hcount, _, _, _, _, _⟩ := encodeWord_eval_correspondence (wZ k) hwZ_len
    let env := data.toShapeEnv hcount
    have hb0_active : ShapeStep.Active (activeRank k) (block0ShapeStep s) :=
      block0ShapeStep_active activeRank_pos s
    have hb0_eval_active : (block0ShapeStep s).eval.activeSupport (activeRank k) :=
      ShapeStep.eval_activeSupport hb0_active
    have hmul_shapeZ_active : (ShapeNF.mul shapeZ (block0ShapeStep s).eval).activeSupport
        (activeRank k) :=
      ShapeNF.activeSupport_mul (shapeZ_activeSupport (activeRank k)) hb0_eval_active
    have hshapeZ_reduceMod_active : (shapeZ.reduceMod n).activeSupport (activeRank k) :=
      ShapeNF.activeSupport_reduceMod (shapeZ_activeSupport (activeRank k))
    have hmul_reduceMod_active : (ShapeNF.mul (shapeZ.reduceMod n) (block0ShapeStep s).eval).activeSupport
        (activeRank k) :=
      ShapeNF.activeSupport_mul hshapeZ_reduceMod_active hb0_eval_active
    -- env.interpNF shapeZ = H.Z k = env.interpNF (shapeZ.reduceMod n)?
    -- Actually env.interpNF (shapeZ.reduceMod n) may not be H.Z k -- it would be reduceMod adjusted.
    -- Approach: bridge via reduce: reduce k n (env.interpNF (mul shapeZ b0)) = reduce k n (env.interpNF (mul (shapeZ.reduceMod n) b0))?
    -- This requires shapeZ and shapeZ.reduceMod n to interpret to things with same reduce.
    -- env.interpNF shapeZ = H.Z k.  reduce k n (H.Z k) = Z k n.
    -- env.interpNF (shapeZ.reduceMod n) = ? lift (reduce k n (env.interpNF shapeZ)) = lift (Z k n).
    -- This is via lift_reduce_interpNF_eq_interpNF_reduceMod.
    have h1 : lift (reduce k n (env.interpNF shapeZ)) = env.interpNF (shapeZ.reduceMod n) :=
      lift_reduce_interpNF_eq_interpNF_reduceMod env (shapeZ_activeSupport (activeRank k))
    -- reduce k n (lift (reduce k n (env.interpNF shapeZ))) = reduce k n (env.interpNF shapeZ).
    have h2 : reduce k n (lift (reduce k n (env.interpNF shapeZ)))
        = reduce k n (env.interpNF shapeZ) := reduce_lift _ _ _
    rw [h1] at h2
    -- h2 : reduce k n (env.interpNF (shapeZ.reduceMod n)) = reduce k n (env.interpNF shapeZ).
    -- Now use interpNF_mul_step_active_right on both sides of mul:
    have hLHS_factor : env.interpNF
        (ShapeNF.mul shapeZ (block0ShapeStep s).eval)
        = env.interpNF shapeZ * env.interpNF (block0ShapeStep s).eval :=
      env.interpNF_mul_step_active_right (shapeZ_activeSupport (activeRank k)) hb0_active
    have hRHS_factor : env.interpNF
        (ShapeNF.mul (shapeZ.reduceMod n) (block0ShapeStep s).eval)
        = env.interpNF (shapeZ.reduceMod n) * env.interpNF (block0ShapeStep s).eval :=
      env.interpNF_mul_step_active_right hshapeZ_reduceMod_active hb0_active
    have hreduce : reduce k n (env.interpNF (ShapeNF.mul shapeZ (block0ShapeStep s).eval))
        = reduce k n (env.interpNF (ShapeNF.mul (shapeZ.reduceMod n) (block0ShapeStep s).eval)) := by
      rw [hLHS_factor, hRHS_factor]
      rw [reduce_mul, reduce_mul]
      rw [h2]
    exact ShapeNF.canon_reduceMod_eq_of_reduce_interpNF_eq env env
      hmul_shapeZ_active hmul_reduceMod_active hreduce
  -- Now we can derive hshape.
  have hshape : shapeDistEqMod (activeRank k) n 3
      (shapeEndpointModOfWord n (wZ k ++ [stepToBlock0 s])) = true := by
    rw [hsep, shapeDistEqMod_canon_invariant]
    -- Goal: shapeDistEqMod m n 3 ((mul shapeZ b0s.eval).reduceMod n) = true.
    -- We have hu_shape : shapeDistEqMod m n 3 (mul (shapeZ.reduceMod n) b0s.eval) = true.
    -- These are canon-equivalent (after reduceMod), so we use canon invariance via beq.
    -- Specifically: shapeDistEqMod m n 3 x depends on (x.reduceMod n).canon.
    -- ((mul shapeZ b0s.eval).reduceMod n).canon = ?
    -- ((mul (shapeZ.reduceMod n) b0s.eval).reduceMod n).canon = ?
    -- By hcanon_eq these are equal: ((mul shapeZ b0s.eval).reduceMod n).canon
    --   = ((mul (shapeZ.reduceMod n) b0s.eval).reduceMod n).canon.
    -- So shapeDistLeMod m n r x for x = (mul shapeZ b0s.eval).reduceMod n and y = mul (shapeZ.reduceMod n) b0s.eval
    -- both look up the same key.  Let me write this.
    have h_query_eq : ∀ r, shapeDistLeMod (activeRank k) n r
        ((ShapeNF.mul shapeZ (block0ShapeStep s).eval).reduceMod n)
        = shapeDistLeMod (activeRank k) n r
        (ShapeNF.mul (shapeZ.reduceMod n) (block0ShapeStep s).eval) := by
      intro r
      unfold shapeDistLeMod shapeDistLeModIn
      congr 1
      funext e
      have : ((ShapeNF.mul shapeZ (block0ShapeStep s).eval).reduceMod n).reduceMod n
          = (ShapeNF.mul shapeZ (block0ShapeStep s).eval).reduceMod n :=
        reduceMod_reduceMod (by omega) _
      -- The query argument: in shapeDistLeModIn E n x, it's (x.reduceMod n).canon.
      -- LHS: ((mul shapeZ b0s).reduceMod n).reduceMod n.canon = (mul shapeZ b0s).reduceMod n.canon
      --      = hcanon_eq's lhs.
      -- RHS: (mul (shapeZ.reduceMod n) b0s).reduceMod n.canon = hcanon_eq's rhs.
      -- These are equal by hcanon_eq.
      rw [this]
      rw [hcanon_eq]
    rw [show shapeDistEqMod (activeRank k) n 3
        ((ShapeNF.mul shapeZ (block0ShapeStep s).eval).reduceMod n)
        = shapeDistEqMod (activeRank k) n 3
        (ShapeNF.mul (shapeZ.reduceMod n) (block0ShapeStep s).eval) from by
      unfold shapeDistEqMod
      rw [h_query_eq 3, h_query_eq 2]]
    exact hu_shape
  -- Apply transfer.
  have hwq_len : (wZ k ++ [stepToBlock0 s]).length = 5 := by
    rw [List.length_append, wZ_length]; rfl
  have hwq_le : (wZ k ++ [stepToBlock0 s]).length ≤ 8 := by rw [hwq_len]; omega
  have hr3 : (3 : Nat) ≤ 8 := by omega
  have hq : Z k n * evalStep (stepToBlock0 s)
      = evalWord k n (wZ k ++ [stepToBlock0 s]) := by
    rw [evalWord_append, evalWord_wZ]
    show Z k n * evalStep (stepToBlock0 s)
        = Z k n * (evalStep (stepToBlock0 s) * evalWord k n [])
    rw [evalWord_nil, mul_one_X]
  exact shapeDistEq_to_actual_distEq_mod hr3 hwq_le hq hshape

/-- **Per-step distEq 3 for Zinv block-0 neighbours (mod branch).** -/
private theorem distEq_3_Zinv_block0_mod {k n : Nat} [NeZero k] [NeZero n]
    (hn5 : 5 ≤ n) (hn16 : n ≤ 16) (s : Step k) :
    distEq k n 1 3 (invX k n (Z k n) * evalStep (stepToBlock0 s)) := by
  have hmem : shapeZinv.reduceMod n ∈ shapeRedCandidatesMod (activeRank k) n :=
    shapeZinv_reduceMod_mem_shapeRedCandidatesMod activeRank_pos (activeRank_le_8 k) hn5 hn16
  obtain ⟨_, _, hnbr⟩ :=
    (mem_shapeRedCandidatesMod_iff (activeRank k) n (shapeZinv.reduceMod n)).mp hmem
  rw [List.all_eq_true] at hnbr
  have hu_mem : block0ShapeStep s ∈ activeSteps (activeRank k) :=
    block0ShapeStep_mem_activeSteps activeRank_pos s
  have hu_shape_in := hnbr (block0ShapeStep s) hu_mem
  have hu_shape : shapeDistEqMod (activeRank k) n 3
      (ShapeNF.mul (shapeZinv.reduceMod n) (block0ShapeStep s).eval) = true := hu_shape_in
  have hsep : shapeEndpointModOfWord n (wZinv k ++ [stepToBlock0 s])
      = ((ShapeNF.mul shapeZinv (block0ShapeStep s).eval).reduceMod n).canon :=
    shapeEndpointModOfWord_wZinv_append_block0 s
  -- Same canon-equivalence argument.
  have hcanon_eq : ((ShapeNF.mul shapeZinv (block0ShapeStep s).eval).reduceMod n).canon
      = ((ShapeNF.mul (shapeZinv.reduceMod n) (block0ShapeStep s).eval).reduceMod n).canon := by
    have hwZinv_len : (wZinv k).length ≤ 8 := by rw [wZinv_length]; omega
    obtain ⟨_, data, hcount, _, _, _, _, _⟩ := encodeWord_eval_correspondence (wZinv k) hwZinv_len
    let env := data.toShapeEnv hcount
    have hb0_active : ShapeStep.Active (activeRank k) (block0ShapeStep s) :=
      block0ShapeStep_active activeRank_pos s
    have hb0_eval_active : (block0ShapeStep s).eval.activeSupport (activeRank k) :=
      ShapeStep.eval_activeSupport hb0_active
    have hmul_shapeZinv_active : (ShapeNF.mul shapeZinv (block0ShapeStep s).eval).activeSupport
        (activeRank k) :=
      ShapeNF.activeSupport_mul (shapeZinv_activeSupport (activeRank k)) hb0_eval_active
    have hshapeZinv_reduceMod_active : (shapeZinv.reduceMod n).activeSupport (activeRank k) :=
      ShapeNF.activeSupport_reduceMod (shapeZinv_activeSupport (activeRank k))
    have hmul_reduceMod_active : (ShapeNF.mul (shapeZinv.reduceMod n) (block0ShapeStep s).eval).activeSupport
        (activeRank k) :=
      ShapeNF.activeSupport_mul hshapeZinv_reduceMod_active hb0_eval_active
    have h1 : lift (reduce k n (env.interpNF shapeZinv)) = env.interpNF (shapeZinv.reduceMod n) :=
      lift_reduce_interpNF_eq_interpNF_reduceMod env (shapeZinv_activeSupport (activeRank k))
    have h2 : reduce k n (lift (reduce k n (env.interpNF shapeZinv)))
        = reduce k n (env.interpNF shapeZinv) := reduce_lift _ _ _
    rw [h1] at h2
    have hLHS_factor : env.interpNF
        (ShapeNF.mul shapeZinv (block0ShapeStep s).eval)
        = env.interpNF shapeZinv * env.interpNF (block0ShapeStep s).eval :=
      env.interpNF_mul_step_active_right (shapeZinv_activeSupport (activeRank k)) hb0_active
    have hRHS_factor : env.interpNF
        (ShapeNF.mul (shapeZinv.reduceMod n) (block0ShapeStep s).eval)
        = env.interpNF (shapeZinv.reduceMod n) * env.interpNF (block0ShapeStep s).eval :=
      env.interpNF_mul_step_active_right hshapeZinv_reduceMod_active hb0_active
    have hreduce : reduce k n (env.interpNF (ShapeNF.mul shapeZinv (block0ShapeStep s).eval))
        = reduce k n (env.interpNF (ShapeNF.mul (shapeZinv.reduceMod n) (block0ShapeStep s).eval)) := by
      rw [hLHS_factor, hRHS_factor]
      rw [reduce_mul, reduce_mul]
      rw [h2]
    exact ShapeNF.canon_reduceMod_eq_of_reduce_interpNF_eq env env
      hmul_shapeZinv_active hmul_reduceMod_active hreduce
  have hshape : shapeDistEqMod (activeRank k) n 3
      (shapeEndpointModOfWord n (wZinv k ++ [stepToBlock0 s])) = true := by
    rw [hsep, shapeDistEqMod_canon_invariant]
    have h_query_eq : ∀ r, shapeDistLeMod (activeRank k) n r
        ((ShapeNF.mul shapeZinv (block0ShapeStep s).eval).reduceMod n)
        = shapeDistLeMod (activeRank k) n r
        (ShapeNF.mul (shapeZinv.reduceMod n) (block0ShapeStep s).eval) := by
      intro r
      unfold shapeDistLeMod shapeDistLeModIn
      congr 1
      funext e
      have : ((ShapeNF.mul shapeZinv (block0ShapeStep s).eval).reduceMod n).reduceMod n
          = (ShapeNF.mul shapeZinv (block0ShapeStep s).eval).reduceMod n :=
        reduceMod_reduceMod (by omega) _
      rw [this]
      rw [hcanon_eq]
    rw [show shapeDistEqMod (activeRank k) n 3
        ((ShapeNF.mul shapeZinv (block0ShapeStep s).eval).reduceMod n)
        = shapeDistEqMod (activeRank k) n 3
        (ShapeNF.mul (shapeZinv.reduceMod n) (block0ShapeStep s).eval) from by
      unfold shapeDistEqMod
      rw [h_query_eq 3, h_query_eq 2]]
    exact hu_shape
  have hwq_len : (wZinv k ++ [stepToBlock0 s]).length = 5 := by
    rw [List.length_append, wZinv_length]; rfl
  have hwq_le : (wZinv k ++ [stepToBlock0 s]).length ≤ 8 := by rw [hwq_len]; omega
  have hr3 : (3 : Nat) ≤ 8 := by omega
  have hq : invX k n (Z k n) * evalStep (stepToBlock0 s)
      = evalWord k n (wZinv k ++ [stepToBlock0 s]) := by
    rw [evalWord_append, evalWord_wZinv]
    show invX k n (Z k n) * evalStep (stepToBlock0 s)
        = invX k n (Z k n) * (evalStep (stepToBlock0 s) * evalWord k n [])
    rw [evalWord_nil, mul_one_X]
  exact shapeDistEq_to_actual_distEq_mod hr3 hwq_le hq hshape

/-! ### Final theorems -/

/-- **Reverse root red: `Z k n` satisfies `redPred`.** -/
theorem root_red_Z
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) :
    redPred k n 1 (Z k n) := by
  refine ⟨?_, ?_⟩
  · -- distEq 4.
    by_cases hsmall : n ≤ 16
    · exact distEq_4_Z_mod hn hsmall
    · exact distEq_4_Z_inf (by omega)
  · -- Per-step neighbour.
    intro s
    -- Reduce to block-0 case via block-symmetry.
    apply distEq_Z_neighbour_transport s
    -- Block-0 case.
    by_cases hsmall : n ≤ 16
    · exact distEq_3_Z_block0_mod hn hsmall s
    · exact distEq_3_Z_block0_inf (by omega) s

/-- **Reverse root red: `invX k n (Z k n)` satisfies `redPred`.** -/
theorem root_red_Zinv
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) :
    redPred k n 1 (invX k n (Z k n)) := by
  refine ⟨?_, ?_⟩
  · by_cases hsmall : n ≤ 16
    · exact distEq_4_Zinv_mod hn hsmall
    · exact distEq_4_Zinv_inf (by omega)
  · intro s
    apply distEq_Zinv_neighbour_transport s
    by_cases hsmall : n ≤ 16
    · exact distEq_3_Zinv_block0_mod hn hsmall s
    · exact distEq_3_Zinv_block0_inf (by omega) s

/-- **Root red iff: `redPred k n 1 q` holds iff `q` is `Z k n` or its inverse.** -/
theorem root_red_iff
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) (q : X k n) :
    redPred k n 1 q ↔ q = Z k n ∨ q = invX k n (Z k n) := by
  constructor
  · exact root_red_forward hn
  · intro h
    rcases h with rfl | rfl
    · exact root_red_Z hn
    · exact root_red_Zinv hn

/-! ### All-`p` red iff via left translation -/

/-- **Left-translation solve.**  For any `p q g : X k n`, the equation
`invX k n p * q = g` is equivalent to `q = p * g`.  Forward: left-multiply both
sides by `p` and apply `mul_invX` + `one_mul_X`.  Reverse: substitute and use
`mul_assoc_X` + `invX_mul` + `one_mul_X`. -/
theorem invX_mul_eq_iff
    {k n : Nat} [NeZero n] (p q g : X k n) :
    invX k n p * q = g ↔ q = p * g := by
  constructor
  · intro h
    have hp : p * (invX k n p * q) = p * g := by rw [h]
    rw [← mul_assoc_X, mul_invX, one_mul_X] at hp
    exact hp
  · intro h
    rw [h, ← mul_assoc_X, invX_mul, one_mul_X]

/-- **All-`p` red iff: `redPred k n p q` holds iff `q ∈ {p * Z k n, p * invX k n (Z k n)}`.**

  Proof route.  The left-multiplication automorphism `φ := leftMulAut k n (invX k n p)`
  is a black-graph automorphism (`HalfTransitive.lean`), and by
  `BlackAut.maps_redPred_iff` it preserves the red predicate.  Applying it to the
  pair `(p, q)` reduces `redPred k n p q` to
  `redPred k n (invX k n p * p) (invX k n p * q)`.  The first argument simplifies
  to `1` via `invX_mul`, so `root_red_iff` applies to the right argument and gives
  the disjunction `invX k n p * q = Z k n ∨ invX k n p * q = invX k n (Z k n)`.
  Both clauses convert via `invX_mul_eq_iff` to the target form `q = p * _`. -/
theorem redPred_iff
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) (p q : X k n) :
    redPred k n p q ↔ q = p * Z k n ∨ q = p * invX k n (Z k n) := by
  -- Transport via the left-multiplication automorphism by `invX k n p`.
  let φ : BlackAut k n := leftMulAut k n (invX k n p)
  have hφp : φ.toFun p = 1 := invX_mul k n p
  have hφq : φ.toFun q = invX k n p * q := rfl
  -- Step 1: reduce `redPred k n p q` to `redPred k n 1 (invX k n p * q)`.
  have hstep : redPred k n p q ↔ redPred k n 1 (invX k n p * q) := by
    rw [show (1 : X k n) = φ.toFun p from hφp.symm, ← hφq]
    exact φ.maps_redPred_iff k n
  rw [hstep, root_red_iff hn]
  -- Step 2: rearrange both disjuncts via `invX_mul_eq_iff`.
  constructor
  · rintro (h | h)
    · exact Or.inl ((invX_mul_eq_iff p q (Z k n)).mp h)
    · exact Or.inr ((invX_mul_eq_iff p q (invX k n (Z k n))).mp h)
  · rintro (h | h)
    · exact Or.inl ((invX_mul_eq_iff p q (Z k n)).mpr h)
    · exact Or.inr ((invX_mul_eq_iff p q (invX k n (Z k n))).mpr h)

end Extraspecial
