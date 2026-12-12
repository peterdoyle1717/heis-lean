/-
# Extraspecial.QHolonomy — q-holonomy, part 1 (packet 9c-1)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

This packet establishes the axis-word reconstruction bridge under a rooted
`BlackAut`.  Concretely:

  * `BlackAut.toTorusAut_rooted` — descends `IsRooted φ` (which fixes
    `1 : X k n`) to `(BlackAut.toTorusAut hn φ).Rooted` (which fixes
    `torusZero k n`), the rootedness needed by `rootDirMap`.

  * `maps_axis_word_by_rootDirMap` — the main reconstruction theorem.  If `φ`
    is a rooted black-graph automorphism and `d : SignedAxis k`, then `φ`
    sends the axis word `(signedAxisStep d)^r` (interpreted as `evalWord` on
    `List.replicate r (signedAxisStep d)`) to the corresponding axis word in
    direction `rootDirMap (toTorusAut φ) d`.

The proof uses three ingredients from earlier packets:

  - the torus-level rigidity theorem `axis_iter_preservation`
    (packet 8d-3, `TorusRigidity.lean`), giving the projection-level analogue;
  - `torusMap_proj` (packet 8c, `TorusMap.lean`), bridging `projT` and
    `φ.toFun`;
  - `black_neighbor_eq_of_proj` (packet 9b, `Reconstruct.lean`), the
    single-step pinning theorem that lifts a torus-level projection identity
    to an X-level equality on a black neighbour.

The next packet (9c-2) will use this reconstruction theorem to extract the
`qSign` constraint from the rooted-BlackAut hypothesis.
-/

import Extraspecial.Reconstruct
import Extraspecial.RedRoot

namespace Extraspecial

/-! ### H1 — descent of `IsRooted` to `TorusAut.Rooted` -/

/-- **The torus image of a rooted `BlackAut` is rooted.**

`(BlackAut.toTorusAut hn φ).toFun = torusMap φ`, and
`torusMap φ (torusZero k n) = projT (φ.toFun (torusLift (torusZero k n)))
= projT (φ.toFun (1 : X k n))` (since `torusLift torusZero = 1` by
definition: both equal `⟨fun _ => 0, fun _ => 0, 0⟩`).  Then `hroot`
collapses `φ.toFun 1 = 1`, and `projT 1 = torusZero k n` is again
definitional. -/
theorem BlackAut.toTorusAut_rooted
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) {φ : BlackAut k n}
    (hroot : IsRooted φ) :
    (BlackAut.toTorusAut hn φ).Rooted := by
  -- Unfold the goal: `(toTorusAut hn φ).toFun (torusZero k n) = torusZero k n`.
  show torusMap φ (torusZero k n) = torusZero k n
  -- Unfold `torusMap` and `torusLift (torusZero) = 1`.
  show projT (φ.toFun (torusLift (torusZero k n))) = torusZero k n
  -- `torusLift (torusZero k n) = (1 : X k n)` by definitional equality.
  show projT (φ.toFun (1 : X k n)) = torusZero k n
  rw [hroot]
  -- `projT (1 : X k n) = torusZero k n` by definitional equality.
  rfl

/-! ### Small bridging lemma — `evalWord` on `replicate` factors as a right product -/

/-- `evalWord (replicate (r+1) s) = evalWord (replicate r s) * evalStep s`.

This is the right-multiplication form of the `replicate` evaluation: useful
because black adjacency is `q = p * evalStep t`, so the right-multiplication
form aligns with the edge structure.  Proof: `List.replicate_succ'` gives the
right-append form `replicate r s ++ [s]`; `evalWord_append`, `evalWord_cons`,
and `evalWord_nil` then collapse the right factor to `evalStep s`. -/
theorem evalWord_replicate_succ
    {k n : Nat} [NeZero n] (s : Step k) (r : Nat) :
    evalWord k n (List.replicate (r+1) s)
      = evalWord k n (List.replicate r s) * evalStep s := by
  rw [List.replicate_succ', evalWord_append, evalWord_cons, evalWord_nil,
      mul_one_X]

/-! ### Bridging lemma — `projT` of an axis word equals the torus iterate -/

/-- `projT` of a replicated axis word matches the corresponding `torusStepIter`
applied to the origin.  Proof: induction on `r`, using `evalWord_replicate_succ`
and `projT_mul_evalStep`. -/
theorem projT_evalWord_replicate
    {k n : Nat} [NeZero n] (d : SignedAxis k) (r : Nat) :
    projT (evalWord k n (List.replicate r (signedAxisStep d)) : X k n)
      = torusStepIter (signedAxisStep d) r (torusZero k n) := by
  induction r with
  | zero =>
    -- `evalWord [] = 1`, `projT 1 = torusZero`, `torusStepIter _ 0 z = z`.
    show projT (1 : X k n) = torusZero k n
    rfl
  | succ r ih =>
    -- Factor LHS as `evalWord (replicate r s) * evalStep s` via the bridging
    -- lemma; project via `projT_mul_evalStep`; close with the IH and the
    -- definitional equality `torusStepIter s (r+1) z = torusStep s
    -- (torusStepIter s r z)`.
    rw [evalWord_replicate_succ, projT_mul_evalStep, ih]
    rfl

/-! ### Main target — reconstruction of axis words under a rooted `BlackAut` -/

/-- **Axis-word reconstruction under a rooted `BlackAut` (T1).**

If `φ : BlackAut k n` is rooted (fixes `1 : X k n`) and `d : SignedAxis k`,
then for every `r : Nat`,
```
φ.toFun (evalWord (replicate r (signedAxisStep d)))
  = evalWord (replicate r (signedAxisStep (rootDirMap (toTorusAut φ) ... d)))
```
i.e., `φ` sends the axis word in direction `d` to the axis word in the image
direction `rootDirMap (toTorusAut hn φ) (toTorusAut_rooted hn hroot) hn d`.

Proof outline (induction on `r`).
  - Base `r = 0`: both sides equal `1 : X k n` (LHS by `hroot` after
    `evalWord_nil`, RHS by `evalWord_nil`).
  - Step `r → r+1`: factor `evalWord (replicate (r+1) s)` as a right product
    `evalWord (replicate r s) * evalStep s` via `evalWord_replicate_succ`.
    The IH gives `φ (evalWord (replicate r s)) = evalWord (replicate r s')`
    where `s' = signedAxisStep (rootDirMap ... d)`.  Use
    `black_neighbor_eq_of_proj` to conclude `φ (p * evalStep s) =
    φ p * evalStep s'`, where the matching projection identity comes from
    `axis_iter_preservation` at `r+1` combined with `torusMap_proj` and
    `projT_mul_evalStep`. -/
theorem maps_axis_word_by_rootDirMap
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) (hroot : IsRooted φ)
    (d : SignedAxis k) (r : Nat) :
    φ.toFun (evalWord k n (List.replicate r (signedAxisStep d))) =
      evalWord k n (List.replicate r
        (signedAxisStep (rootDirMap (BlackAut.toTorusAut hn φ)
          (BlackAut.toTorusAut_rooted hn hroot) hn d))) := by
  -- Abbreviate the descended automorphism, its rootedness, and the image
  -- direction.  These match the literal expressions in the goal definitionally.
  let F : TorusAut k n := BlackAut.toTorusAut hn φ
  let hF : F.Rooted := BlackAut.toTorusAut_rooted hn hroot
  let d' : SignedAxis k := rootDirMap F hF hn d
  -- Induction on `r`.
  induction r with
  | zero =>
    -- Both sides are `1 : X k n`; LHS uses `hroot`.
    show φ.toFun 1 = 1
    exact hroot
  | succ r ih =>
    -- Name the prefix: `p = evalWord (replicate r (signedAxisStep d))`.
    let p : X k n := evalWord k n (List.replicate r (signedAxisStep d))
    -- The IH (in terms of `p`).
    have hih : φ.toFun p = evalWord k n (List.replicate r (signedAxisStep d')) := ih
    -- Black adjacency `p → p * evalStep s` (with `s = signedAxisStep d`).
    have hadjP : blackAdjP k n p (p * evalStep (signedAxisStep d)) :=
      ⟨signedAxisStep d, rfl⟩
    -- Push through `φ`.
    have hadjQ : blackAdjP k n (φ.toFun p)
        (φ.toFun (p * evalStep (signedAxisStep d))) :=
      (φ.map_black p (p * evalStep (signedAxisStep d))).mp hadjP
    -- Projection of `p` matches the `r`th torus iterate.
    have hproj_p : projT p = torusStepIter (signedAxisStep d) r (torusZero k n) :=
      projT_evalWord_replicate d r
    -- Image projection: `projT (φ p) = torusStepIter s' r torusZero`,
    -- via `torusMap_proj` and `axis_iter_preservation`.
    have hF_q : projT (φ.toFun p)
        = torusStepIter (signedAxisStep d') r (torusZero k n) := by
      -- `projT (φ p) = torusMap φ (projT p) = F (projT p)`.
      rw [← torusMap_proj hn φ, hproj_p]
      -- `F (torusStepIter s r torusZero) = torusStepIter s' r torusZero`.
      exact axis_iter_preservation F hF hn d r
    -- The key projection chain: `projT (φ (p * evalStep s)) = torusStep s'
    -- (projT (φ p))`.
    have hproj_chain : projT (φ.toFun (p * evalStep (signedAxisStep d)))
        = torusStep (signedAxisStep d') (projT (φ.toFun p)) := by
      -- LHS = `torusMap φ (projT (p * evalStep s))`  [torusMap_proj, reversed]
      --     = `torusMap φ (torusStep s (projT p))`   [projT_mul_evalStep]
      --     = `F (torusStepIter s (r+1) torusZero)`  [hproj_p + def of iter]
      --     = `torusStepIter s' (r+1) torusZero`     [axis_iter_preservation]
      --     = `torusStep s' (torusStepIter s' r torusZero)` [def of iter]
      --     = `torusStep s' (projT (φ p))`           [hF_q, reversed]
      rw [← torusMap_proj hn φ, projT_mul_evalStep, hproj_p]
      show F.toFun (torusStepIter (signedAxisStep d) (r+1) (torusZero k n))
        = torusStep (signedAxisStep d')
            (projT (φ.toFun p))
      rw [axis_iter_preservation F hF hn d (r+1)]
      show torusStep (signedAxisStep d')
              (torusStepIter (signedAxisStep d') r (torusZero k n))
        = torusStep (signedAxisStep d') (projT (φ.toFun p))
      rw [hF_q]
    -- Apply `black_neighbor_eq_of_proj`: from black adjacency + matching
    -- projection identity, conclude the X-level multiplication.
    have hφ_mul : φ.toFun (p * evalStep (signedAxisStep d))
        = φ.toFun p * evalStep (signedAxisStep d') :=
      black_neighbor_eq_of_proj hn hadjQ hproj_chain
    -- Reduce the main goal.
    -- LHS = φ (evalWord (replicate (r+1) s))
    --     = φ (p * evalStep s)                 [evalWord_replicate_succ + def of p]
    --     = φ p * evalStep s'                  [hφ_mul]
    --     = evalWord (replicate r s') * evalStep s'  [ih]
    --     = evalWord (replicate (r+1) s')      [evalWord_replicate_succ, reversed]
    show φ.toFun (evalWord k n (List.replicate (r+1) (signedAxisStep d))) =
      evalWord k n (List.replicate (r+1) (signedAxisStep d'))
    rw [evalWord_replicate_succ]
    -- The `evalWord (replicate r (signedAxisStep d))` is `p` definitionally.
    show φ.toFun (p * evalStep (signedAxisStep d))
      = evalWord k n (List.replicate (r+1) (signedAxisStep d'))
    rw [hφ_mul, hih, evalWord_replicate_succ]

/-! ### Helpers for packet 9c-2 (`qSign` preservation) -/

/-! #### H1 — `qSign` takes only `±1` -/

/-- `qSign d ∈ {-1, +1}` for every `d : SignedAxis k`.  Direct 4-case split. -/
theorem qSign_eq_one_or_neg_one {k : Nat} (d : SignedAxis k) :
    qSign d = 1 ∨ qSign d = -1 := by
  rcases d with ⟨sd, axd⟩
  cases sd with
  | pos =>
    cases axd with
    | AAxis i => exact Or.inl (qSign_pos_AAxis i)
    | CAxis i => exact Or.inr (qSign_pos_CAxis i)
  | neg =>
    cases axd with
    | AAxis i => exact Or.inr (qSign_neg_AAxis i)
    | CAxis i => exact Or.inl (qSign_neg_CAxis i)

/-! #### H3 — `Z` and `invX Z` are distinct -/

/-- The product `Z * Z` has `z`-coordinate `⟨2 % n, _⟩`.  Direct unfolding
of `Mul.mul` on `X k n`: the horizontal coordinates of `Z k n` are zero,
so `cross`, `carryA`, `carryC` all vanish, leaving
`(Z.z.val + Z.z.val + 0 + 0 + k*n - 0) % n = (2 + k*n) % n = 2 % n`. -/
private theorem Z_mul_Z_z_val_eq {k n : Nat} [NeZero n] (h2 : 2 ≤ n) :
    ((Z k n * Z k n).z).val = 2 % n := by
  -- Unfold the multiplication.
  show ((Z k n).z.val + (Z k n).z.val
        + sumFin k (fun i => ((Z k n).a i).val * ((Z k n).c i).val)
        + sumFin k (fun i => (((Z k n).a i).val + ((Z k n).a i).val) / n)
        + k * n
        - sumFin k (fun i => (((Z k n).c i).val + ((Z k n).c i).val) / n)) % n
      = 2 % n
  -- All horizontal coordinates of Z are 0; the cross and carry sums vanish.
  have hzval : (Z k n).z.val = 1 % n := rfl
  -- For n ≥ 2, 1 % n = 1.
  have h1mod : (1 : Nat) % n = 1 := Nat.mod_eq_of_lt (by omega)
  -- The three sumFins vanish.
  have h0val : (0 : Fin n).val = 0 := rfl
  have hcross : sumFin k (fun i => ((Z k n).a i).val * ((Z k n).c i).val) = 0 :=
    sumFin_eq_zero (fun _ => by
      show ((0 : Fin n).val) * ((0 : Fin n).val) = 0
      rw [h0val])
  have hcA : sumFin k (fun i => (((Z k n).a i).val + ((Z k n).a i).val) / n) = 0 :=
    sumFin_eq_zero (fun _ => by
      show ((0 : Fin n).val + (0 : Fin n).val) / n = 0
      rw [h0val]; exact Nat.zero_div n)
  have hcC : sumFin k (fun i => (((Z k n).c i).val + ((Z k n).c i).val) / n) = 0 :=
    sumFin_eq_zero (fun _ => by
      show ((0 : Fin n).val + (0 : Fin n).val) / n = 0
      rw [h0val]; exact Nat.zero_div n)
  rw [hzval, h1mod, hcross, hcA, hcC]
  -- Goal: (1 + 1 + 0 + 0 + k*n - 0) % n = 2 % n.
  -- Simplify: (2 + k*n) % n = 2 % n via Nat.add_mul_mod_self_right.
  show (1 + 1 + 0 + 0 + k * n - 0) % n = 2 % n
  have heq : 1 + 1 + 0 + 0 + k * n - 0 = 2 + k * n := by omega
  rw [heq, Nat.add_mul_mod_self_right]

/-- `Z k n * Z k n ≠ 1` for `n ≥ 3`: their `.z` coordinates differ
(`2 % n = 2 ≠ 0` for `n ≥ 3`). -/
private theorem Z_mul_Z_ne_one {k n : Nat} [NeZero n] (h3 : 3 ≤ n) :
    Z k n * Z k n ≠ (1 : X k n) := by
  intro h
  -- `.z` values must be equal if the elements are equal.
  have hz : ((Z k n * Z k n).z).val = ((1 : X k n).z).val := by rw [h]
  -- LHS = 2 % n; RHS = 0.
  rw [Z_mul_Z_z_val_eq (by omega : 2 ≤ n)] at hz
  -- (1 : X k n).z = (0 : Fin n) so .val = 0.
  have : ((1 : X k n).z).val = 0 := rfl
  rw [this] at hz
  -- 2 % n = 0 contradicts 3 ≤ n.
  have h2mod : (2 : Nat) % n = 2 := Nat.mod_eq_of_lt (by omega)
  rw [h2mod] at hz
  exact absurd hz (by decide)

/-- **H3.**  `Z k n ≠ invX k n (Z k n)` for `n ≥ 3`.  If they were equal,
then `Z * Z = invX Z * Z = 1` by `invX_mul`; but `Z * Z ≠ 1` by the
explicit `.z`-coordinate computation. -/
theorem Z_ne_invX_Z {k n : Nat} [NeZero n] (h3 : 3 ≤ n) :
    Z k n ≠ invX k n (Z k n) := by
  intro h
  -- From `Z = invX Z`, derive `Z * Z = 1` by rewriting the *second* `Z` to
  -- `invX Z` via `h` and applying `mul_invX`.
  have hZ2 : Z k n * Z k n = (1 : X k n) := by
    have hmul : Z k n * invX k n (Z k n) = (1 : X k n) := mul_invX k n (Z k n)
    -- Rewrite `invX Z` in `hmul` back to `Z` via `h`.
    rw [← h] at hmul
    exact hmul
  exact Z_mul_Z_ne_one h3 hZ2

/-! #### H4 — under a rooted `BlackAut`, `φ Z ∈ {Z, invX Z}` -/

/-- **H4.**  If `φ : BlackAut k n` is rooted, then `φ.toFun (Z k n)` is either
`Z k n` or `invX k n (Z k n)`.

Proof: `redPred k n 1 (Z k n)` by `root_red_Z` (Phase 3).  `φ` preserves
`redPred` via `BlackAut.maps_redPred_iff`, so `redPred k n (φ 1) (φ Z)`.
With `hroot : φ 1 = 1`, this becomes `redPred k n 1 (φ Z)`, and
`root_red_iff` gives `φ Z ∈ {Z, invX Z}`. -/
theorem rooted_maps_Z_cases
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) {φ : BlackAut k n}
    (hroot : IsRooted φ) :
    φ.toFun (Z k n) = Z k n ∨ φ.toFun (Z k n) = invX k n (Z k n) := by
  -- redPred 1 Z holds (Phase 3).
  have h1Z : redPred k n 1 (Z k n) := root_red_Z hn
  -- Push through φ via maps_redPred_iff.
  have hφ : redPred k n (φ.toFun (1 : X k n)) (φ.toFun (Z k n)) :=
    (φ.maps_redPred_iff k n).mp h1Z
  -- Use rootedness.
  rw [hroot] at hφ
  -- Apply root_red_iff.
  exact (root_red_iff hn (φ.toFun (Z k n))).mp hφ

/-- **H4 dual.**  Under a rooted `BlackAut`, `φ (invX Z) ∈ {Z, invX Z}`.
Same proof as `rooted_maps_Z_cases` but using `root_red_Zinv` for the
initial `redPred 1 (invX Z)`. -/
theorem rooted_maps_invX_Z_cases
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) {φ : BlackAut k n}
    (hroot : IsRooted φ) :
    φ.toFun (invX k n (Z k n)) = Z k n ∨
      φ.toFun (invX k n (Z k n)) = invX k n (Z k n) := by
  have h1Zinv : redPred k n 1 (invX k n (Z k n)) := root_red_Zinv hn
  have hφ : redPred k n (φ.toFun (1 : X k n)) (φ.toFun (invX k n (Z k n))) :=
    (φ.maps_redPred_iff k n).mp h1Zinv
  rw [hroot] at hφ
  exact (root_red_iff hn (φ.toFun (invX k n (Z k n)))).mp hφ

/-! #### H5 — injectivity packaging: `φ (invX Z)` is determined by `φ Z` -/

/-- **H5.**  If `φ : BlackAut k n` is rooted and `φ Z = Z`, then
`φ (invX Z) = invX Z`.

Proof: by `rooted_maps_invX_Z_cases`, `φ (invX Z) ∈ {Z, invX Z}`.  If it
were `Z`, then `φ (invX Z) = Z = φ Z` (using the hypothesis), and
`BlackAut.injective` would give `invX Z = Z`, contradicting `Z_ne_invX_Z`. -/
theorem rooted_maps_invX_Z_of_Z
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) {φ : BlackAut k n}
    (hroot : IsRooted φ) (hφZ : φ.toFun (Z k n) = Z k n) :
    φ.toFun (invX k n (Z k n)) = invX k n (Z k n) := by
  rcases rooted_maps_invX_Z_cases hn hroot with hcase | hcase
  · -- φ (invX Z) = Z; combine with hφZ to get φ (invX Z) = φ Z; inject to get invX Z = Z.
    exfalso
    have heq : φ.toFun (invX k n (Z k n)) = φ.toFun (Z k n) := by rw [hcase, hφZ]
    have hZZ : invX k n (Z k n) = Z k n := φ.injective heq
    exact (Z_ne_invX_Z (by omega : 3 ≤ n)) hZZ.symm
  · exact hcase

/-- **H5 dual.**  If `φ : BlackAut k n` is rooted and `φ Z = invX Z`, then
`φ (invX Z) = Z`.  Same injectivity argument. -/
theorem rooted_maps_invX_Z_of_invX_Z
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) {φ : BlackAut k n}
    (hroot : IsRooted φ) (hφZ : φ.toFun (Z k n) = invX k n (Z k n)) :
    φ.toFun (invX k n (Z k n)) = Z k n := by
  rcases rooted_maps_invX_Z_cases hn hroot with hcase | hcase
  · exact hcase
  · -- φ (invX Z) = invX Z = φ Z; inject to get invX Z = Z.
    exfalso
    have heq : φ.toFun (invX k n (Z k n)) = φ.toFun (Z k n) := by rw [hcase, hφZ]
    have hZZ : invX k n (Z k n) = Z k n := φ.injective heq
    exact (Z_ne_invX_Z (by omega : 3 ≤ n)) hZZ.symm

/-! ### T1 — `φ` preserves `zEpsPow (qSign d)` up to the image direction -/

/-- **T1: `qHolonomy_preserved`.**  Under a rooted `BlackAut`,
`φ (zEpsPow (qSign d))` equals `zEpsPow (qSign (rootDirMap ... d))`.

Proof: apply `maps_axis_word_by_rootDirMap` at `r = n` (where `n` is the
order-of-axis exponent); both sides reduce via `evalWord_axis_n` to the
target. -/
theorem qHolonomy_preserved
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) (hroot : IsRooted φ) (d : SignedAxis k) :
    φ.toFun (zEpsPow k n (qSign d)) =
      zEpsPow k n
        (qSign (rootDirMap (BlackAut.toTorusAut hn φ)
          (BlackAut.toTorusAut_rooted hn hroot) hn d)) := by
  -- Apply the 9c-1 reconstruction at r = n.
  have hword := maps_axis_word_by_rootDirMap hn φ hroot d n
  -- Rewrite LHS via evalWord_axis_n.
  rw [evalWord_axis_n] at hword
  -- Rewrite RHS via evalWord_axis_n.
  rw [evalWord_axis_n] at hword
  exact hword

/-! ### T2 — qSign preservation cases (binary disjunct) -/

/-- **T2: `qSign_preservation_cases`.**  Under a rooted `BlackAut`, either:
  * `φ Z = Z` and `qSign (rootDirMap ... d) = qSign d` for every `d`; or
  * `φ Z = invX Z` and `qSign (rootDirMap ... d) = -qSign d` for every `d`.

Proof: split on `rooted_maps_Z_cases` (φ Z ∈ {Z, invX Z}).  In each
branch, apply `qHolonomy_preserved` to derive
`φ (zEpsPow (qSign d)) = zEpsPow (qSign (rootDirMap d))`, then 4-case on
`qSign d × qSign (rootDirMap d) ∈ {(1,1), (1,-1), (-1,1), (-1,-1)}` using
`qSign_eq_one_or_neg_one` and the `zEpsPow_one`/`zEpsPow_neg_one` simp
lemmas.  The contradictory subcases close via `Z_ne_invX_Z` (and the
companion `rooted_maps_invX_Z_of_Z` / `rooted_maps_invX_Z_of_invX_Z` for
the `φ (invX Z)` branches). -/
theorem qSign_preservation_cases
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) (hroot : IsRooted φ) :
    (φ.toFun (Z k n) = Z k n ∧
      ∀ d, qSign (rootDirMap (BlackAut.toTorusAut hn φ)
        (BlackAut.toTorusAut_rooted hn hroot) hn d) = qSign d) ∨
    (φ.toFun (Z k n) = invX k n (Z k n) ∧
      ∀ d, qSign (rootDirMap (BlackAut.toTorusAut hn φ)
        (BlackAut.toTorusAut_rooted hn hroot) hn d) = - qSign d) := by
  -- Abbreviate the image direction.
  let dM : SignedAxis k → SignedAxis k :=
    fun d => rootDirMap (BlackAut.toTorusAut hn φ)
      (BlackAut.toTorusAut_rooted hn hroot) hn d
  -- The basic identity from qHolonomy_preserved.
  have hQH : ∀ d : SignedAxis k,
      φ.toFun (zEpsPow k n (qSign d)) = zEpsPow k n (qSign (dM d)) :=
    fun d => qHolonomy_preserved hn φ hroot d
  -- Case-split on φ Z.
  rcases rooted_maps_Z_cases hn hroot with hZcase | hZcase
  · -- φ Z = Z.  Also have φ (invX Z) = invX Z by H5.
    have hZinv : φ.toFun (invX k n (Z k n)) = invX k n (Z k n) :=
      rooted_maps_invX_Z_of_Z hn hroot hZcase
    -- Show qSign (dM d) = qSign d for every d.
    refine Or.inl ⟨hZcase, ?_⟩
    intro d
    -- Build the φ-identity at d.
    have hφd := hQH d
    -- Case-split on qSign d and qSign (dM d).
    rcases qSign_eq_one_or_neg_one d with hd | hd
    · -- qSign d = 1.
      rw [hd] at hφd
      -- LHS = φ (zEpsPow 1) = φ Z = Z.
      rw [zEpsPow_one] at hφd
      rw [hZcase] at hφd
      -- hφd : Z = zEpsPow k n (qSign (dM d))
      rcases qSign_eq_one_or_neg_one (dM d) with hdm | hdm
      · -- qSign (dM d) = 1 — matches; rewrite goal.
        rw [hdm, hd]
      · -- qSign (dM d) = -1: zEpsPow (-1) = invX Z, contradiction Z = invX Z.
        rw [hdm, zEpsPow_neg_one] at hφd
        exact absurd hφd (Z_ne_invX_Z (by omega : 3 ≤ n))
    · -- qSign d = -1.
      rw [hd] at hφd
      -- LHS = φ (zEpsPow (-1)) = φ (invX Z) = invX Z.
      rw [zEpsPow_neg_one] at hφd
      rw [hZinv] at hφd
      -- hφd : invX Z = zEpsPow k n (qSign (dM d))
      rcases qSign_eq_one_or_neg_one (dM d) with hdm | hdm
      · -- qSign (dM d) = 1: zEpsPow 1 = Z, so invX Z = Z, contradiction.
        rw [hdm, zEpsPow_one] at hφd
        exact absurd hφd.symm (Z_ne_invX_Z (by omega : 3 ≤ n))
      · rw [hdm, hd]
  · -- φ Z = invX Z.  Also have φ (invX Z) = Z by H5.
    have hZinv : φ.toFun (invX k n (Z k n)) = Z k n :=
      rooted_maps_invX_Z_of_invX_Z hn hroot hZcase
    refine Or.inr ⟨hZcase, ?_⟩
    intro d
    have hφd := hQH d
    rcases qSign_eq_one_or_neg_one d with hd | hd
    · -- qSign d = 1.
      rw [hd] at hφd
      rw [zEpsPow_one] at hφd
      rw [hZcase] at hφd
      -- hφd : invX Z = zEpsPow k n (qSign (dM d))
      rcases qSign_eq_one_or_neg_one (dM d) with hdm | hdm
      · -- qSign (dM d) = 1: zEpsPow 1 = Z, contradiction invX Z = Z.
        rw [hdm, zEpsPow_one] at hφd
        exact absurd hφd.symm (Z_ne_invX_Z (by omega : 3 ≤ n))
      · -- qSign (dM d) = -1: matches.  Show -qSign d = -1 = qSign (dM d).
        rw [hdm, hd]
    · -- qSign d = -1.
      rw [hd] at hφd
      rw [zEpsPow_neg_one] at hφd
      rw [hZinv] at hφd
      -- hφd : Z = zEpsPow k n (qSign (dM d))
      rcases qSign_eq_one_or_neg_one (dM d) with hdm | hdm
      · -- matches: qSign (dM d) = 1, -qSign d = 1.
        rw [hdm, hd]; decide
      · -- contradiction: zEpsPow (-1) = invX Z = Z.
        rw [hdm, zEpsPow_neg_one] at hφd
        exact absurd hφd (Z_ne_invX_Z (by omega : 3 ≤ n))

end Extraspecial
