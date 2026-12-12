import Extraspecial.Symmetry

/-!
# Extraspecial.EdgeTransitive — edge transitivity of the rank-`k` black graph

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` and `k`
(no kernel-evaluation tactic).

This is the rank-`k` generalization of `Heisenberg/HalfTransitive.lean`
(`BlackAut.comp`/`mapsUEdge`/`edgeTransitiveBlack`) and
`Heisenberg/EdgeTransitive.lean` (`mapsUEdge_inv`/`standardize_edge_to_a`/
`edge_transitive_black`), with `Q n` replaced by `X k n`.

`BlackAut`s compose (`BlackAut.comp`) and invert (`BlackAut.inv`); the latter
needs the `map_black` equivalence pulled back along `right_inv`.  Undirected-edge
transport (`mapsUEdge`) is functorial under composition (`mapsUEdge_comp`) and
inversion (`mapsUEdge_inv`).

The main result `standardize_edge_to_A0` shows every black edge can be carried to
the canonical edge `{1, A 0}` by a black-graph automorphism.  Writing a black
edge as `{p, p · evalStep s}`, left multiplication by `invX k n p`
(`leftMulAut`) sends `p ↦ 1` and `p · evalStep s ↦ evalStep s`; the four step
cases `evalStep s ∈ {A i, A i⁻¹, C i, C i⁻¹}` are then driven to `{1, A 0}` by
composing the global swap (`globalSwapAut`, sending `C i ↦ A i`), left
multiplication by `A i`/`C i` (to flip an inverse generator back), and the block
transposition `moveToZero i` (`blockPermAut`, sending `A i ↦ A 0`).

Edge transitivity of the black graph itself (`edge_transitive_black`) follows by
standardizing both edges to `{1, A 0}` and composing one transport with the
inverse of the other (`mapsUEdge_comp` + `mapsUEdge_inv`).
-/

namespace Extraspecial

/-! ### Composition of black-graph automorphisms -/

/-- **Composition** of two black-graph automorphisms.  The forward map is
`x ↦ φ (ψ x)`, the inverse map is `x ↦ ψ⁻¹ (φ⁻¹ x)`, the inverse laws peel the
inner automorphism's law after the outer one's, and adjacency preservation is the
transitivity of the two `map_black` equivalences. -/
def BlackAut.comp (k n : Nat) [NeZero n] (φ ψ : BlackAut k n) : BlackAut k n where
  toFun := fun x => φ.toFun (ψ.toFun x)
  invFun := fun x => ψ.invFun (φ.invFun x)
  left_inv := fun x => by rw [φ.left_inv, ψ.left_inv]
  right_inv := fun x => by rw [ψ.right_inv, φ.right_inv]
  map_black := fun p q => Iff.trans (ψ.map_black p q) (φ.map_black _ _)

/-- The underlying map of `BlackAut.comp k n φ ψ` is `x ↦ φ (ψ x)`. -/
theorem BlackAut.comp_apply (k n : Nat) [NeZero n] (φ ψ : BlackAut k n) (x : X k n) :
    (BlackAut.comp k n φ ψ).toFun x = φ.toFun (ψ.toFun x) := rfl

/-! ### Inverse of a black-graph automorphism -/

/-- **Inverse** of a black-graph automorphism.  The forward map is `φ.invFun`,
the inverse map is `φ.toFun`, and the two inverse laws are `φ.right_inv`/
`φ.left_inv`.  Adjacency preservation is `φ.map_black` instantiated at
`φ.invFun p`, `φ.invFun q`, rewritten by `φ.right_inv` on both sides. -/
def BlackAut.inv (k n : Nat) [NeZero n] (φ : BlackAut k n) : BlackAut k n where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_black := fun p q => by
    constructor
    · intro h
      have := (φ.map_black (φ.invFun p) (φ.invFun q)).mpr
      rw [φ.right_inv, φ.right_inv] at this
      exact this h
    · intro h
      have := (φ.map_black (φ.invFun p) (φ.invFun q)).mp h
      rwa [φ.right_inv, φ.right_inv] at this

/-- The underlying map of `BlackAut.inv k n φ` is `φ.invFun`. -/
theorem BlackAut.inv_apply (k n : Nat) [NeZero n] (φ : BlackAut k n) (x : X k n) :
    (BlackAut.inv k n φ).toFun x = φ.invFun x := rfl

/-! ### Undirected-edge transport -/

/-- `mapsUEdge k n φ p q r s` says the automorphism `φ` carries the *undirected*
edge `{p, q}` onto the undirected edge `{r, s}`: either `φ p = r ∧ φ q = s`, or
`φ p = s ∧ φ q = r`. -/
def mapsUEdge (k n : Nat) [NeZero n] (φ : BlackAut k n) (p q r s : X k n) : Prop :=
  (φ.toFun p = r ∧ φ.toFun q = s) ∨ (φ.toFun p = s ∧ φ.toFun q = r)

/-- **Composition transport for undirected edges.**  If `ψ` maps `{p, q}` onto
`{r, s}` and `φ` maps `{r, s}` onto `{u, v}`, then the composite `φ ∘ ψ` maps
`{p, q}` onto `{u, v}`.  The four disjunct cases compose the two edge directions. -/
theorem mapsUEdge_comp (k n : Nat) [NeZero n] {φ ψ : BlackAut k n} {p q r s u v : X k n}
    (h1 : mapsUEdge k n ψ p q r s) (h2 : mapsUEdge k n φ r s u v) :
    mapsUEdge k n (BlackAut.comp k n φ ψ) p q u v := by
  simp only [mapsUEdge, BlackAut.comp_apply] at *
  rcases h1 with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rcases h2 with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · exact Or.inl ⟨by rw [hp, hr], by rw [hq, hs]⟩
  · exact Or.inr ⟨by rw [hp, hr], by rw [hq, hs]⟩
  · exact Or.inr ⟨by rw [hp, hs], by rw [hq, hr]⟩
  · exact Or.inl ⟨by rw [hp, hs], by rw [hq, hr]⟩

/-- **Inverse edge transport.**  If `φ` carries the undirected edge `{p, q}` onto
`{r, s}`, then `φ⁻¹ = BlackAut.inv k n φ` carries `{r, s}` back onto `{p, q}`.
`(BlackAut.inv k n φ).toFun` is `φ.invFun` (definitionally), and each conjunct is
an application of `φ.left_inv` after rewriting the relevant `φ.toFun · = ·`. -/
theorem mapsUEdge_inv (k n : Nat) [NeZero n] {φ : BlackAut k n} {p q r s : X k n}
    (h : mapsUEdge k n φ p q r s) : mapsUEdge k n (BlackAut.inv k n φ) r s p q := by
  simp only [mapsUEdge, BlackAut.inv_apply] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [← h1]; exact φ.left_inv p, by rw [← h2]; exact φ.left_inv q⟩
  · exact Or.inr ⟨by rw [← h2]; exact φ.left_inv q, by rw [← h1]; exact φ.left_inv p⟩

/-! ### Edge transitivity (target Prop) -/

/-- **Edge transitivity of the black graph (as a target Prop).**  For any two
black edges `{p, q}` and `{r, s}` there is a black-graph automorphism mapping the
first undirected edge onto the second. -/
def edgeTransitiveBlack (k n : Nat) [NeZero n] : Prop :=
  ∀ {p q r s : X k n}, blackAdjP k n p q → blackAdjP k n r s →
    ∃ φ : BlackAut k n, mapsUEdge k n φ p q r s

/-! ### Standardizing any black edge to `{1, A 0}` -/

/-- **Standardize a black edge to `{1, A 0}`.**  Every black edge `{p, q}` is
carried onto the canonical edge `{1, A 0}` by some black-graph automorphism.

Write `q = p · evalStep s`.  Left multiplication by `invX k n p`
(`leftMulAut k n (invX k n p)`) sends `p ↦ 1` (`invX_mul`) and
`p · evalStep s ↦ evalStep s` (`mul_assoc_X`/`invX_mul`/`one_mul_X`).  Then per
step (chaining with `mapsUEdge_comp`):

* `Ap i` (`evalStep = A i`): post-compose the block transposition `moveToZero i`
  (`blockPermAut`), sending `1 ↦ 1` (`permX_one`) and `A i ↦ A 0`
  (`permX_A` + `moveToZero_toFun_i`).
* `Cp i` (`evalStep = C i`): the global swap (`globalSwapAut`, `swapX_C : C i ↦
  A i`, `swapX_one : 1 ↦ 1`) lands `{1, A i}`, then `moveToZero i` lands `{1, A 0}`.
* `Am i` (`evalStep = A i⁻¹`): left multiplication by `A i` sends `1 ↦ A i`
  (`mul_one_X`) and `A i⁻¹ ↦ 1` (`mul_invX`), i.e. the edge `{1, A i}` read in the
  other direction (`Or.inr`); then `moveToZero i` lands `{1, A 0}`.
* `Cm i` (`evalStep = C i⁻¹`): left multiplication by `C i` lands `{1, C i}`
  (`Or.inr`, `mul_one_X`/`mul_invX`), the global swap lands `{1, A i}`, then
  `moveToZero i` lands `{1, A 0}`. -/
theorem standardize_edge_to_A0 (k n : Nat) [NeZero n] [NeZero k] {p q : X k n}
    (h : blackAdjP k n p q) : ∃ φ : BlackAut k n, mapsUEdge k n φ p q 1 (A 0) := by
  obtain ⟨s, rfl⟩ := h
  -- Base automorphism `L = leftMulAut k n (invX k n p)`:
  --   `L p = 1`, `L (p * evalStep s) = evalStep s`.
  have h0p : (leftMulAut k n (invX k n p)).toFun p = 1 := by
    rw [leftMulAut_apply]; exact invX_mul k n p
  have h0q : (leftMulAut k n (invX k n p)).toFun (p * evalStep s) = evalStep s := by
    rw [leftMulAut_apply, ← mul_assoc_X, invX_mul, one_mul_X]
  -- After `L`, the edge `{p, p*evalStep s}` lands on `{1, evalStep s}`.
  have hbase : mapsUEdge k n (leftMulAut k n (invX k n p)) p (p * evalStep s) 1 (evalStep s) :=
    Or.inl ⟨h0p, h0q⟩
  -- The block transposition `B i = blockPermAut (moveToZero i)`: {1, A i} → {1, A 0}.
  have hB_edge : ∀ i : Fin k,
      mapsUEdge k n (blockPermAut k n (moveToZero i)) 1 (A i) 1 (A 0) := by
    intro i
    refine Or.inl ⟨?_, ?_⟩
    · show permX k n (moveToZero i) 1 = 1; exact permX_one k n (moveToZero i)
    · show permX k n (moveToZero i) (A i) = A 0; rw [permX_A, moveToZero_toFun_i]
  -- The global swap `G = globalSwapAut`: {1, C i} → {1, A i}.
  have hG_edge : ∀ i : Fin k, mapsUEdge k n (globalSwapAut k n) 1 (C i) 1 (A i) := by
    intro i
    refine Or.inl ⟨?_, ?_⟩
    · show swapX k n 1 = 1; exact swapX_one k n
    · show swapX k n (C i) = A i; exact swapX_C k n i
  cases s with
  | Ap i =>
    -- evalStep = A i.  Post-compose `B i`: {1, A i} → {1, A 0}.
    exact ⟨BlackAut.comp k n (blockPermAut k n (moveToZero i)) (leftMulAut k n (invX k n p)),
      mapsUEdge_comp k n hbase (hB_edge i)⟩
  | Am i =>
    -- evalStep = invX (A i).  Left-mult by `A i` reads {1, A i⁻¹} as {1, A i}
    -- backwards (1 ↦ A i, A i⁻¹ ↦ 1), then `B i` → {1, A 0}.
    have hM_edge : mapsUEdge k n (leftMulAut k n (A i)) 1 (invX k n (A i)) 1 (A i) := by
      refine Or.inr ⟨?_, ?_⟩
      · rw [leftMulAut_apply]; exact mul_one_X k n (A i)
      · rw [leftMulAut_apply]; exact mul_invX k n (A i)
    have hLM := mapsUEdge_comp k n hbase hM_edge
    exact ⟨BlackAut.comp k n (blockPermAut k n (moveToZero i))
        (BlackAut.comp k n (leftMulAut k n (A i)) (leftMulAut k n (invX k n p))),
      mapsUEdge_comp k n hLM (hB_edge i)⟩
  | Cp i =>
    -- evalStep = C i.  Swap → {1, A i}, then `B i` → {1, A 0}.
    have hLG := mapsUEdge_comp k n hbase (hG_edge i)
    exact ⟨BlackAut.comp k n (blockPermAut k n (moveToZero i))
        (BlackAut.comp k n (globalSwapAut k n) (leftMulAut k n (invX k n p))),
      mapsUEdge_comp k n hLG (hB_edge i)⟩
  | Cm i =>
    -- evalStep = invX (C i).  Left-mult by `C i` reads {1, C i⁻¹} as {1, C i}
    -- backwards, swap → {1, A i}, then `B i` → {1, A 0}.
    have hM_edge : mapsUEdge k n (leftMulAut k n (C i)) 1 (invX k n (C i)) 1 (C i) := by
      refine Or.inr ⟨?_, ?_⟩
      · rw [leftMulAut_apply]; exact mul_one_X k n (C i)
      · rw [leftMulAut_apply]; exact mul_invX k n (C i)
    have hLM := mapsUEdge_comp k n hbase hM_edge
    have hLMG := mapsUEdge_comp k n hLM (hG_edge i)
    exact ⟨BlackAut.comp k n (blockPermAut k n (moveToZero i))
        (BlackAut.comp k n (globalSwapAut k n)
          (BlackAut.comp k n (leftMulAut k n (C i)) (leftMulAut k n (invX k n p)))),
      mapsUEdge_comp k n hLMG (hB_edge i)⟩

/-! ### Edge transitivity of the black graph -/

/-- **Edge transitivity of the black graph.**  Any black edge `{p, q}` can be
carried onto any black edge `{r, s}` by a black-graph automorphism.  Standardize
both edges to the canonical `{1, A 0}` (`standardize_edge_to_A0`), invert the
second transport (`mapsUEdge_inv`), and compose (`mapsUEdge_comp`): the composite
`BlackAut.comp k n (BlackAut.inv k n φ2) φ1` carries `{p, q}` onto `{1, A 0}` onto
`{r, s}`. -/
theorem edge_transitive_black (k n : Nat) [NeZero n] [NeZero k] : edgeTransitiveBlack k n := by
  intro p q r s hpq hrs
  obtain ⟨φ1, h1⟩ := standardize_edge_to_A0 k n hpq
  obtain ⟨φ2, h2⟩ := standardize_edge_to_A0 k n hrs
  exact ⟨BlackAut.comp k n (BlackAut.inv k n φ2) φ1,
    mapsUEdge_comp k n h1 (mapsUEdge_inv k n h2)⟩

end Extraspecial
