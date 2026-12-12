/-
# Heisenberg.EdgeTransitive — standardizing black edges to `{1, a}`

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` (no
kernel-evaluation tactic).

Edge transport along a `BlackAut` inverts cleanly (`mapsUEdge_inv`): if `φ`
carries the undirected edge `{p, q}` onto `{r, s}` then `φ⁻¹` carries `{r, s}`
back onto `{p, q}`.

The main result `standardize_edge_to_a` shows every black edge can be moved to
the canonical edge `{Q.one n, Q.a n}` by a black-graph automorphism.  Writing a
black edge as `{p, p · evalStep s}` (`blackAdjP_iff_exists_step`), left
multiplication by `Q.invQ p` (`leftMulAut`) sends `p ↦ one` and
`p · evalStep s ↦ evalStep s`; the four step cases `evalStep s ∈ {a, a⁻¹, c,
c⁻¹}` are then driven to `{one, a}` using the swap automorphism (`swapAut`,
sending `c ↦ a`, `c⁻¹ ↦ a⁻¹`) and a further left multiplication by `Q.a n`
where the image is `a⁻¹` (so the undirected edge is `{one, a}` read in the other
direction).

Edge transitivity of the black graph itself (`edgeTransitiveBlack`) is the next
packet; it follows by composing two `standardize_edge_to_a` instances via
`mapsUEdge_comp` and `mapsUEdge_inv`.
-/
import Heisenberg.Swap

namespace Heisenberg

namespace Q

variable {n : Nat}

/-! ### A local cancellation: `a · a⁻¹ = one` -/

/-- **`a · a⁻¹ = one`.**  Routes through `reduce`: `a n = reduce n A`,
`a⁻¹ = reduce n A⁻¹`, so `a · a⁻¹ = reduce n (A · A⁻¹) = reduce n 1 = one n`
(`reduce_A`, `reduce_Ainv`, `reduce_mul`, `H.mul_inv_self'`, `reduce_one`).
Companion to `invQ_mul_Q` for the specific generator `a`. -/
theorem a_mul_inva (n : Nat) [NeZero n] : Q.a n * Q.inv (Q.a n) = Q.one n := by
  rw [← reduce_Ainv n, ← reduce_A n, ← reduce_mul, H.mul_inv_self', reduce_one]

/-! ### Edge transport inverts -/

/-- **Inverse edge transport.**  If `φ` carries the undirected edge `{p, q}`
onto `{r, s}`, then `φ⁻¹ = BlackAut.inv φ` carries `{r, s}` back onto `{p, q}`.
`(BlackAut.inv φ).toFun` is `φ.invFun` (definitionally), and each conjunct is an
application of `φ.left_inv` after rewriting the relevant `φ.toFun · = ·`. -/
theorem mapsUEdge_inv (n : Nat) [NeZero n] {φ : BlackAut n} {p q r s : Q n}
    (h : mapsUEdge n φ p q r s) : mapsUEdge n (BlackAut.inv φ) r s p q := by
  simp only [mapsUEdge, BlackAut.inv] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [← h1]; exact φ.left_inv p, by rw [← h2]; exact φ.left_inv q⟩
  · exact Or.inr ⟨by rw [← h2]; exact φ.left_inv q, by rw [← h1]; exact φ.left_inv p⟩

/-! ### Standardizing any black edge to `{one, a}` -/

/-- **Standardize a black edge to `{one, a}`.**  Every black edge `{p, q}` is
carried onto the canonical edge `{Q.one n, Q.a n}` by some black-graph
automorphism.

Write `q = p · evalStep s` (`blackAdjP_iff_exists_step`).  Left multiplication
by `Q.invQ p` (`leftMulAut n (Q.invQ p)`) sends `p ↦ one n` (`invQ_mul_Q`) and
`p · evalStep s ↦ evalStep s` (`mul_assoc_Q`/`invQ_mul_Q`/`one_mul_Q`).  Then per
step:

* `Ap` (`evalStep = a`): the bare left multiplication already lands `{one, a}`.
* `Cp` (`evalStep = c`): post-compose with the swap (`swapAut`, `swapQ_c : c ↦ a`,
  `swapQ_one : one ↦ one`).
* `Am` (`evalStep = a⁻¹`): post-compose with left multiplication by `a`, landing
  `p ↦ a` and `q ↦ a · a⁻¹ = one`, i.e. the edge `{one, a}` read backwards
  (`Or.inr`, using `a_mul_inva`).
* `Cm` (`evalStep = c⁻¹`): swap then left-multiply by `a`, landing `p ↦ a`,
  `q ↦ a · swapQ c⁻¹ = a · a⁻¹ = one` (`swapQ_cinv`, `a_mul_inva`), again
  `Or.inr`. -/
theorem standardize_edge_to_a (n : Nat) [NeZero n] {p q : Q n}
    (h : blackAdjP n p q) : ∃ φ : BlackAut n, mapsUEdge n φ p q (Q.one n) (Q.a n) := by
  obtain ⟨s, rfl⟩ := (blackAdjP_iff_exists_step n p q).1 h
  -- Base automorphism `φ0 = leftMulAut n (invQ p)`:
  --   `φ0 p = one`, `φ0 (p * evalStep s) = evalStep s`.
  have h0p : (leftMulAut n (Q.invQ p)).toFun p = Q.one n := by
    rw [leftMulAut_apply]; exact invQ_mul_Q n p
  have h0q : (leftMulAut n (Q.invQ p)).toFun (p * Q.evalStep s) = Q.evalStep s := by
    rw [leftMulAut_apply, ← mul_assoc_Q, invQ_mul_Q, one_mul_Q]
  cases s
  · -- Ap : evalStep = a n.  Witness `leftMulAut n (invQ p)`; `Or.inl`.
    refine ⟨leftMulAut n (Q.invQ p), ?_⟩
    simp only [mapsUEdge]
    refine Or.inl ⟨h0p, ?_⟩
    rw [h0q]; rfl
  · -- Am : evalStep = inv (a n).  Witness `comp (leftMulAut a) (leftMulAut invQ p)`; `Or.inr`.
    refine ⟨BlackAut.comp n (leftMulAut n (Q.a n)) (leftMulAut n (Q.invQ p)), ?_⟩
    simp only [mapsUEdge]
    refine Or.inr ⟨?_, ?_⟩
    · rw [BlackAut.comp_apply, h0p, leftMulAut_apply]; exact mul_one_Q n (Q.a n)
    · rw [BlackAut.comp_apply, h0q, leftMulAut_apply]; exact a_mul_inva n
  · -- Cp : evalStep = c n.  Witness `comp (swapAut) (leftMulAut invQ p)`; `Or.inl`.
    refine ⟨BlackAut.comp n (swapAut n) (leftMulAut n (Q.invQ p)), ?_⟩
    simp only [mapsUEdge]
    refine Or.inl ⟨?_, ?_⟩
    · rw [BlackAut.comp_apply, h0p]
      show swapQ n (Q.one n) = Q.one n
      exact swapQ_one n
    · rw [BlackAut.comp_apply, h0q]
      show swapQ n (Q.c n) = Q.a n
      exact swapQ_c n
  · -- Cm : evalStep = inv (c n).  Witness `comp (leftMulAut a) (comp (swapAut) (leftMulAut invQ p))`.
    refine ⟨BlackAut.comp n (leftMulAut n (Q.a n))
              (BlackAut.comp n (swapAut n) (leftMulAut n (Q.invQ p))), ?_⟩
    simp only [mapsUEdge]
    refine Or.inr ⟨?_, ?_⟩
    · rw [BlackAut.comp_apply, BlackAut.comp_apply, h0p]
      show (leftMulAut n (Q.a n)).toFun (swapQ n (Q.one n)) = Q.a n
      rw [swapQ_one, leftMulAut_apply]; exact mul_one_Q n (Q.a n)
    · rw [BlackAut.comp_apply, BlackAut.comp_apply, h0q]
      show (leftMulAut n (Q.a n)).toFun (swapQ n (Q.inv (Q.c n))) = Q.one n
      rw [swapQ_cinv, leftMulAut_apply]; exact a_mul_inva n

/-! ### Edge transitivity of the black graph -/

/-- **Edge transitivity of the black graph.**  Any black edge `{p, q}` can be
carried onto any black edge `{r, s}` by a black-graph automorphism.  Standardize
both edges to the canonical `{one, a}` (`standardize_edge_to_a`), invert the
second transport (`mapsUEdge_inv`), and compose (`mapsUEdge_comp`): the composite
`BlackAut.comp n (BlackAut.inv φ2) φ1` carries `{p, q}` onto `{one, a}` onto
`{r, s}`. -/
theorem edge_transitive_black (n : Nat) [NeZero n] : edgeTransitiveBlack n := by
  intro p q r s hpq hrs
  obtain ⟨φ1, h1⟩ := standardize_edge_to_a n hpq
  obtain ⟨φ2, h2⟩ := standardize_edge_to_a n hrs
  exact ⟨BlackAut.comp n (BlackAut.inv φ2) φ1, mapsUEdge_comp n h1 (mapsUEdge_inv n h2)⟩

end Q

end Heisenberg
