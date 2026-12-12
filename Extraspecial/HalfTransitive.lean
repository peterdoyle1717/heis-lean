import Extraspecial.Graph

/-!
# Extraspecial.HalfTransitive — left-multiplication automorphisms and vertex transitivity

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` (no
kernel-evaluation tactic).

This is the rank-`k` generalization of `Heisenberg.Q.leftMulAut` /
`vertex_transitive_black` (`Heisenberg/HalfTransitive.lean`), with `Q n` replaced
by `X k n`.

Left multiplication by a fixed group element `g : X k n` is a black-graph
automorphism `leftMulAut k n g : BlackAut k n`.  Its inverse is left
multiplication by `invX k n g`, and it preserves black adjacency because the
black steps are *right* translates `· * evalStep s`, which commute past left
multiplication via associativity (and left cancellation in the reverse
direction).

Since `(q * invX k n p) * p = q`, the family `leftMulAut` already acts
transitively on vertices: for any `p q : X k n` there is a black-graph
automorphism carrying `p` to `q` (`vertex_transitive_black`).
-/

namespace Extraspecial

/-! ### Left multiplication is a black-graph automorphism -/

/-- **Left multiplication by `g`** as a black-graph automorphism.  The inverse is
left multiplication by `invX k n g`; the two inverse laws are associativity plus
the inverse laws on `X k n`.  Black adjacency is preserved because a black edge
`p → p * evalStep s` is a right translate, and left multiplication by `g`
reassociates `g * (p * evalStep s) = (g * p) * evalStep s` (forward), with the
reverse direction supplied by left cancellation of `g`. -/
def leftMulAut (k n : Nat) [NeZero n] (g : X k n) : BlackAut k n where
  toFun := fun x => g * x
  invFun := fun x => invX k n g * x
  left_inv := fun x => by
    show invX k n g * (g * x) = x
    rw [← mul_assoc_X, invX_mul, one_mul_X]
  right_inv := fun x => by
    show g * (invX k n g * x) = x
    rw [← mul_assoc_X, mul_invX, one_mul_X]
  map_black := fun p q => by
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, by rw [mul_assoc_X]⟩
    · rintro ⟨s, hs⟩
      refine ⟨s, left_cancel_X k n (x := g) ?_⟩
      rw [hs, mul_assoc_X]

/-- The underlying map of `leftMulAut k n g` is left multiplication by `g`. -/
theorem leftMulAut_apply (k n : Nat) [NeZero n] (g x : X k n) :
    (leftMulAut k n g).toFun x = g * x := rfl

/-! ### Vertex transitivity of the black-graph automorphism group -/

/-- **Vertex-transitivity of the rank-`k` black graph (as a target Prop).**  For
any `p q : X k n` there is a black-graph automorphism carrying `p` to `q`. -/
def vertexTransitiveBlack (k n : Nat) [NeZero n] : Prop :=
  ∀ p q : X k n, ∃ φ : BlackAut k n, φ.toFun p = q

/-- **The automorphism group acts transitively on vertices.**  For any
`p q : X k n` the left-multiplication automorphism by `q * invX k n p` carries
`p` to `q`, since `(q * invX k n p) * p = q * (invX k n p * p) = q * 1 = q`. -/
theorem vertex_transitive_black (k n : Nat) [NeZero n] : vertexTransitiveBlack k n := by
  intro p q
  refine ⟨leftMulAut k n (q * invX k n p), ?_⟩
  show (q * invX k n p) * p = q
  rw [mul_assoc_X, invX_mul, mul_one_X]

end Extraspecial
