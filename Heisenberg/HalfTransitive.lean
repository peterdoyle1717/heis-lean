/-
# Heisenberg.HalfTransitive — left-multiplication automorphisms and vertex transitivity

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` (no
kernel-evaluation tactic).

Left multiplication by a fixed group element `g : Q n` is a black-graph
automorphism `leftMulAut n g : BlackAut n`.  Its inverse is left multiplication
by `Q.invQ g`, and it preserves black adjacency because the four black steps are
*right* translates `· * evalStep s`, which commute past left multiplication via
associativity (and left cancellation in the reverse direction).

Since `(q * invQ p) * p = q`, the family `leftMulAut` already acts transitively
on vertices: for any `p q : Q n` there is a black-graph automorphism carrying
`p` to `q` (`vertex_transitive_black`).

This is the structural layer only.  The `a ↔ c` swap automorphism, signed
permutations, edge-transitivity, and the failure of arc-transitivity are handled
in later files.
-/

import Heisenberg.Descent

namespace Heisenberg

namespace Q

variable {n : Nat}

/-! ### Left multiplication is a black-graph automorphism -/

/-- **Left multiplication by `g`** as a black-graph automorphism.  The inverse is
left multiplication by `Q.invQ g`; the two inverse laws are associativity plus
the inverse laws on `Q n`.  Black adjacency is preserved because a black edge
`p → p * evalStep s` is a right translate, and left multiplication by `g`
reassociates `g * (p * evalStep s) = (g * p) * evalStep s` (forward), with the
reverse direction supplied by left cancellation of `g`. -/
def leftMulAut (n : Nat) [NeZero n] (g : Q n) : BlackAut n where
  toFun := fun x => g * x
  invFun := fun x => Q.invQ g * x
  left_inv := fun x => by
    show Q.invQ g * (g * x) = x
    rw [← mul_assoc_Q, invQ_mul_Q, one_mul_Q]
  right_inv := fun x => by
    show g * (Q.invQ g * x) = x
    rw [← mul_assoc_Q, mul_invQ_Q, one_mul_Q]
  map_black := by
    intro p q
    rw [blackAdjP_iff_exists_step, blackAdjP_iff_exists_step]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, by rw [← mul_assoc_Q]⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, left_cancel_Q n g q (p * Q.evalStep (n := n) s)
                  (by rw [hs, mul_assoc_Q])⟩

/-- The underlying map of `leftMulAut n g` is left multiplication by `g`. -/
theorem leftMulAut_apply (n : Nat) [NeZero n] (g x : Q n) :
    (leftMulAut n g).toFun x = g * x := rfl

/-! ### Vertex transitivity of the black-graph automorphism group -/

/-- **The automorphism group acts transitively on vertices.**  For any
`p q : Q n` the left-multiplication automorphism by `q * Q.invQ p` carries `p`
to `q`, since `(q * Q.invQ p) * p = q * (Q.invQ p * p) = q * Q.one n = q`. -/
theorem vertex_transitive_black (n : Nat) [NeZero n] :
    ∀ p q : Q n, ∃ φ : BlackAut n, φ.toFun p = q := by
  intro p q
  refine ⟨leftMulAut n (q * Q.invQ p), ?_⟩
  show (q * Q.invQ p) * p = q
  rw [mul_assoc_Q, invQ_mul_Q, mul_one_Q]

/-! ### Composition of black-graph automorphisms -/

/-- **Composition** of two black-graph automorphisms.  The forward map is
`x ↦ φ (ψ x)`, the inverse map is `x ↦ ψ⁻¹ (φ⁻¹ x)`, the inverse laws peel the
inner automorphism's law after the outer one's, and adjacency preservation is the
transitivity of the two `map_black` equivalences. -/
def BlackAut.comp (n : Nat) [NeZero n] (φ ψ : BlackAut n) : BlackAut n where
  toFun := fun x => φ.toFun (ψ.toFun x)
  invFun := fun x => ψ.invFun (φ.invFun x)
  left_inv := fun x => by rw [φ.left_inv, ψ.left_inv]
  right_inv := fun x => by rw [ψ.right_inv, φ.right_inv]
  map_black := Iff.trans ψ.map_black φ.map_black

/-- The underlying map of `BlackAut.comp n φ ψ` is `x ↦ φ (ψ x)`. -/
theorem BlackAut.comp_apply (n : Nat) [NeZero n] (φ ψ : BlackAut n) (x : Q n) :
    (BlackAut.comp n φ ψ).toFun x = φ.toFun (ψ.toFun x) := rfl

/-! ### Undirected-edge transport -/

/-- `mapsUEdge n φ p q r s` says the automorphism `φ` carries the *undirected*
edge `{p, q}` onto the undirected edge `{r, s}`: either `φ p = r ∧ φ q = s`, or
`φ p = s ∧ φ q = r`. -/
def mapsUEdge (n : Nat) [NeZero n] (φ : BlackAut n) (p q r s : Q n) : Prop :=
  (φ.toFun p = r ∧ φ.toFun q = s) ∨ (φ.toFun p = s ∧ φ.toFun q = r)

/-- **Edge transitivity of the black graph (as a target Prop).**  For any two
black edges `{p, q}` and `{r, s}` there is a black-graph automorphism mapping the
first undirected edge onto the second. -/
def edgeTransitiveBlack (n : Nat) [NeZero n] : Prop :=
  ∀ {p q r s : Q n}, blackAdjP n p q → blackAdjP n r s →
    ∃ φ : BlackAut n, mapsUEdge n φ p q r s

/-- **Composition transport for undirected edges.**  If `ψ` maps `{p, q}` onto
`{r, s}` and `φ` maps `{r, s}` onto `{u, v}`, then the composite `φ ∘ ψ` maps
`{p, q}` onto `{u, v}`.  The four disjunct cases compose the two edge directions. -/
theorem mapsUEdge_comp (n : Nat) [NeZero n] {φ ψ : BlackAut n} {p q r s u v : Q n}
    (h1 : mapsUEdge n ψ p q r s) (h2 : mapsUEdge n φ r s u v) :
    mapsUEdge n (BlackAut.comp n φ ψ) p q u v := by
  simp only [mapsUEdge, BlackAut.comp_apply] at *
  rcases h1 with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rcases h2 with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · exact Or.inl ⟨by rw [hp, hr], by rw [hq, hs]⟩
  · exact Or.inr ⟨by rw [hp, hr], by rw [hq, hs]⟩
  · exact Or.inr ⟨by rw [hp, hs], by rw [hq, hr]⟩
  · exact Or.inl ⟨by rw [hp, hs], by rw [hq, hr]⟩

end Q

end Heisenberg
