import Heisenberg.NoArc

/-!
# Final bundle: the black Cayley graph of `Q n` is half-transitive (`n ≥ 5`)

This file assembles the headline result from the three pillars already proved:

* **vertex-transitivity** — `vertex_transitive_black` (`HalfTransitive.lean`);
* **edge-transitivity** — `edge_transitive_black` (`EdgeTransitive.lean`);
* **failure of arc-transitivity** — `no_rooted_maps_a_to_ainv` (`NoArc.lean`).

It packages them as `halfTransitiveBlack_nge5`.
-/

namespace Heisenberg

namespace Q

/-- **Vertex-transitivity** of the black graph: some automorphism carries any vertex to any other. -/
def vertexTransitiveBlack (n : Nat) [NeZero n] : Prop :=
  ∀ p q : Q n, ∃ φ : BlackAut n, φ.toFun p = q

/-- **Arc-transitivity** of the black graph: the ordered analogue of edge-transitivity.  For any two
black *arcs* (ordered adjacent pairs) `(p,q)` and `(r,s)`, some automorphism carries the first
*ordered* pair onto the second — `φ p = r ∧ φ q = s`, with NO flip allowed (contrast `mapsUEdge`). -/
def arcTransitiveBlack (n : Nat) [NeZero n] : Prop :=
  ∀ {p q r s : Q n}, blackAdjP n p q → blackAdjP n r s →
    ∃ φ : BlackAut n, φ.toFun p = r ∧ φ.toFun q = s

theorem vertexTransitiveBlack_n (n : Nat) [NeZero n] : vertexTransitiveBlack n :=
  vertex_transitive_black n

/-- **The black graph is NOT arc-transitive (`n ≥ 5`).**  If it were, mapping the arc `(1,a)` onto the
arc `(1,a⁻¹)` would yield an automorphism fixing `1` (hence rooted) and sending `a` to `a⁻¹` — which
`no_rooted_maps_a_to_ainv` forbids. -/
theorem not_arcTransitiveBlack (n : Nat) [NeZero n] (hn : 5 ≤ n) : ¬ arcTransitiveBlack n := by
  intro hAT
  have h1 : blackAdjP n (Q.one n) (Q.a n) := Or.inl (one_mul_Q n (Q.a n)).symm
  have h2 : blackAdjP n (Q.one n) (Q.inv (Q.a n)) := Or.inr (Or.inl (one_mul_Q n (Q.inv (Q.a n))).symm)
  obtain ⟨φ, hp, hq⟩ := hAT h1 h2
  exact no_rooted_maps_a_to_ainv n hn ⟨φ, hp, hq⟩

/-- **Half-transitivity** (a.k.a. 1½-transitivity): vertex- and edge-transitive but not arc-transitive. -/
def halfTransitiveBlack (n : Nat) [NeZero n] : Prop :=
  vertexTransitiveBlack n ∧ edgeTransitiveBlack n ∧ ¬ arcTransitiveBlack n

/-- **Main theorem (`n ≥ 5`): the black Cayley graph of the finite Heisenberg quotient `Q n` is
half-transitive** — vertex-transitive and edge-transitive, but not arc-transitive. -/
theorem halfTransitiveBlack_nge5 (n : Nat) [NeZero n] (hn : 5 ≤ n) : halfTransitiveBlack n :=
  ⟨vertexTransitiveBlack_n n, edge_transitive_black n, not_arcTransitiveBlack n hn⟩

end Q

end Heisenberg
