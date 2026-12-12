import Extraspecial.NoArc

/-!
# Extraspecial.Final — half-transitivity of the rank-`k` black graph (`n ≥ 5`)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

This is the **headline bundling packet** for the rank-`k` extraspecial
half-transitivity programme.  It assembles three pillars already proved:

  * **vertex-transitivity** — `vertex_transitive_black` (`HalfTransitive.lean`);
  * **edge-transitivity**   — `edge_transitive_black`   (`EdgeTransitive.lean`);
  * **failure of arc-transitivity** — `not_arcTransitiveBlack` (`NoArc.lean`).

It packages them as `halfTransitiveBlack_nge5`, the rank-`k` generalization of
`Heisenberg.Q.halfTransitiveBlack_nge5` (`Heisenberg/Final.lean`), with `Q n`
replaced by `X k n`.

  RANK-K EXTRASPECIAL HALF-TRANSITIVITY for `X(n^(1+2k))`, `n ≥ 5`, `k ≥ 1`.
-/

namespace Extraspecial

/-- **Half-transitivity** (a.k.a. 1½-transitivity) of the rank-`k` black graph:
vertex- and edge-transitive but not arc-transitive. -/
def halfTransitiveBlack (k n : Nat) [NeZero k] [NeZero n] : Prop :=
  vertexTransitiveBlack k n ∧
  edgeTransitiveBlack k n ∧
  ¬ arcTransitiveBlack k n

/-- **Main theorem (`n ≥ 5`): the rank-`k` black Cayley graph of the finite
extraspecial quotient `X k n` is half-transitive** — vertex-transitive and
edge-transitive, but not arc-transitive.

Bundles `vertex_transitive_black`, `edge_transitive_black`, and
`not_arcTransitiveBlack`. -/
theorem halfTransitiveBlack_nge5
    (k n : Nat) [NeZero k] [NeZero n] (hn : 5 ≤ n) :
    halfTransitiveBlack k n :=
  ⟨vertex_transitive_black k n,
   edge_transitive_black k n,
   not_arcTransitiveBlack k n hn⟩

end Extraspecial
