/-
# Extraspecial.N3Final — half-transitivity of the rank-`k` black graph at `n = 3` (packet N3-6e)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

The **n = 3 headline bundling packet** for the rank-`k` extraspecial
half-transitivity programme.  Mirror of `Extraspecial.Final.halfTransitiveBlack_nge5`,
specialized to `n = 3` and with the `5 ≤ n` hypothesis dropped: the red gate
runs through the cert-free `red3` route, so no `native_decide` certificate is
needed.  It assembles the three pillars already proved:

  * **vertex-transitivity** — `vertex_transitive_black` (`HalfTransitive.lean`, n-general);
  * **edge-transitivity**   — `edge_transitive_black`   (`EdgeTransitive.lean`, n-general);
  * **failure of arc-transitivity** — `not_arcTransitiveBlack_n3` (`N3NoArc.lean`).

It packages them as `halfTransitiveBlack_n3`, the `n = 3` counterpart of
`halfTransitiveBlack_nge5` (`Extraspecial/Final.lean`).

  RANK-K EXTRASPECIAL HALF-TRANSITIVITY for `X(3^(1+2k))`, `k ≥ 1`, cert-free.
-/
import Extraspecial.N3NoArc
import Extraspecial.Final

namespace Extraspecial

/-- **Main theorem (n = 3): the rank-k black Cayley graph of the finite extraspecial
quotient X k 3 is half-transitive** — vertex-transitive and edge-transitive but not
arc-transitive. Cert-free (no native_decide; the red gate runs through red3), uniform
in rank k >= 1. -/
theorem halfTransitiveBlack_n3 (k : Nat) [NeZero k] :
    halfTransitiveBlack k 3 :=
  ⟨vertex_transitive_black k 3,
   edge_transitive_black k 3,
   not_arcTransitiveBlack_n3 k⟩

end Extraspecial
