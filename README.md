# Heisenberg graphs

We prove that a family of Cayley graphs with $n^{2k+1}$ vertices is half-transitive for every $k\ge 1$ when $n=3$ or $n\ge 5$.

For $k,n\ge 1$, take the $(2k+1)$-dimensional integer Heisenberg group $H^{2k+1}$ with standard generators $a_1,\ldots,a_k,c_1,\ldots,c_k$ and common central commutator $z=[a_i,c_i]$. The quotient $X_{k,n}$ is obtained by imposing $a_i^n=z$, $c_i^n=z^{-1}$, and $z^n=1$. The graph has $n^{2k+1}$ vertices, with edges given by the images of the standard generators and their inverses.

In dimension three, the remaining cases $n=1,2,4$ are arc-transitive. The case $k=1,\ n=3$ is the 27-vertex Holt graph.

In dimension three we also classify the finite quotients whose defining lattices are invariant under swapping the two standard generators. They are central quotients of the rhombic $X$ and rectangular $B$ families, which include the Holt graph and its 2-fold cover, the 54-vertex Bouwer graph. When the image of $z$ has order $3$ or at least $5$, the lattice twist determines whether the Cayley graph is arc-transitive or half-transitive.

## Main theorems

Every `k ≥ 1`, in namespace `Extraspecial`:

- `halfTransitiveBlack_nge5`: half-transitive for `n ≥ 5`.
- `halfTransitiveBlack_n3`: half-transitive for `n = 3`.
- `enumeration_complete`: `X k n` has exactly `n^(2k+1)` elements.

The case `k = 1`, where the group is called `Q n`, in namespace `Heisenberg.Q`:

- `halfTransitiveBlack_iff`: half-transitive ↔ `n = 3 ∨ 5 ≤ n`.
- `arcTransitiveBlack_iff`: arc-transitive ↔ `n = 1 ∨ n = 2 ∨ n = 4`.

## Trust base

No `sorry` and no declared axioms. `halfTransitiveBlack_n3` uses only `propext`, `Classical.choice` and
`Quot.sound`. `Extraspecial.halfTransitiveBlack_nge5` also uses 16 `native_decide` certificates. The two
`k = 1` classifications use 15 others.

## Build

Lean 4.29.1, core only (no Mathlib):

    lake build Extraspecial               # every k; takes hours
    lake build Heisenberg.Classification   # k = 1; also builds Extraspecial

## Acknowledgments

This work was supported by grants from Anthropic and OpenAI.

## References

- Brian Alspach, Dragan Marušič and Lewis Nowitz.
  [*Constructing graphs which are ½-transitive*](https://doi.org/10.1017/S1446788700035564).
  *Journal of the Australian Mathematical Society, Series A* **56** (1994), 391–402. DOI [10.1017/S1446788700035564](https://doi.org/10.1017/S1446788700035564).

- I. Z. Bouwer.
  [*Vertex and edge transitive, but not 1-transitive, graphs*](https://doi.org/10.4153/CMB-1970-047-8).
  *Canadian Mathematical Bulletin* **13** (1970), 231–237. DOI [10.4153/CMB-1970-047-8](https://doi.org/10.4153/CMB-1970-047-8).

- Peter Doyle.
  [*A 27-vertex graph that is vertex-transitive and edge-transitive but not 1-transitive*](https://arxiv.org/abs/math/0703861).
  Version dated 1985; [arXiv:math/0703861](https://arxiv.org/abs/math/0703861), 2007.

- Chris Godsil and Gordon Royle.
  [*Algebraic Graph Theory*](https://doi.org/10.1007/978-1-4613-0163-9).
  Graduate Texts in Mathematics **207**, Springer, 2001. DOI [10.1007/978-1-4613-0163-9](https://doi.org/10.1007/978-1-4613-0163-9).

- D. F. Holt.
  [*A graph which is edge transitive but not arc transitive*](https://doi.org/10.1002/jgt.3190050210).
  *Journal of Graph Theory* **5** (1981), 201–204. DOI [10.1002/jgt.3190050210](https://doi.org/10.1002/jgt.3190050210).

- W. T. Tutte.
  [*Connectivity in Graphs*](https://doi.org/10.3138/9781487584863).
  University of Toronto Press, 1966. DOI [10.3138/9781487584863](https://doi.org/10.3138/9781487584863).

- Ming-Yao Xu.
  [*Half-transitive graphs of prime-cube order*](https://doi.org/10.1023/A:1022440002282).
  *Journal of Algebraic Combinatorics* **1** (1992), 275–282. DOI [10.1023/A:1022440002282](https://doi.org/10.1023/A:1022440002282).

- Leonardo de Moura and Sebastian Ullrich.
  [*The Lean 4 theorem prover and programming language*](https://doi.org/10.1007/978-3-030-79876-5_37).
  Automated Deduction – CADE 28, Springer, 2021, 625–635. DOI [10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).
