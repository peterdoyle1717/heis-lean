# Heisenberg graphs in Lean

We prove in Lean 4 that a family of Cayley graphs with $n^{2k+1}$ vertices is half-transitive for every $k\ge 1$ when $n=3$ or $n\ge 5$.

For $k,n\ge 1$, take the $(2k+1)$-dimensional integer Heisenberg group $H^{2k+1}$ with standard generators $a_1,\ldots,a_k,c_1,\ldots,c_k$ and common central commutator $z=[a_i,c_i]$. The quotient $X_{k,n}$ is obtained by imposing $a_i^n=z$, $c_i^n=z^{-1}$, and $z^n=1$. The graph has $n^{2k+1}$ vertices, with edges given by the images of the standard generators and their inverses.

In dimension three, the remaining cases $n=1,2,4$ are arc-transitive. The case $k=1,\ n=3$ is the 27-vertex Holt graph.

In dimension three we also classify the finite quotients whose defining lattices are invariant under swapping the two standard generators. They are central quotients of the rhombic $X$ and rectangular $B$ families, which include the Holt and Bouwer graphs. When the image of $z$ has order $3$ or at least $5$, the lattice twist determines whether the Cayley graph is arc-transitive or half-transitive.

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

References are in [REFERENCES.md](REFERENCES.md).
