import Census.AutCount
import Census.XBFamilies

/-!
# Census.NotSubholoM2 — subholomorphy fails at m = 2 (the negative direction)

The positive direction is proved (`subholo_m3`, `subholo_m_ge5`): every census shape
with `m = 3` or `m ≥ 5` is subholomorphic. This file establishes the **sharpness** of
that range from below: an explicit a-c-symmetric quotient at `m = 2` whose black graph
is **not** subholomorphic.

The witness is `P8 = (e₁₁,e₁₂,e₂₂,m,t₁,t₂) = (2,0,2;2;1,1)`, `|QC P8| = 2·2·2 = 8`
(the smallest non-degenerate a-c-symmetric `m = 2` quotient). Its black graph is the
complete bipartite graph `K₄,₄` with parts `A = {1, z, (1,1,0), (1,1,1)}` (the root coset)
and `B = {a, a⁻¹, c, c⁻¹}` — every `A`-vertex is joined to all of `B`. (Verified by `decide`
on the 8 vertices.)

Because `K₄,₄` is so symmetric, the **transposition** `ρ` that swaps the central element
`z = (0,0,1)` with the vertex `(1,1,0)` (both in part `A`) and fixes the other six vertices
is a root-fixing black automorphism that moves `z`. But every `AutGS` (group automorphism
preserving `S`) *fixes* `z`: `z` is central, group automorphisms preserve the centre
`{1, z}`, and `ψ z ≠ 1`, so `ψ z = z`. Hence `ρ` is induced by no group automorphism and
`subholoBlack P8` fails.

This is kept as a standalone counterexample, **not** as a sharp iff: the failure at
`m ∈ {2,4}` is twist-dependent (e.g. `(4,0,4;4;2,2)` is subholomorphic), so the honest
headline remains "subholomorphic for all `m = 3` and `m ≥ 5`, with explicit
non-subholomorphic counterexamples at `m = 2` and `m = 4`".

G1 design audit: `notes/codex-consults/2026-06-18-g1-negative-direction-m2-ghost.md`
(Codex session 019eeb4a).
-/

namespace Census

namespace QC

/-- The negative-direction witness: the a-c-symmetric `m = 2` quotient
`(2,0,2;2;1,1)`, of order `8`. -/
def P8 : Shape where
  e11 := 2
  e12 := 0
  e22 := 2
  m := 2
  t1 := 1
  t2 := 1
  pos11 := by decide
  pos22 := by decide
  posm := by decide
  e12_lt := by decide
  t1_lt := by decide
  t2_lt := by decide
  dvd11 := by decide
  dvd12 := by decide
  dvd22 := by decide

/-- Sanity: the carrier has the expected eight elements. -/
example : P8.e11 * P8.e22 * P8.m = 8 := by decide

/-- `P8` is the X-shape `XShape 2 1`, hence **a-c-symmetric** (σ-stable): the counterexample
lives in the same class the positive theorem classifies. -/
theorem isXB_P8 : IsXB P8 := isXB_XShape 2 1 (by decide)

/-! ### Decidability of black adjacency on a finite shape

`Step` has `DecidableEq` but no `Fintype` (this dev has no Mathlib), so we supply the
existential decidability by hand; then `blackAdjC` is decidable and `decide` can check
graph statements on the eight vertices. -/

local instance decExistsStep (p : Step → Prop) [DecidablePred p] : Decidable (∃ s, p s) :=
  decidable_of_iff (p .Ap ∨ p .Am ∨ p .Cp ∨ p .Cm) <| by
    constructor
    · rintro (h | h | h | h) <;> exact ⟨_, h⟩
    · rintro ⟨s, h⟩; cases s
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

local instance decBlackAdjC (P : Shape) (p q : QC P) : Decidable (blackAdjC P p q) := by
  unfold blackAdjC; infer_instance

/-! ### The ghost ρ : a root-fixing black automorphism moving z -/

/-- The underlying map: swap `z = (0,0,1)` and `(1,1,0)`, fix the other six vertices.
Both lie in the root coset `A`, so this is a `K₄,₄` automorphism. -/
def rhoFun (v : QC P8) : QC P8 :=
  if v = (⟨0, 0, 1⟩ : QC P8) then (⟨1, 1, 0⟩ : QC P8)
  else if v = (⟨1, 1, 0⟩ : QC P8) then (⟨0, 0, 1⟩ : QC P8)
  else v

/-- The ghost automorphism (an involution; `map_black` checked by `decide`). -/
def rho : BlackAutC P8 where
  toFun := rhoFun
  invFun := rhoFun
  left_inv := by intro q; obtain ⟨x, y, t⟩ := q; revert x y t; decide
  right_inv := by intro q; obtain ⟨x, y, t⟩ := q; revert x y t; decide
  map_black := by
    intro p q
    obtain ⟨px, py, pt⟩ := p; obtain ⟨qx, qy, qt⟩ := q
    revert px py pt qx qy qt; decide

/-- `ρ` fixes the root. -/
theorem rho_rooted : rho.IsRooted := by
  show rhoFun (1 : QC P8) = 1; decide

/-- `ρ` moves the central element off the centre. -/
theorem rho_moves_z : rho.toFun (zC P8) = (⟨1, 1, 0⟩ : QC P8) := by decide

/-! ### Obstruction: every `AutGS` fixes z

`z = (0,0,1)` is central, with centre exactly `{1, z}` (both `decide`d). A group
automorphism carries the centre to itself, so it fixes `z` (it cannot send `z` to `1`). -/

/-- `z` commutes with everything. -/
theorem zC_central (g : QC P8) : zC P8 * g = g * zC P8 := by
  obtain ⟨x, y, t⟩ := g; revert x y t; decide

/-- An element commuting with both generators `a` and `c` lies in the centre `{1, z}`. -/
theorem commGens_mem_center : ∀ (w : QC P8),
    w * aC P8 = aC P8 * w → w * cC P8 = cC P8 * w → w = 1 ∨ w = zC P8 := by
  intro w; obtain ⟨x, y, t⟩ := w; revert x y t; decide

/-- `z ≠ 1`. -/
theorem zC_ne_one : zC P8 ≠ (1 : QC P8) := by decide

/-- **Every `S`-preserving group automorphism fixes `z`.** -/
theorem autGS_fixes_z (ψ : AutGS P8) : ψ.toFun (zC P8) = zC P8 := by
  -- ψ(z) is central: conjugate the centrality of z through the automorphism.
  have hcentral : ∀ g, ψ.toFun (zC P8) * g = g * ψ.toFun (zC P8) := by
    intro g
    calc ψ.toFun (zC P8) * g
        = ψ.toFun (zC P8) * ψ.toFun (ψ.invFun g) := by rw [ψ.right_inv]
      _ = ψ.toFun (zC P8 * ψ.invFun g) := (ψ.map_mul _ _).symm
      _ = ψ.toFun (ψ.invFun g * zC P8) := by rw [zC_central]
      _ = ψ.toFun (ψ.invFun g) * ψ.toFun (zC P8) := ψ.map_mul _ _
      _ = g * ψ.toFun (zC P8) := by rw [ψ.right_inv]
  -- hence ψ(z) ∈ {1, z}; and ψ(z) ≠ 1, so ψ(z) = z.
  have hmem := commGens_mem_center (ψ.toFun (zC P8)) (hcentral (aC P8)) (hcentral (cC P8))
  have hne1 : ψ.toFun (zC P8) ≠ 1 := by
    intro h
    have h1 : ψ.toFun (zC P8) = ψ.toFun 1 := by rw [h, ψ.root]
    exact zC_ne_one (ψ.injective h1)
  rcases hmem with h | h
  · exact absurd h hne1
  · exact h

/-! ### The counterexample -/

/-- **Sharpness from below.** The order-8 a-c-symmetric `m = 2` quotient `P8` is not
subholomorphic: its black graph `K₄,₄` has a root-fixing automorphism `ρ` (the
transposition `z ↔ (1,1,0)`) induced by no group automorphism, since `ρ` moves the
central element `z` while every `AutGS` fixes it. -/
theorem not_subholo_m2_example : ¬ subholoBlack P8 := by
  intro h
  obtain ⟨ψ, hψ⟩ := h rho rho_rooted
  have key : rho.toFun (zC P8) = zC P8 := by
    rw [hψ (zC P8)]; exact autGS_fixes_z ψ
  rw [rho_moves_z] at key
  exact absurd key (by decide)

end QC

end Census
