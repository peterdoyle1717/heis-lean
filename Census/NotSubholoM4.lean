import Census.AutCount
import Census.XBFamilies

/-!
# Census.NotSubholoM4 — subholomorphy fails at m = 4 (the negative direction)

Companion to `Census.NotSubholoM2`. The positive theorem (`subholo_m3`, `subholo_m_ge5`)
gives subholomorphy for `m = 3` and `m ≥ 5`; the excluded genuine moduli are `m = 2` and
`m = 4` (`m = 1` is degenerate). `NotSubholoM2` handles `m = 2`; this file handles `m = 4`
with an explicit a-c-symmetric counterexample.

The witness is `M40 = (e₁₁,e₁₂,e₂₂,m,t₁,t₂) = (4,0,4;4;0,0)`, `|QC M40| = 4·4·4 = 64` — the
**untwisted** m=4 X-lattice (manifestly a-c-symmetric, `t₁ = t₂ = 0`). Although untwisted
(hence arc-transitive), it is **not** subholomorphic. (Contrast `m ≥ 5`: untwisted ⟹ arc
*and* subholomorphic. The phenomenon is genuinely twist-dependent at `m = 4`: a sweep finds
`(4,0,4;4;2,2)` *is* subholomorphic.)

The ghost `ρ` is an explicit 12-transposition involution found by a rooted-automorphism
search and given here in closed form: for odd `t`, send `x ↦ x+2` if `x` even, `y ↦ y+2`
if `y` even, `t ↦ t+2` if `y` even; fix everything with even `t`. It is a graph
automorphism (checked by kernel `decide` over the 64²=4096 vertex pairs), fixes the root,
and sends the central `z = (0,0,1)` to the **non-central** `(2,2,3)`.

The obstruction is the same as at `m = 2`: `z` is central, so any group automorphism `ψ`
sends `z` to a central element (`ψ z` commutes with everything, by transport through `ψ`);
in particular `ψ z` commutes with `a`. But `ρ z = (2,2,3)` does **not** commute with `a`,
so `ρ` is induced by no group automorphism, and `subholoBlack M40` fails. (At `m = 4` the
centre is `⟨z⟩` of order 4, so we use the cleaner "commutes with `a`" form rather than a
full centre characterization.)

Kept as a standalone counterexample, **not** a sharp iff. Honest headline: subholomorphic
for all `m = 3` and `m ≥ 5`, with explicit a-c-symmetric counterexamples at `m = 2`
(`NotSubholoM2`) and `m = 4` (this file).

G1 design audit: `notes/codex-consults/2026-06-18-g1-negative-direction-m2-ghost.md`
(Codex session 019eeb4a; covers both m=2 and m=4).
-/

namespace Census

namespace QC

/-- Decidability of `∃ s : Step, p s` by hand (no `Fintype Step`, no Mathlib).
File-private to avoid clashing with the identical instance in `NotSubholoM2`. -/
private local instance decExistsStepM4 (p : Step → Prop) [DecidablePred p] :
    Decidable (∃ s, p s) :=
  decidable_of_iff (p .Ap ∨ p .Am ∨ p .Cp ∨ p .Cm) <| by
    constructor
    · rintro (h | h | h | h) <;> exact ⟨_, h⟩
    · rintro ⟨s, h⟩; cases s
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

private local instance decBlackAdjCM4 (P : Shape) (p q : QC P) :
    Decidable (blackAdjC P p q) := by
  unfold blackAdjC; infer_instance

/-- The negative-direction witness at `m = 4`: the untwisted X-lattice
`(4,0,4;4;0,0)`, of order `64`. -/
def M40 : Shape where
  e11 := 4
  e12 := 0
  e22 := 4
  m := 4
  t1 := 0
  t2 := 0
  pos11 := by decide
  pos22 := by decide
  posm := by decide
  e12_lt := by decide
  t1_lt := by decide
  t2_lt := by decide
  dvd11 := by decide
  dvd12 := by decide
  dvd22 := by decide

/-- Sanity: the carrier has the expected 64 elements. -/
example : M40.e11 * M40.e22 * M40.m = 64 := by decide

/-- `M40` is the X-shape `XShape 4 0`, hence **a-c-symmetric** (σ-stable): the counterexample
lives in the same class the positive theorem classifies. -/
theorem isXB_M40 : IsXB M40 := isXB_XShape 4 0 (by decide)

/-! ### The ghost ρ (a 12-transposition involution moving z off-centre) -/

/-- For odd `t`: `x ↦ x+2` if `x` even, `y ↦ y+2` if `y` even, `t ↦ t+2` if `y` even;
identity on even `t`. (Closed form of the minimal-support root-fixing automorphism that
moves `z` off-centre, found by a rooted-automorphism search.) -/
def rho4Fun (v : QC M40) : QC M40 :=
  if v.t.val % 2 = 1 then
    ⟨if v.x.val % 2 = 0 then v.x + 2 else v.x,
     if v.y.val % 2 = 0 then v.y + 2 else v.y,
     if v.y.val % 2 = 0 then v.t + 2 else v.t⟩
  else v

/-- The ghost automorphism (an involution; `map_black` checked by `decide`). -/
def rho4 : BlackAutC M40 where
  toFun := rho4Fun
  invFun := rho4Fun
  left_inv := by intro q; obtain ⟨x, y, t⟩ := q; revert x y t; decide
  right_inv := by intro q; obtain ⟨x, y, t⟩ := q; revert x y t; decide
  map_black := by
    intro p q
    obtain ⟨px, py, pt⟩ := p; obtain ⟨qx, qy, qt⟩ := q
    revert px py pt qx qy qt; decide

/-- `ρ` fixes the root. -/
theorem rho4_rooted : rho4.IsRooted := by
  show rho4Fun (1 : QC M40) = 1; decide

/-! ### Obstruction: every `AutGS` sends z to a central element -/

/-- `z` commutes with everything. -/
theorem zCentral_M40 (g : QC M40) : zC M40 * g = g * zC M40 := by
  obtain ⟨x, y, t⟩ := g; revert x y t; decide

/-- `ρ z = (2,2,3)` does not commute with the generator `a` (it is off-centre). -/
theorem rho4_z_noncomm :
    rho4.toFun (zC M40) * aC M40 ≠ aC M40 * rho4.toFun (zC M40) := by decide

/-! ### The counterexample -/

/-- **Sharpness at m = 4.** The order-64 untwisted a-c-symmetric m=4 quotient `M40` is not
subholomorphic: its black graph has a root-fixing automorphism `ρ` (an explicit
12-transposition involution) induced by no group automorphism, since `ρ` sends the central
`z` to a non-central element while every `AutGS` keeps `z` central. -/
theorem not_subholo_m4_example : ¬ subholoBlack M40 := by
  intro h
  obtain ⟨ψ, hψ⟩ := h rho4 rho4_rooted
  -- ψ z commutes with a (transport the centrality of z through ψ).
  have hcomm : ψ.toFun (zC M40) * aC M40 = aC M40 * ψ.toFun (zC M40) := by
    calc ψ.toFun (zC M40) * aC M40
        = ψ.toFun (zC M40) * ψ.toFun (ψ.invFun (aC M40)) := by rw [ψ.right_inv]
      _ = ψ.toFun (zC M40 * ψ.invFun (aC M40)) := (ψ.map_mul _ _).symm
      _ = ψ.toFun (ψ.invFun (aC M40) * zC M40) := by rw [zCentral_M40]
      _ = ψ.toFun (ψ.invFun (aC M40)) * ψ.toFun (zC M40) := ψ.map_mul _ _
      _ = aC M40 * ψ.toFun (zC M40) := by rw [ψ.right_inv]
  -- but ρ z = ψ z does not commute with a.
  rw [← hψ (zC M40)] at hcomm
  exact absurd hcomm rho4_z_noncomm

end QC

end Census
