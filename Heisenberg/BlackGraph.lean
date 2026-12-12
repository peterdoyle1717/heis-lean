/-
# Heisenberg.BlackGraph — undirected black (Cayley) adjacency on `H`

Black adjacency uses the four right steps by `{A, A⁻¹, C, C⁻¹}`.

This file proves:
- symmetry of `blackAdj`;
- left-multiplication invariance;
- projection cases for the four step types;
- uniqueness:  among the four black neighbours of `x`, each projected
  displacement is realised by a unique vertex.

No `Mathlib`, no incomplete proofs.
-/

import Heisenberg.Heisenberg

namespace Heisenberg

namespace H

/-! ### Right-multiplication helpers -/

private theorem mul_A_A_inv (x : H) : x * A * A⁻¹ = x := by
  rw [mul_assoc', mul_inv_self', mul_one']

private theorem mul_A_inv_A (x : H) : x * A⁻¹ * A = x := by
  rw [mul_assoc', inv_mul_self', mul_one']

private theorem mul_C_C_inv (x : H) : x * C * C⁻¹ = x := by
  rw [mul_assoc', mul_inv_self', mul_one']

private theorem mul_C_inv_C (x : H) : x * C⁻¹ * C = x := by
  rw [mul_assoc', inv_mul_self', mul_one']

private theorem mul_left_cancel' (g a b : H) (h : g * a = g * b) : a = b := by
  have h2 : g⁻¹ * (g * a) = g⁻¹ * (g * b) := by rw [h]
  rw [← mul_assoc' g⁻¹ g a, ← mul_assoc' g⁻¹ g b,
      inv_mul_self', one_mul', one_mul'] at h2
  exact h2

/-! ### Black adjacency -/

/-- Undirected Cayley adjacency with generators `{A, A⁻¹, C, C⁻¹}`. -/
def blackAdj (x y : H) : Prop :=
  y = x * A ∨ y = x * A⁻¹ ∨ y = x * C ∨ y = x * C⁻¹

theorem blackAdj_symm {x y : H} : blackAdj x y → blackAdj y x := by
  rintro (rfl | rfl | rfl | rfl)
  · right; left
    exact (mul_A_A_inv x).symm
  · left
    exact (mul_A_inv_A x).symm
  · right; right; right
    exact (mul_C_C_inv x).symm
  · right; right; left
    exact (mul_C_inv_C x).symm

theorem blackAdj_left_mul (g x y : H) :
    blackAdj x y ↔ blackAdj (g * x) (g * y) := by
  unfold blackAdj
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · left;                  rw [mul_assoc']
    · right; left;           rw [mul_assoc']
    · right; right; left;    rw [mul_assoc']
    · right; right; right;   rw [mul_assoc']
  · rintro (h | h | h | h)
    · left
      rw [mul_assoc'] at h
      exact mul_left_cancel' g y (x * A) h
    · right; left
      rw [mul_assoc'] at h
      exact mul_left_cancel' g y (x * A⁻¹) h
    · right; right; left
      rw [mul_assoc'] at h
      exact mul_left_cancel' g y (x * C) h
    · right; right; right
      rw [mul_assoc'] at h
      exact mul_left_cancel' g y (x * C⁻¹) h

/-! ### Projection cases -/

theorem blackAdj_proj_cases {x y : H} (h : blackAdj x y) :
    proj y = (x.i + 1, x.j) ∨
    proj y = (x.i - 1, x.j) ∨
    proj y = (x.i, x.j + 1) ∨
    proj y = (x.i, x.j - 1) := by
  rcases h with rfl | rfl | rfl | rfl
  · left;             exact proj_mul_A x
  · right; left;      exact proj_mul_A_inv x
  · right; right; left; exact proj_mul_C x
  · right; right; right; exact proj_mul_C_inv x

/-! ### Uniqueness of black neighbour by projected displacement

Among the four black neighbours of `x`, the projected displacements
`(+1, 0), (-1, 0), (0, +1), (0, -1)` are achieved by exactly
`A, A⁻¹, C, C⁻¹` respectively.  The other three step types are eliminated
by the integer contradictions `x.i + 1 = x.i - 1`, `x.j + 1 = x.j`, etc. -/

/-- Helper: derive Int contradiction from disagreeing projections. -/
private theorem proj_contradiction
    (p1 p2 : Int × Int) (heq : p1 = p2)
    (hint : p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2) : False := by
  rcases hint with h1 | h2
  · exact h1 (congrArg Prod.fst heq)
  · exact h2 (congrArg Prod.snd heq)

theorem black_neighbor_proj_A_unique
    {x y : H} (h : blackAdj x y) (hp : proj y = (x.i + 1, x.j)) :
    y = x * A := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exfalso
    have hp' : proj (x * A⁻¹) = (x.i - 1, x.j) := proj_mul_A_inv x
    have : (x.i - 1, x.j) = ((x.i + 1 : Int), x.j) := hp'.symm.trans hp
    have h1 : x.i - 1 = x.i + 1 := congrArg Prod.fst this
    omega
  · exfalso
    have hp' : proj (x * C) = (x.i, x.j + 1) := proj_mul_C x
    have : (x.i, x.j + 1) = (x.i + 1, x.j) := hp'.symm.trans hp
    have h1 : x.i = x.i + 1 := congrArg Prod.fst this
    omega
  · exfalso
    have hp' : proj (x * C⁻¹) = (x.i, x.j - 1) := proj_mul_C_inv x
    have : (x.i, x.j - 1) = ((x.i + 1 : Int), x.j) := hp'.symm.trans hp
    have h1 : x.i = x.i + 1 := congrArg Prod.fst this
    omega

theorem black_neighbor_proj_A_inv_unique
    {x y : H} (h : blackAdj x y) (hp : proj y = (x.i - 1, x.j)) :
    y = x * A⁻¹ := by
  rcases h with rfl | rfl | rfl | rfl
  · exfalso
    have hp' : proj (x * A) = (x.i + 1, x.j) := proj_mul_A x
    have : (x.i + 1, x.j) = ((x.i - 1 : Int), x.j) := hp'.symm.trans hp
    have h1 : x.i + 1 = x.i - 1 := congrArg Prod.fst this
    omega
  · rfl
  · exfalso
    have hp' : proj (x * C) = (x.i, x.j + 1) := proj_mul_C x
    have : (x.i, x.j + 1) = (x.i - 1, x.j) := hp'.symm.trans hp
    have h1 : x.i = x.i - 1 := congrArg Prod.fst this
    omega
  · exfalso
    have hp' : proj (x * C⁻¹) = (x.i, x.j - 1) := proj_mul_C_inv x
    have : (x.i, x.j - 1) = ((x.i - 1 : Int), x.j) := hp'.symm.trans hp
    have h1 : x.i = x.i - 1 := congrArg Prod.fst this
    omega

theorem black_neighbor_proj_C_unique
    {x y : H} (h : blackAdj x y) (hp : proj y = (x.i, x.j + 1)) :
    y = x * C := by
  rcases h with rfl | rfl | rfl | rfl
  · exfalso
    have hp' : proj (x * A) = (x.i + 1, x.j) := proj_mul_A x
    have : (x.i + 1, x.j) = (x.i, x.j + 1) := hp'.symm.trans hp
    have h1 : x.i + 1 = x.i := congrArg Prod.fst this
    omega
  · exfalso
    have hp' : proj (x * A⁻¹) = (x.i - 1, x.j) := proj_mul_A_inv x
    have : (x.i - 1, x.j) = (x.i, x.j + 1) := hp'.symm.trans hp
    have h1 : x.i - 1 = x.i := congrArg Prod.fst this
    omega
  · rfl
  · exfalso
    have hp' : proj (x * C⁻¹) = (x.i, x.j - 1) := proj_mul_C_inv x
    have : (x.i, x.j - 1) = ((x.i : Int), x.j + 1) := hp'.symm.trans hp
    have h1 : x.j - 1 = x.j + 1 := congrArg Prod.snd this
    omega

theorem black_neighbor_proj_C_inv_unique
    {x y : H} (h : blackAdj x y) (hp : proj y = (x.i, x.j - 1)) :
    y = x * C⁻¹ := by
  rcases h with rfl | rfl | rfl | rfl
  · exfalso
    have hp' : proj (x * A) = (x.i + 1, x.j) := proj_mul_A x
    have : (x.i + 1, x.j) = (x.i, x.j - 1) := hp'.symm.trans hp
    have h1 : x.i + 1 = x.i := congrArg Prod.fst this
    omega
  · exfalso
    have hp' : proj (x * A⁻¹) = (x.i - 1, x.j) := proj_mul_A_inv x
    have : (x.i - 1, x.j) = (x.i, x.j - 1) := hp'.symm.trans hp
    have h1 : x.i - 1 = x.i := congrArg Prod.fst this
    omega
  · exfalso
    have hp' : proj (x * C) = (x.i, x.j + 1) := proj_mul_C x
    have : (x.i, x.j + 1) = ((x.i : Int), x.j - 1) := hp'.symm.trans hp
    have h1 : x.j + 1 = x.j - 1 := congrArg Prod.snd this
    omega
  · rfl

end H

end Heisenberg
