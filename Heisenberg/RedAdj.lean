/-
# Heisenberg.RedAdj — algebraic red adjacency and projection fibers

Red adjacency is, *algebraically*, right-multiplication by `Z` or `Z⁻¹`.
We do **not** define the graph-theoretic shortest-black-8-cycle red
adjacency yet — that comes later.  Here we record the algebraic version
and its core facts: symmetry, fiber preservation, and the explicit
fiber-characterisation via vertical shift.
-/

import Heisenberg.Words

namespace Heisenberg

namespace H

/-! ### Algebraic red adjacency -/

def redAdjAlg (x y : H) : Prop := y = x * Z ∨ y = x * Z⁻¹

/-- Two elements lie in the same `proj` fibre iff their `(i, j)`
projections agree. -/
def sameFiber (x y : H) : Prop := proj x = proj y

/-- Vertical shift by an Int in the centre. -/
def verticalShift (x : H) (t : Int) : H := ⟨x.i, x.j, x.k + t⟩

@[simp] theorem verticalShift_i (x : H) (t : Int) :
    (verticalShift x t).i = x.i := rfl

@[simp] theorem verticalShift_j (x : H) (t : Int) :
    (verticalShift x t).j = x.j := rfl

@[simp] theorem verticalShift_k (x : H) (t : Int) :
    (verticalShift x t).k = x.k + t := rfl

/-! ### `x * Z` / `x * Z⁻¹` are vertical shifts -/

theorem mul_Z_eq_verticalShift (x : H) : x * Z = verticalShift x 1 := by
  ext
  · simp [Z, verticalShift]
  · simp [Z, verticalShift]
  · simp [Z, verticalShift]

theorem mul_Z_inv_eq_verticalShift (x : H) : x * Z⁻¹ = verticalShift x (-1) := by
  ext
  · simp [Z, verticalShift]
  · simp [Z, verticalShift]
  · simp [Z, verticalShift]

/-! ### Symmetry and fibre preservation -/

theorem redAdjAlg_symm {x y : H} : redAdjAlg x y → redAdjAlg y x := by
  rintro (rfl | rfl)
  · right
    show x = x * Z * Z⁻¹
    rw [mul_assoc', mul_inv_self', mul_one']
  · left
    show x = x * Z⁻¹ * Z
    rw [mul_assoc', inv_mul_self', mul_one']

theorem redAdjAlg_sameFiber {x y : H} : redAdjAlg x y → sameFiber x y := by
  rintro (rfl | rfl)
  · unfold sameFiber
    exact (proj_mul_Z x).symm
  · unfold sameFiber
    exact (proj_mul_Z_inv x).symm

/-! ### Fibre characterisation -/

theorem sameFiber_iff_exists_verticalShift {x y : H} :
    sameFiber x y ↔ ∃ t : Int, y = verticalShift x t := by
  constructor
  · intro h
    refine ⟨y.k - x.k, ?_⟩
    -- h : proj x = proj y  ⇒  x.i = y.i  and  x.j = y.j
    have hi : x.i = y.i := congrArg Prod.fst h
    have hj : x.j = y.j := congrArg Prod.snd h
    ext
    · show y.i = x.i; exact hi.symm
    · show y.j = x.j; exact hj.symm
    · show y.k = x.k + (y.k - x.k)
      omega
  · rintro ⟨t, rfl⟩
    unfold sameFiber proj verticalShift
    rfl

end H

end Heisenberg
