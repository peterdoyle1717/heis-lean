/-
# Heisenberg.Heisenberg — integer Heisenberg group, new convention

Self-contained.  No Mathlib.

Convention (matches the user's reconstruction plan):

    (i, j, k) · (i', j', k') = (i + i', j + j', k + k' + i · j')

with `A = (1,0,0)`, `C = (0,1,0)`, `Z = (0,0,1)`.

`Group H` is **not** instantiated this pass because Lean 4 core's `Group`
class drags in `DivInvMonoid` + `Monoid` + `npow`/`zpow` and is more
boilerplate than this phase needs.  Explicit group-law lemmas are proved
instead.  Promoting to `Group H` is a clean follow-up if/when desired.
-/

namespace Heisenberg

@[ext]
structure H where
  i : Int
  j : Int
  k : Int
deriving DecidableEq, Repr, Inhabited

namespace H

instance : One H := ⟨⟨0, 0, 0⟩⟩

instance : Mul H where
  mul x y := ⟨x.i + y.i, x.j + y.j, x.k + y.k + x.i * y.j⟩

instance : Inv H where
  inv x := ⟨-x.i, -x.j, -x.k + x.i * x.j⟩

/-! ### Coordinate simp lemmas (all `rfl`) -/

@[simp] theorem one_i : (1 : H).i = 0 := rfl
@[simp] theorem one_j : (1 : H).j = 0 := rfl
@[simp] theorem one_k : (1 : H).k = 0 := rfl

@[simp] theorem mul_i (x y : H) : (x * y).i = x.i + y.i := rfl
@[simp] theorem mul_j (x y : H) : (x * y).j = x.j + y.j := rfl
@[simp] theorem mul_k (x y : H) : (x * y).k = x.k + y.k + x.i * y.j := rfl

@[simp] theorem inv_i (x : H) : x⁻¹.i = -x.i := rfl
@[simp] theorem inv_j (x : H) : x⁻¹.j = -x.j := rfl
@[simp] theorem inv_k (x : H) : x⁻¹.k = -x.k + x.i * x.j := rfl

/-! ### Distinguished elements -/

def A : H := ⟨1, 0, 0⟩
def C : H := ⟨0, 1, 0⟩
def Z : H := ⟨0, 0, 1⟩

@[simp] theorem A_i : A.i = 1 := rfl
@[simp] theorem A_j : A.j = 0 := rfl
@[simp] theorem A_k : A.k = 0 := rfl
@[simp] theorem C_i : C.i = 0 := rfl
@[simp] theorem C_j : C.j = 1 := rfl
@[simp] theorem C_k : C.k = 0 := rfl
@[simp] theorem Z_i : Z.i = 0 := rfl
@[simp] theorem Z_j : Z.j = 0 := rfl
@[simp] theorem Z_k : Z.k = 1 := rfl

/-! ### Group laws (proved structurally; no incomplete proofs) -/

theorem one_mul' (x : H) : 1 * x = x := by
  ext <;> simp

theorem mul_one' (x : H) : x * 1 = x := by
  ext <;> simp

theorem mul_assoc' (x y z : H) : (x * y) * z = x * (y * z) := by
  ext
  · simp; omega
  · simp; omega
  · -- k-coord uses three bilinear atoms; generalise then `omega`.
    simp
    rw [Int.add_mul, Int.mul_add]
    generalize x.i * y.j = p
    generalize x.i * z.j = q
    generalize y.i * z.j = r
    omega

theorem mul_inv_self' (x : H) : x * x⁻¹ = 1 := by
  ext
  · simp; omega
  · simp; omega
  · -- (x * x⁻¹).k = x.k + (-x.k + x.i * x.j) + x.i * (-x.j) = 0
    simp
    rw [Int.mul_neg]
    generalize x.i * x.j = p
    omega

theorem inv_mul_self' (x : H) : x⁻¹ * x = 1 := by
  ext
  · simp; omega
  · simp; omega
  · -- (x⁻¹ * x).k = (-x.k + x.i * x.j) + x.k + (-x.i) * x.j = 0
    simp
    rw [Int.neg_mul]
    generalize x.i * x.j = p
    omega

/-! ### Heisenberg relations -/

theorem A_mul_C : A * C = C * A * Z := by
  ext <;> simp [A, C, Z]

theorem comm_A_C : A * C * A⁻¹ * C⁻¹ = Z := by
  ext <;> simp [A, C, Z]

theorem Z_central (x : H) : Z * x = x * Z := by
  ext <;> (simp; try omega)

/-! ### The (i, j)-projection -/

def proj (x : H) : Int × Int := (x.i, x.j)

@[simp] theorem proj_def (x : H) : proj x = (x.i, x.j) := rfl

theorem proj_mul_A (x : H) : proj (x * A) = (x.i + 1, x.j) := by
  simp [proj, A]

theorem proj_mul_A_inv (x : H) : proj (x * A⁻¹) = (x.i - 1, x.j) := by
  simp [proj, A]
  omega

theorem proj_mul_C (x : H) : proj (x * C) = (x.i, x.j + 1) := by
  simp [proj, C]

theorem proj_mul_C_inv (x : H) : proj (x * C⁻¹) = (x.i, x.j - 1) := by
  simp [proj, C]
  omega

theorem proj_mul_Z (x : H) : proj (x * Z) = proj x := by
  simp [proj, Z]

theorem proj_mul_Z_inv (x : H) : proj (x * Z⁻¹) = proj x := by
  simp [proj, Z]

end H

end Heisenberg
