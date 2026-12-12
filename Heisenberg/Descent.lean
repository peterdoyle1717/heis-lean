/-
# Heisenberg.Descent — descent of a black-graph automorphism to the torus

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` (no
kernel-evaluation tactic).

A black-graph automorphism `φ : BlackAut n` respects the `(i, j)`-projection
fibre (`BlackAut.proj_fibre`, `n ≥ 5`): red-reachable points have equal
projection, and `φ` carries one fibre into a single fibre.  Consequently `φ`
*descends* to a self-map of the discrete torus `Torus n = Fin n × Fin n`.

We define the descent `torusMap` via the canonical section `torusSection`
(central coordinate `0`) of the projection `proj`, and prove the descent square
commutes: `torusMap n φ (proj p) = proj (φ.toFun p)` for `n ≥ 5`.  The section
identity `proj (torusSection n v) = v` is what makes the square independent of
the chosen lift.

This is the structural layer only.  Torus-adjacency preservation, bijectivity,
rootedness, and the signed-permutation packaging are handled in later files.
-/

import Heisenberg.Aut

namespace Heisenberg

namespace Q

variable {n : Nat}

/-- The canonical **section** of the `(i, j)`-projection: lift a torus point
`v = (v.1, v.2)` to the point of `Q n` with central coordinate `0`. -/
def torusSection (n : Nat) [NeZero n] (v : Torus n) : Q n := ⟨v.1, v.2, 0⟩

/-- **The section is a section of `proj`.**  `proj (torusSection n v) =
(v.1, v.2)`, which is `v` by `Prod` eta. -/
theorem proj_torusSection (n : Nat) [NeZero n] (v : Torus n) :
    proj (torusSection n v) = v := rfl

/-- **Descent of a black-graph automorphism to the torus.**  Lift a torus point
through `torusSection`, apply `φ`, then project back. -/
def torusMap (n : Nat) [NeZero n] (φ : BlackAut n) : Torus n → Torus n :=
  fun v => proj (φ.toFun (torusSection n v))

/-- **The descent square commutes (`n ≥ 5`).**  Applying the torus descent to
`proj p` equals projecting `φ p`: the value is independent of the chosen lift.
The chosen lift `torusSection n (proj p)` has the same projection as `p`
(`proj_torusSection`), so `φ.proj_fibre` makes their `φ`-images share a
projection. -/
theorem torusMap_proj (n : Nat) [NeZero n] (hn : 5 ≤ n) (φ : BlackAut n) (p : Q n) :
    torusMap n φ (proj p) = proj (φ.toFun p) := by
  unfold torusMap
  exact φ.proj_fibre hn (proj_torusSection n (proj p))

/-- **The descent preserves torus adjacency (`n ≥ 5`).**  If `u` and `v` are
torus-adjacent, so are their images under `torusMap n φ`.  The proof lifts the
torus edge `u → v` (out of the canonical section of `u`) to a black edge of
`Q n` (`torusAdj_lift_blackAdjP`), pushes it through `φ` (`φ.map_black`), and
projects the resulting black edge back to a torus edge
(`blackAdjP_proj_torusAdj`).  The descent square (`torusMap_proj`) rewrites the
projected `φ`-images into `torusMap n φ` applied to the projections, and the
section identity (`proj_torusSection`) closes the gap. -/
theorem torusMap_torusAdj (n : Nat) [NeZero n] (hn : 5 ≤ n) (φ : BlackAut n)
    {u v : Torus n} (h : torusAdj n u v) :
    torusAdj n (torusMap n φ u) (torusMap n φ v) := by
  have hpu : proj (torusSection n u) = u := proj_torusSection n u
  -- recast h as an edge out of `proj (torusSection n u)`
  have h' : torusAdj n (proj (torusSection n u)) v := by rw [hpu]; exact h
  obtain ⟨q, hblack, hprojq⟩ := torusAdj_lift_blackAdjP n h'
  -- push the black edge through φ
  have hblack' : blackAdjP n (φ.toFun (torusSection n u)) (φ.toFun q) := φ.map_black.mp hblack
  -- collapse to a torus edge between the projected images
  have htadj := blackAdjP_proj_torusAdj n hblack'
  -- htadj : torusAdj n (proj (φ.toFun (torusSection n u))) (proj (φ.toFun q))
  -- turn each `proj (φ.toFun ·)` into `torusMap n φ (proj ·)`, then rewrite the projections
  rw [← torusMap_proj n hn φ (torusSection n u), ← torusMap_proj n hn φ q, hpu, hprojq] at htadj
  exact htadj

/-! ### Inverse and rootedness of the torus descent -/

/-- **The descent of `BlackAut.inv φ` is a left inverse of the descent of `φ`
(`n ≥ 5`).**  `torusMap n φ v` is defeq `proj (φ.toFun (torusSection n v))`;
the descent square (`torusMap_proj`) pushes the outer `torusMap n (BlackAut.inv φ)`
through the projection, `(BlackAut.inv φ).toFun ≡ φ.invFun` exposes the inverse,
`φ.left_inv` cancels `φ.invFun ∘ φ.toFun`, and `proj_torusSection` closes. -/
theorem torusMap_inv_left (n : Nat) [NeZero n] (hn : 5 ≤ n) (φ : BlackAut n) (v : Torus n) :
    torusMap n (BlackAut.inv φ) (torusMap n φ v) = v := by
  show torusMap n (BlackAut.inv φ) (proj (φ.toFun (torusSection n v))) = v
  rw [torusMap_proj n hn (BlackAut.inv φ) (φ.toFun (torusSection n v))]
  show proj (φ.invFun (φ.toFun (torusSection n v))) = v
  rw [φ.left_inv (torusSection n v)]
  exact proj_torusSection n v

/-- **The descent of `BlackAut.inv φ` is a right inverse of the descent of `φ`
(`n ≥ 5`).**  Mirror of `torusMap_inv_left`, using `φ.right_inv` to cancel
`φ.toFun ∘ φ.invFun`. -/
theorem torusMap_inv_right (n : Nat) [NeZero n] (hn : 5 ≤ n) (φ : BlackAut n) (v : Torus n) :
    torusMap n φ (torusMap n (BlackAut.inv φ) v) = v := by
  show torusMap n φ (proj (φ.invFun (torusSection n v))) = v
  rw [torusMap_proj n hn φ (φ.invFun (torusSection n v))]
  rw [φ.right_inv (torusSection n v)]
  exact proj_torusSection n v

/-- The **origin** of the torus: the projection of the group identity `Q.one n`. -/
def torusOrigin (n : Nat) [NeZero n] : Torus n := proj (Q.one n)

/-- **A rooted automorphism descends to a map fixing the torus origin (`n ≥ 5`).**
`IsRooted φ` says `φ.toFun (Q.one n) = Q.one n`; the descent square turns
`torusMap n φ (proj (Q.one n))` into `proj (φ.toFun (Q.one n))`, which `hroot`
rewrites to `proj (Q.one n) = torusOrigin n`. -/
theorem torusMap_rooted (n : Nat) [NeZero n] (hn : 5 ≤ n) (φ : BlackAut n)
    (hroot : IsRooted φ) : torusMap n φ (torusOrigin n) = torusOrigin n := by
  unfold torusOrigin
  rw [torusMap_proj n hn φ (Q.one n)]
  rw [hroot]

end Q

end Heisenberg
