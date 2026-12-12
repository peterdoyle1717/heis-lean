/-
# Census.DescentGen — descent parameterized over fiber preservation (M3-5a)

Implements the G1-APPROVED refactor (consult `20260612-m3-glue-g1v2-*`):
the descent of a rooted black automorphism to the grid depends on `φ`
only through *fiber preservation* (`FiberPres`), not on `5 ≤ m`.  This
file abstracts `Census.Descent`'s `descend` over a `FiberPres`
hypothesis (for both `φ` and its inverse — G1 v1 finding 1), so the
same construction serves the `m ≥ 5` layer (via `fiber_pres`) and the
`m = 3` layer (via `fiber_pres_m3`).  Cert-free.
-/

import Census.Descent

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-- A black automorphism preserves the central fibers: it moves every
central translate of `p` to a central translate of `φ p`. -/
def FiberPres (P : Shape) (φ : BlackAutC P) : Prop :=
  ∀ (p : QC P) (k : Int),
    ∃ j : Int, φ.toFun (p * zPowC P k) = φ.toFun p * zPowC P j

/-- The `m ≥ 5` layer inhabits `FiberPres` (via the landed
`fiber_pres`). -/
theorem fiberPres_of_m5 (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P) :
    FiberPres P φ := fun p k => fiber_pres P hm φ p k

/-- The inverse of a rooted automorphism is rooted. -/
theorem BlackAutC.inv_isRooted (φ : BlackAutC P) (hroot : φ.toFun 1 = 1) :
    (BlackAutC.inv φ).toFun 1 = 1 := by
  show φ.invFun 1 = 1
  have h := φ.left_inv 1
  rw [hroot] at h
  exact h

/-- Fiber preservation in projection form. -/
theorem projGrid_fiber_congr_of (φ : BlackAutC P) (hfib : FiberPres P φ)
    {p q : QC P} (h : projGrid P p = projGrid P q) :
    projGrid P (φ.toFun p) = projGrid P (φ.toFun q) := by
  obtain ⟨k, rfl⟩ := (projGrid_eq_iff P p q).mp h
  obtain ⟨j, hj⟩ := hfib p k
  rw [hj]
  exact (projGrid_eq_iff P _ _).mpr ⟨j, rfl⟩

theorem descendF_forward (φ : BlackAutC P) (hfib : FiberPres P φ)
    {g h : QC (gridOf P)} (hadj : blackAdjC (gridOf P) g h) :
    blackAdjC (gridOf P) (projGrid P (φ.toFun (gridSec P g)))
      (projGrid P (φ.toFun (gridSec P h))) := by
  obtain ⟨s, rfl⟩ := hadj
  have hfibeq : projGrid P (gridSec P (g * evalStepC (gridOf P) s))
      = projGrid P (gridSec P g * evalStepC P s) := by
    rw [projGrid_gridSec, projGrid_mul, projGrid_gridSec, projGrid_evalStepC]
  have hkey := projGrid_fiber_congr_of φ hfib hfibeq
  obtain ⟨s', hs'⟩ :=
    (φ.map_black (gridSec P g) (gridSec P g * evalStepC P s)).mp ⟨s, rfl⟩
  refine ⟨s', ?_⟩
  rw [hkey, hs', projGrid_mul, projGrid_evalStepC]

theorem descendF_left_aux (φ : BlackAutC P)
    (hfibInv : FiberPres P (BlackAutC.inv φ)) (g : QC (gridOf P)) :
    projGrid P (φ.invFun (gridSec P (projGrid P (φ.toFun (gridSec P g)))))
      = g := by
  have h1 : projGrid P (gridSec P (projGrid P (φ.toFun (gridSec P g))))
      = projGrid P (φ.toFun (gridSec P g)) := projGrid_gridSec P _
  have h2 : projGrid P (φ.invFun (gridSec P (projGrid P
        (φ.toFun (gridSec P g)))))
      = projGrid P (φ.invFun (φ.toFun (gridSec P g))) :=
    projGrid_fiber_congr_of (BlackAutC.inv φ) hfibInv h1
  rw [h2, φ.left_inv, projGrid_gridSec]

theorem descendF_right_aux (φ : BlackAutC P) (hfib : FiberPres P φ)
    (g : QC (gridOf P)) :
    projGrid P (φ.toFun (gridSec P (projGrid P (φ.invFun (gridSec P g)))))
      = g := by
  have h1 : projGrid P (gridSec P (projGrid P (φ.invFun (gridSec P g))))
      = projGrid P (φ.invFun (gridSec P g)) := projGrid_gridSec P _
  have h2 : projGrid P (φ.toFun (gridSec P (projGrid P
        (φ.invFun (gridSec P g)))))
      = projGrid P (φ.toFun (φ.invFun (gridSec P g))) :=
    projGrid_fiber_congr_of φ hfib h1
  rw [h2, φ.right_inv, projGrid_gridSec]

/-- **The fiber-preservation descent.** A black automorphism whose
fibers (and its inverse's fibers) are preserved descends to the
grid. -/
def descendF (φ : BlackAutC P) (hfib : FiberPres P φ)
    (hfibInv : FiberPres P (BlackAutC.inv φ)) : BlackAutC (gridOf P) where
  toFun := fun g => projGrid P (φ.toFun (gridSec P g))
  invFun := fun g => projGrid P (φ.invFun (gridSec P g))
  left_inv := descendF_left_aux φ hfibInv
  right_inv := descendF_right_aux φ hfib
  map_black := by
    intro g h
    constructor
    · exact descendF_forward φ hfib
    · intro hadj
      have h2 := descendF_forward (BlackAutC.inv φ) hfibInv hadj
      have e1 := descendF_left_aux φ hfibInv g
      have e2 := descendF_left_aux φ hfibInv h
      rw [← e1, ← e2]
      exact h2

theorem descendF_one (φ : BlackAutC P) (hfib : FiberPres P φ)
    (hfibInv : FiberPres P (BlackAutC.inv φ)) (hroot : φ.toFun 1 = 1) :
    (descendF φ hfib hfibInv).toFun 1 = 1 := by
  show projGrid P (φ.toFun (gridSec P 1)) = 1
  have hsec : gridSec P (1 : QC (gridOf P)) = (1 : QC P) := rfl
  rw [hsec, hroot, projGrid_one]

theorem descendF_proj (φ : BlackAutC P) (hfib : FiberPres P φ)
    (hfibInv : FiberPres P (BlackAutC.inv φ)) (p : QC P) :
    (descendF φ hfib hfibInv).toFun (projGrid P p) = projGrid P (φ.toFun p) := by
  show projGrid P (φ.toFun (gridSec P (projGrid P p))) = projGrid P (φ.toFun p)
  exact projGrid_fiber_congr_of φ hfib (projGrid_gridSec P (projGrid P p))

end QC

end Census
