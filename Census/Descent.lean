/-
# Census.Descent — descent of rooted automorphisms to the grid (P5 stage H)

Implements the G1-APPROVED P5 design (consult `20260611-p5-torus-g1-*`,
item H): the grid projection `projGrid : QC P → QC (gridOf P)` is a
basepoint-preserving graph homomorphism whose fibers are exactly the
central-power cosets (`projGrid_eq_iff`, the explicit fiber theorem of
G1 finding 3); for `5 ≤ m` the landed red layer
(`qRedPredAt_iff_central5`) plus the automorphism transport
(`maps_qRedPredAt_iff`) make every black automorphism fiber-preserving,
so a rooted `φ : BlackAutC P` descends to a rooted
`descend φ : BlackAutC (gridOf P)` with
`descend φ ∘ projGrid = projGrid ∘ φ` (`descend_proj`).  The P6
δ-argument consumes this together with `grid_rigidity`.
-/

import Census.Red5
import Census.Grid

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### The grid projection -/

/-- `N P ⊆ N (gridOf P)`: forget the central congruence. -/
theorem memN_gridOf_of_memN (P : Shape) {d : H} (h : memN P d) :
    memN (gridOf P) d := by
  obtain ⟨a, b, hi, hj, _⟩ := h
  exact (memN_gridOf_iff P d).mpr ⟨a, b, hi, hj⟩

/-- Projection of a census quotient onto its grid. -/
def projGrid (P : Shape) (p : QC P) : QC (gridOf P) :=
  reduceC (gridOf P) (liftC p)

/-- The projection intertwines the two reductions: reducing into the
box and then projecting is projecting the cover element directly. -/
theorem projGrid_reduceC (P : Shape) (e : H) :
    projGrid P (reduceC P e) = reduceC (gridOf P) e := by
  have h := reduceC_left_coset (gridOf P)
    (memN_gridOf_of_memN P (memN_cosetWitness P e)) (liftC (reduceC P e))
  rw [cosetWitness_mul] at h
  exact h.symm

/-- `projGrid` is a homomorphism. -/
theorem projGrid_mul (P : Shape) (p q : QC P) :
    projGrid P (p * q) = projGrid P p * projGrid P q := by
  show projGrid P (reduceC P (liftC p * liftC q)) = _
  rw [projGrid_reduceC, reduceC_mul]
  rfl

theorem projGrid_one (P : Shape) : projGrid P (1 : QC P) = 1 := by
  show reduceC (gridOf P) (liftC (1 : QC P)) = 1
  rw [liftC_one]
  exact reduceC_one (gridOf P)

theorem projGrid_evalStepC (P : Shape) (s : Step) :
    projGrid P (evalStepC P s) = evalStepC (gridOf P) s :=
  projGrid_reduceC P (evalStepH s)

theorem projGrid_evalWordC (P : Shape) (w : Word) :
    projGrid P (evalWordC P w) = evalWordC (gridOf P) w := by
  rw [evalWordC_eq, projGrid_reduceC, evalWordC_eq]

/-- The box components of the projection are the box components. -/
theorem projGrid_x (p : QC P) : (projGrid P p).x = p.x :=
  congrArg QC.x (reduceC_liftC p)

theorem projGrid_y (p : QC P) : (projGrid P p).y = p.y :=
  congrArg QC.y (reduceC_liftC p)

/-- Section of `projGrid` (zero central coordinate). -/
def gridSec (P : Shape) (g : QC (gridOf P)) : QC P :=
  ⟨g.x, g.y, ⟨0, P.posm⟩⟩

theorem projGrid_gridSec (P : Shape) (g : QC (gridOf P)) :
    projGrid P (gridSec P g) = g := by
  have h : reduceC (gridOf P) (liftC (gridSec P g))
      = reduceC (gridOf P) (liftC g) :=
    gridReduce_eq_of_plane P rfl rfl
  show reduceC (gridOf P) (liftC (gridSec P g)) = g
  rw [h, reduceC_liftC]

/-! ### Central powers and the fiber theorem -/

/-- Central powers `z^k` in the quotient. -/
def zPowC (P : Shape) (k : Int) : QC P := reduceC P ⟨0, 0, k⟩

theorem zPowC_zero (P : Shape) : zPowC P 0 = 1 := by
  have h : (⟨0, 0, 0⟩ : H) = 1 := rfl
  show reduceC P ⟨0, 0, 0⟩ = 1
  rw [h, reduceC_one]

/-- Multiplying into a reduction happens upstairs. -/
theorem mul_reduceC (g : QC P) (e : H) :
    g * reduceC P e = reduceC P (liftC g * e) := by
  have h : reduceC P (liftC g * e) = reduceC P (liftC g) * reduceC P e :=
    reduceC_mul P _ _
  rw [h, reduceC_liftC]

/-- Normal form of a central translate. -/
theorem mul_zPowC (p : QC P) (k : Int) :
    p * zPowC P k
      = reduceC P ⟨(p.x.val : Int), (p.y.val : Int), (p.t.val : Int) + k⟩ := by
  show p * reduceC P ⟨0, 0, k⟩ = _
  rw [mul_reduceC]
  exact congrArg (reduceC P) (by ext <;> simp)

/-- Stepping a central power up. -/
theorem mul_zPowC_succ (p : QC P) (k : Int) :
    (p * zPowC P k) * zC P = p * zPowC P (k + 1) := by
  have hz : zC P = reduceC P H.Z := rfl
  rw [mul_zPowC p k, mul_zPowC p (k + 1), hz, ← reduceC_mul]
  exact congrArg (reduceC P) (by ext <;> simp <;> omega)

/-- Stepping a central power down. -/
theorem mul_zPowC_pred (p : QC P) (k : Int) :
    (p * zPowC P k) * invC (zC P) = p * zPowC P (k - 1) := by
  rw [mul_zPowC p k, mul_zPowC p (k - 1), invC_zC_eq, ← reduceC_mul]
  exact congrArg (reduceC P) (by ext <;> simp <;> omega)

/-- Central powers project to the basepoint. -/
theorem zPowC_projGrid (P : Shape) (k : Int) : projGrid P (zPowC P k) = 1 := by
  show projGrid P (reduceC P ⟨0, 0, k⟩) = 1
  rw [projGrid_reduceC]
  have hmem : memN (gridOf P) ⟨0, 0, k⟩ :=
    (memN_gridOf_iff P _).mpr
      ⟨0, 0, by show (0 : Int) = 0 * (P.e11 : Int); omega,
        by show (0 : Int) = 0 * (P.e12 : Int) + 0 * (P.e22 : Int); omega⟩
  have h2 := reduceC_left_coset (gridOf P) hmem (1 : H)
  rw [H.mul_one'] at h2
  rw [h2, reduceC_one]

/-- **The fiber theorem** (G1 finding 3): two box elements project to
the same grid element iff they differ by a central power. -/
theorem projGrid_eq_iff (P : Shape) (p q : QC P) :
    projGrid P p = projGrid P q ↔ ∃ k : Int, q = p * zPowC P k := by
  constructor
  · intro h
    have hx : p.x = q.x :=
      (projGrid_x p).symm.trans ((congrArg QC.x h).trans (projGrid_x q))
    have hy : p.y = q.y :=
      (projGrid_y p).symm.trans ((congrArg QC.y h).trans (projGrid_y q))
    refine ⟨(q.t.val : Int) - (p.t.val : Int), ?_⟩
    rw [mul_zPowC]
    have hH : (⟨(p.x.val : Int), (p.y.val : Int),
        (p.t.val : Int) + ((q.t.val : Int) - (p.t.val : Int))⟩ : H)
        = liftC q := by
      ext
      · show (p.x.val : Int) = (q.x.val : Int)
        rw [hx]
      · show (p.y.val : Int) = (q.y.val : Int)
        rw [hy]
      · show (p.t.val : Int) + ((q.t.val : Int) - (p.t.val : Int))
            = (q.t.val : Int)
        omega
    rw [hH, reduceC_liftC]
  · rintro ⟨k, rfl⟩
    rw [projGrid_mul, zPowC_projGrid, mul_one']

/-! ### Fiber preservation along automorphisms (red layer, `5 ≤ m`) -/

theorem fiber_pres_nat (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P)
    (p : QC P) (n : Nat) :
    ∃ j : Int, φ.toFun (p * zPowC P (n : Int)) = φ.toFun p * zPowC P j := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    show φ.toFun (p * zPowC P 0) = φ.toFun p * zPowC P 0
    rw [zPowC_zero, mul_one', mul_one']
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    have hcast : p * zPowC P ((n + 1 : Nat) : Int)
        = p * zPowC P ((n : Int) + 1) :=
      congrArg (fun t => p * zPowC P t) (by omega)
    rw [hcast, ← mul_zPowC_succ]
    have hred : qRedPredAt P (p * zPowC P (n : Int))
        ((p * zPowC P (n : Int)) * zC P) = true :=
      (qRedPredAt_iff_central5 P hm _ _).mpr (Or.inl rfl)
    have hred' : qRedPredAt P (φ.toFun (p * zPowC P (n : Int)))
        (φ.toFun ((p * zPowC P (n : Int)) * zC P)) = true := by
      rw [φ.maps_qRedPredAt_iff]
      exact hred
    rcases (qRedPredAt_iff_central5 P hm _ _).mp hred' with h5 | h5
    · exact ⟨j + 1, by rw [h5, hj, mul_zPowC_succ]⟩
    · exact ⟨j - 1, by rw [h5, hj, mul_zPowC_pred]⟩

theorem fiber_pres_negnat (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P)
    (p : QC P) (n : Nat) :
    ∃ j : Int, φ.toFun (p * zPowC P (-(n : Int)))
      = φ.toFun p * zPowC P j := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    show φ.toFun (p * zPowC P 0) = φ.toFun p * zPowC P 0
    rw [zPowC_zero, mul_one', mul_one']
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    have hcast : p * zPowC P (-((n + 1 : Nat) : Int))
        = p * zPowC P ((-(n : Int)) - 1) :=
      congrArg (fun t => p * zPowC P t) (by omega)
    rw [hcast, ← mul_zPowC_pred]
    have hred : qRedPredAt P (p * zPowC P (-(n : Int)))
        ((p * zPowC P (-(n : Int))) * invC (zC P)) = true :=
      (qRedPredAt_iff_central5 P hm _ _).mpr (Or.inr rfl)
    have hred' : qRedPredAt P (φ.toFun (p * zPowC P (-(n : Int))))
        (φ.toFun ((p * zPowC P (-(n : Int))) * invC (zC P))) = true := by
      rw [φ.maps_qRedPredAt_iff]
      exact hred
    rcases (qRedPredAt_iff_central5 P hm _ _).mp hred' with h5 | h5
    · exact ⟨j + 1, by rw [h5, hj, mul_zPowC_succ]⟩
    · exact ⟨j - 1, by rw [h5, hj, mul_zPowC_pred]⟩

/-- **Automorphisms move central powers to central powers** (`5 ≤ m`):
the image of a fiber-mate is a fiber-mate of the image. -/
theorem fiber_pres (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P)
    (p : QC P) (k : Int) :
    ∃ j : Int, φ.toFun (p * zPowC P k) = φ.toFun p * zPowC P j := by
  rcases Decidable.em (0 ≤ k) with hk | hk
  · have hcast : p * zPowC P k = p * zPowC P ((k.toNat : Nat) : Int) :=
      congrArg (fun t => p * zPowC P t) (by omega)
    rw [hcast]
    exact fiber_pres_nat P hm φ p k.toNat
  · have hcast : p * zPowC P k = p * zPowC P (-(((-k).toNat : Nat) : Int)) :=
      congrArg (fun t => p * zPowC P t) (by omega)
    rw [hcast]
    exact fiber_pres_negnat P hm φ p (-k).toNat

/-- Fiber preservation in projection form. -/
theorem projGrid_fiber_congr (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P)
    {p q : QC P} (h : projGrid P p = projGrid P q) :
    projGrid P (φ.toFun p) = projGrid P (φ.toFun q) := by
  obtain ⟨k, rfl⟩ := (projGrid_eq_iff P p q).mp h
  obtain ⟨j, hj⟩ := fiber_pres P hm φ p k
  rw [hj]
  exact (projGrid_eq_iff P _ _).mpr ⟨j, rfl⟩

/-! ### The descended automorphism -/

theorem descend_forward (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P)
    {g h : QC (gridOf P)} (hadj : blackAdjC (gridOf P) g h) :
    blackAdjC (gridOf P) (projGrid P (φ.toFun (gridSec P g)))
      (projGrid P (φ.toFun (gridSec P h))) := by
  obtain ⟨s, rfl⟩ := hadj
  have hfib : projGrid P (gridSec P (g * evalStepC (gridOf P) s))
      = projGrid P (gridSec P g * evalStepC P s) := by
    rw [projGrid_gridSec, projGrid_mul, projGrid_gridSec, projGrid_evalStepC]
  have hkey := projGrid_fiber_congr P hm φ hfib
  obtain ⟨s', hs'⟩ :=
    (φ.map_black (gridSec P g) (gridSec P g * evalStepC P s)).mp ⟨s, rfl⟩
  refine ⟨s', ?_⟩
  rw [hkey, hs', projGrid_mul, projGrid_evalStepC]

theorem descend_left_aux (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P)
    (g : QC (gridOf P)) :
    projGrid P (φ.invFun (gridSec P (projGrid P (φ.toFun (gridSec P g)))))
      = g := by
  have h1 : projGrid P (gridSec P (projGrid P (φ.toFun (gridSec P g))))
      = projGrid P (φ.toFun (gridSec P g)) := projGrid_gridSec P _
  have h2 : projGrid P (φ.invFun (gridSec P (projGrid P
        (φ.toFun (gridSec P g)))))
      = projGrid P (φ.invFun (φ.toFun (gridSec P g))) :=
    projGrid_fiber_congr P hm (BlackAutC.inv φ) h1
  rw [h2, φ.left_inv, projGrid_gridSec]

theorem descend_right_aux (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P)
    (g : QC (gridOf P)) :
    projGrid P (φ.toFun (gridSec P (projGrid P (φ.invFun (gridSec P g)))))
      = g := by
  have h1 : projGrid P (gridSec P (projGrid P (φ.invFun (gridSec P g))))
      = projGrid P (φ.invFun (gridSec P g)) := projGrid_gridSec P _
  have h2 : projGrid P (φ.toFun (gridSec P (projGrid P
        (φ.invFun (gridSec P g)))))
      = projGrid P (φ.toFun (φ.invFun (gridSec P g))) :=
    projGrid_fiber_congr P hm φ h1
  rw [h2, φ.right_inv, projGrid_gridSec]

/-- **Descent** (P5 stage H headline): for `5 ≤ m`, a black
automorphism of the census quotient descends to the grid. -/
def descend (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P) :
    BlackAutC (gridOf P) where
  toFun := fun g => projGrid P (φ.toFun (gridSec P g))
  invFun := fun g => projGrid P (φ.invFun (gridSec P g))
  left_inv := descend_left_aux P hm φ
  right_inv := descend_right_aux P hm φ
  map_black := by
    intro g h
    constructor
    · exact descend_forward P hm φ
    · intro hadj
      have h2 := descend_forward P hm (BlackAutC.inv φ) hadj
      have e1 := descend_left_aux P hm φ g
      have e2 := descend_left_aux P hm φ h
      rw [← e1, ← e2]
      exact h2

/-- The descent is rooted when `φ` is. -/
theorem descend_one (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P)
    (hroot : φ.toFun 1 = 1) :
    (descend P hm φ).toFun 1 = 1 := by
  show projGrid P (φ.toFun (gridSec P 1)) = 1
  have hsec : gridSec P (1 : QC (gridOf P)) = (1 : QC P) := rfl
  rw [hsec, hroot, projGrid_one]

/-- The commuting square `descend φ ∘ projGrid = projGrid ∘ φ`. -/
theorem descend_proj (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P)
    (p : QC P) :
    (descend P hm φ).toFun (projGrid P p) = projGrid P (φ.toFun p) := by
  show projGrid P (φ.toFun (gridSec P (projGrid P p))) = projGrid P (φ.toFun p)
  exact projGrid_fiber_congr P hm φ (projGrid_gridSec P (projGrid P p))

end QC

end Census
