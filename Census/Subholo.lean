/-
# Census.Subholo — subholomorphy for every census shape with m ≥ 5 (P6, T1a)

Implements the G1-APPROVED P6 design (consult
`20260611-p6-subholo-g1-*`): the grid step law (from `additivity` +
grid word-reachability), the **box step law** — for `5 ≤ m` every
rooted black automorphism moves every edge by a fixed signed
permutation of the generators, with no central correction (the
fiber-rigidity step, via the descent) — word transport, box
word-reachability (plane section + central words), and the headline:

    theorem subholo_m_ge5 (P) (hm : 5 ≤ P.m) : subholoBlack P

every rooted automorphism of the black graph IS a group automorphism
of `QC P` preserving the generator set (T1a), plus the signed-perm
classification `step_table_m_ge5` (the P7 feed).
-/

import Census.GridRigidity
import Census.Descent
import Census.DescentGen

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### Word-evaluation append law -/

theorem evalWordC_append (P : Shape) (u v : Word) :
    evalWordC P (u ++ v) = evalWordC P u * evalWordC P v := by
  rw [evalWordC_eq, evalWordH_append, reduceC_mul, ← evalWordC_eq,
    ← evalWordC_eq]

/-! ### Grid reachability and the grid step law -/

/-- Every grid element is a word evaluation (G1 finding 1: through
`reduceC_liftC` and plane equality of reductions). -/
theorem exists_word_grid (P : Shape) (g : QC (gridOf P)) :
    ∃ w : Word, evalWordC (gridOf P) w = g := by
  obtain ⟨w, hwi, hwj⟩ := exists_word_plane (liftC g).i (liftC g).j
  refine ⟨w, ?_⟩
  rw [evalWordC_eq, gridReduce_eq_of_plane P hwi hwj, reduceC_liftC]

/-- **The grid step law**: a rooted grid automorphism moves every
edge by its root signed permutation. -/
theorem grid_step_law (P : Shape) (h5 : plane5 P)
    (F : BlackAutC (gridOf P)) (hroot : F.toFun 1 = 1) :
    ∃ σ : SignedPerm, ∀ (g : QC (gridOf P)) (s : Step),
      F.toFun (g * evalStepC (gridOf P) s)
        = F.toFun g * evalStepC (gridOf P) (σ.act s) := by
  obtain ⟨σ, hσ⟩ := root_signedPerm P h5 F hroot
  refine ⟨σ, fun g s => ?_⟩
  obtain ⟨w, rfl⟩ := exists_word_grid P g
  exact additivity P h5 F hroot σ hσ w.length w (Nat.le_refl _) s

/-- **The grid step law as a Prop** (the grid-rigidity interface): a
rooted grid automorphism moves every edge by a fixed signed
permutation. -/
def GridStepLaw (P : Shape) (F : BlackAutC (gridOf P)) : Prop :=
  ∃ σ : SignedPerm, ∀ (g : QC (gridOf P)) (s : Step),
    F.toFun (g * evalStepC (gridOf P) s)
      = F.toFun g * evalStepC (gridOf P) (σ.act s)

/-- Wrap-free grids satisfy the grid step law (= `grid_step_law`). -/
theorem gridStepLaw_of_plane5 (P : Shape) (h5 : plane5 P)
    (F : BlackAutC (gridOf P)) (hroot : F.toFun 1 = 1) :
    GridStepLaw P F := grid_step_law P h5 F hroot

/-! ### The box step law (fiber rigidity) -/

/-- Grid steps are injective under wrap-freeness. -/
theorem grid_step_injective (P : Shape) (h5 : plane5 P) {s t : Step}
    (h : evalStepC (gridOf P) s = evalStepC (gridOf P) t) : s = t := by
  rcases Decidable.em (s = t) with hst | hst
  · exact hst
  · exact absurd h (grid_step_ne P h5 hst)

/-- A small grid lattice vector vanishes when both axis periods are
`≥ 3` (the grid has `m = 1`, so this is pure plane arithmetic). -/
theorem memN_gridOf_small (P : Shape) (h11 : 3 ≤ P.e11) (h22 : 3 ≤ P.e22)
    {d : H} (hmem : memN (gridOf P) d)
    (hi : d.i.natAbs < 3) (hj : d.j.natAbs < 3) : d.i = 0 ∧ d.j = 0 := by
  obtain ⟨a, b, hdi, hdj⟩ := (memN_gridOf_iff P d).mp hmem
  have ha : a = 0 := by
    rcases Decidable.em (a = 0) with h0 | h0
    · exact h0
    · exfalso
      have hge : 1 ≤ a.natAbs := by
        rcases Decidable.em (a.natAbs = 0) with hz | hz
        · exact absurd (Int.natAbs_eq_zero.mp hz) h0
        · omega
      have : (a * (P.e11 : Int)).natAbs = a.natAbs * P.e11 := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h2 : a.natAbs * P.e11 < 3 := by rw [← this, ← hdi]; exact hi
      have h3 : 1 * P.e11 ≤ a.natAbs * P.e11 := Nat.mul_le_mul_right _ hge
      omega
  subst ha
  have hb : b = 0 := by
    rcases Decidable.em (b = 0) with h0 | h0
    · exact h0
    · exfalso
      have hge : 1 ≤ b.natAbs := by
        rcases Decidable.em (b.natAbs = 0) with hz | hz
        · exact absurd (Int.natAbs_eq_zero.mp hz) h0
        · omega
      have hdj' : d.j = b * (P.e22 : Int) := by
        rw [hdj, Int.zero_mul, Int.zero_add]
      have : (b * (P.e22 : Int)).natAbs = b.natAbs * P.e22 := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h2 : b.natAbs * P.e22 < 3 := by rw [← this, ← hdj']; exact hj
      have h3 : 1 * P.e22 ≤ b.natAbs * P.e22 := Nat.mul_le_mul_right _ hge
      omega
  subst hb
  refine ⟨by rw [hdi, Int.zero_mul], ?_⟩
  rw [hdj, Int.zero_mul, Int.zero_mul, Int.add_zero]

/-- **Grid step injectivity, uniform** (no `plane5`): the four
generators stay distinct in any grid with both axis periods `≥ 3`.
The step-difference has `ℓ¹ ≤ 2 < 3`, so `memN_gridOf_small`
collapses it. -/
theorem grid_step_injective_small (P : Shape) (h11 : 3 ≤ P.e11)
    (h22 : 3 ≤ P.e22) {s t : Step}
    (h : evalStepC (gridOf P) s = evalStepC (gridOf P) t) : s = t := by
  have hw : evalWordC (gridOf P) [s] = evalWordC (gridOf P) [t] := by
    show evalStepC (gridOf P) s * 1 = evalStepC (gridOf P) t * 1
    rw [h]
  have hmem := (evalWordC_eq_iff_memN (gridOf P) [s] [t]).mp hw
  cases s <;> cases t <;>
    first
      | rfl
      | exact absurd (memN_gridOf_small P h11 h22 hmem (by decide) (by decide))
          (by decide)

/-- **The box step law** (P6 item 2): for `5 ≤ m`, a rooted black
automorphism of `QC P` moves every edge by a fixed signed
permutation of the generators — the central offset dies because the
image step is an honest `Step`. -/
theorem box_step_law (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P)
    (hroot : φ.toFun 1 = 1) :
    ∃ σ : SignedPerm, ∀ (p : QC P) (s : Step),
      φ.toFun (p * evalStepC P s)
        = φ.toFun p * evalStepC P (σ.act s) := by
  have h5 := plane5_of_m5 P hm
  obtain ⟨σ, hgrid⟩ := grid_step_law P h5 (descend P hm φ)
    (descend_one P hm φ hroot)
  refine ⟨σ, fun p s => ?_⟩
  obtain ⟨t, ht⟩ := (φ.map_black p (p * evalStepC P s)).mp ⟨s, rfl⟩
  -- project the image edge to the grid
  have hproj : projGrid P (φ.toFun (p * evalStepC P s))
      = projGrid P (φ.toFun p) * evalStepC (gridOf P) t := by
    rw [ht, projGrid_mul, projGrid_evalStepC]
  -- the descended automorphism evaluates the same projection
  have hgridside : projGrid P (φ.toFun (p * evalStepC P s))
      = projGrid P (φ.toFun p) * evalStepC (gridOf P) (σ.act s) := by
    rw [← descend_proj P hm φ, projGrid_mul, projGrid_evalStepC,
      hgrid (projGrid P p) s, descend_proj P hm φ]
  have hsteps : evalStepC (gridOf P) t = evalStepC (gridOf P) (σ.act s) :=
    left_cancel (projGrid P (φ.toFun p)) _ _ (hproj.symm.trans hgridside)
  rw [ht, grid_step_injective P h5 hsteps]

/-- **The box step law, generic** (M3-5a): the fiber-rigidity step
parameterized over (global) fiber preservation, the grid step law,
and grid step injectivity — no `5 ≤ m`.  Recovers `box_step_law`
(m ≥ 5) and feeds the m = 3 instantiations. -/
theorem box_step_law_of (P : Shape) (φ : BlackAutC P) (hroot : φ.toFun 1 = 1)
    (hfib : ∀ ψ : BlackAutC P, ψ.toFun 1 = 1 → FiberPres P ψ)
    (hgrid : ∀ F : BlackAutC (gridOf P), F.toFun 1 = 1 → GridStepLaw P F)
    (hinj : ∀ s t : Step,
      evalStepC (gridOf P) s = evalStepC (gridOf P) t → s = t) :
    ∃ σ : SignedPerm, ∀ (p : QC P) (s : Step),
      φ.toFun (p * evalStepC P s) = φ.toFun p * evalStepC P (σ.act s) := by
  have hfφ : FiberPres P φ := hfib φ hroot
  have hfInv : FiberPres P (BlackAutC.inv φ) :=
    hfib (BlackAutC.inv φ) (BlackAutC.inv_isRooted φ hroot)
  obtain ⟨σ, hgridlaw⟩ := hgrid (descendF φ hfφ hfInv)
    (descendF_one φ hfφ hfInv hroot)
  refine ⟨σ, fun p s => ?_⟩
  obtain ⟨t, ht⟩ := (φ.map_black p (p * evalStepC P s)).mp ⟨s, rfl⟩
  have hproj : projGrid P (φ.toFun (p * evalStepC P s))
      = projGrid P (φ.toFun p) * evalStepC (gridOf P) t := by
    rw [ht, projGrid_mul, projGrid_evalStepC]
  have hgridside : projGrid P (φ.toFun (p * evalStepC P s))
      = projGrid P (φ.toFun p) * evalStepC (gridOf P) (σ.act s) := by
    rw [← descendF_proj φ hfφ hfInv, projGrid_mul, projGrid_evalStepC,
      hgridlaw (projGrid P p) s, descendF_proj φ hfφ hfInv]
  have hsteps : evalStepC (gridOf P) t = evalStepC (gridOf P) (σ.act s) :=
    left_cancel (projGrid P (φ.toFun p)) _ _ (hproj.symm.trans hgridside)
  rw [ht, hinj _ _ hsteps]

/-! ### Word transport and box reachability -/

/-- Word transport at every basepoint, under a step table. -/
theorem word_transport (P : Shape) (φ : BlackAutC P) (σ : SignedPerm)
    (hstep : ∀ (p : QC P) (s : Step),
      φ.toFun (p * evalStepC P s) = φ.toFun p * evalStepC P (σ.act s)) :
    ∀ (v : Word) (p : QC P),
      φ.toFun (p * evalWordC P v) = φ.toFun p * evalWordC P (σ.mapWord v) := by
  intro v
  induction v with
  | nil =>
    intro p
    show φ.toFun (p * 1) = φ.toFun p * 1
    rw [mul_one', mul_one']
  | cons s v ih =>
    intro p
    have hassoc : p * evalWordC P (s :: v)
        = (p * evalStepC P s) * evalWordC P v := by
      show p * (evalStepC P s * evalWordC P v) = _
      exact (mul_assoc' _ _ _).symm
    rw [hassoc, ih (p * evalStepC P s), hstep p s]
    show (φ.toFun p * evalStepC P (σ.act s)) * evalWordC P (σ.mapWord v)
        = φ.toFun p * (evalStepC P (σ.act s) * evalWordC P (σ.mapWord v))
    exact mul_assoc' _ _ _

/-- Central powers are word-reachable (G1 finding 5). -/
theorem exists_word_zPowC (P : Shape) (k : Int) :
    ∃ w : Word, evalWordC P w = zPowC P k := by
  have hz : evalWordC P [.Ap, .Cp, .Am, .Cm] = zC P := by
    rw [evalWordC_eq, evalWordH_wordZ]
    rfl
  have hzinv : evalWordC P [.Cp, .Ap, .Cm, .Am] = invC (zC P) := by
    rw [evalWordC_eq, evalWordH_wordZinv, invC_zC_eq]
  have hsucc : ∀ j : Int, zPowC P j * zC P = zPowC P (j + 1) := by
    intro j
    have h := mul_zPowC_succ (1 : QC P) j
    rwa [one_mul', one_mul'] at h
  have hpred : ∀ j : Int, zPowC P j * invC (zC P) = zPowC P (j - 1) := by
    intro j
    have h := mul_zPowC_pred (1 : QC P) j
    rwa [one_mul', one_mul'] at h
  have hnat : ∀ n : Nat, ∃ w : Word, evalWordC P w = zPowC P (n : Int) := by
    intro n
    induction n with
    | zero => exact ⟨[], (zPowC_zero P).symm⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨w ++ [.Ap, .Cp, .Am, .Cm], ?_⟩
      have hcast : zPowC P ((n + 1 : Nat) : Int)
          = zPowC P ((n : Int) + 1) := congrArg (zPowC P) (by omega)
      rw [evalWordC_append, hw, hz, hcast]
      exact hsucc (n : Int)
  have hneg : ∀ n : Nat, ∃ w : Word, evalWordC P w = zPowC P (-(n : Int)) := by
    intro n
    induction n with
    | zero => exact ⟨[], (zPowC_zero P).symm⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨w ++ [.Cp, .Ap, .Cm, .Am], ?_⟩
      have hcast : zPowC P (-((n + 1 : Nat) : Int))
          = zPowC P ((-(n : Int)) - 1) := congrArg (zPowC P) (by omega)
      rw [evalWordC_append, hw, hzinv, hcast]
      exact hpred (-(n : Int))
  rcases Decidable.em (0 ≤ k) with hk | hk
  · obtain ⟨w, hw⟩ := hnat k.toNat
    refine ⟨w, hw.trans (congrArg (zPowC P) (by omega))⟩
  · obtain ⟨w, hw⟩ := hneg (-k).toNat
    refine ⟨w, hw.trans (congrArg (zPowC P) (by omega))⟩

/-- **Box reachability**: every element of `QC P` is a word
evaluation (plane section `Ap^x Cp^y`, then central words). -/
theorem exists_word_box (P : Shape) (q : QC P) :
    ∃ w : Word, evalWordC P w = q := by
  -- the plane section
  have hfib : projGrid P (evalWordC P
      (List.replicate q.x.val .Ap ++ List.replicate q.y.val .Cp))
      = projGrid P q := by
    rw [projGrid_evalWordC, evalWordC_eq]
    show reduceC (gridOf P) (evalWordH _) = reduceC (gridOf P) (liftC q)
    apply gridReduce_eq_of_plane
    · rw [evalWordH_append, H.mul_i, evalWordH_replicate_Ap,
        evalWordH_replicate_Cp]
      show (q.x.val : Int) + 0 = (q.x.val : Int)
      omega
    · rw [evalWordH_append, H.mul_j, evalWordH_replicate_Ap,
        evalWordH_replicate_Cp]
      show (0 : Int) + (q.y.val : Int) = (q.y.val : Int)
      omega
  obtain ⟨k, hk⟩ := (projGrid_eq_iff P _ _).mp hfib
  obtain ⟨zw, hzw⟩ := exists_word_zPowC P k
  refine ⟨(List.replicate q.x.val .Ap ++ List.replicate q.y.val .Cp) ++ zw, ?_⟩
  rw [evalWordC_append, hzw, ← hk]

/-! ### The headline (T1a) -/

/-- Rootedness of a black automorphism. -/
def BlackAutC.IsRooted (φ : BlackAutC P) : Prop := φ.toFun 1 = 1

/-- A group automorphism of `QC P` preserving the generator set. -/
structure AutGS (P : Shape) where
  toFun : QC P → QC P
  invFun : QC P → QC P
  left_inv : ∀ q, invFun (toFun q) = q
  right_inv : ∀ q, toFun (invFun q) = q
  map_mul : ∀ p q, toFun (p * q) = toFun p * toFun q
  maps_S : ∀ s : Step, ∃ s' : Step, toFun (evalStepC P s) = evalStepC P s'

/-- **Subholomorphy** of the black graph: every rooted automorphism
is (induced by) a group automorphism preserving `S`. -/
def subholoBlack (P : Shape) : Prop :=
  ∀ φ : BlackAutC P, φ.IsRooted →
    ∃ ψ : AutGS P, ∀ g : QC P, φ.toFun g = ψ.toFun g

/-- **Subholomorphy from the box step law** (the m-agnostic glue):
word transport + box reachability package any per-automorphism box
step law into a group automorphism preserving `S`. -/
theorem subholoBlack_of_box_step (P : Shape)
    (hbox : ∀ φ : BlackAutC P, φ.IsRooted →
      ∃ σ : SignedPerm, ∀ (p : QC P) (s : Step),
        φ.toFun (p * evalStepC P s) = φ.toFun p * evalStepC P (σ.act s)) :
    subholoBlack P := by
  intro φ hroot
  have hroot' : φ.toFun 1 = 1 := hroot
  obtain ⟨σ, hstep⟩ := hbox φ hroot
  have hword := word_transport P φ σ hstep
  have hmul : ∀ p q : QC P, φ.toFun (p * q) = φ.toFun p * φ.toFun q := by
    intro p q
    obtain ⟨v, rfl⟩ := exists_word_box P q
    have heval := hword v 1
    rw [one_mul', hroot', one_mul'] at heval
    rw [hword v p, heval]
  refine ⟨⟨φ.toFun, φ.invFun, φ.left_inv, φ.right_inv, hmul, fun s => ?_⟩,
    fun _ => rfl⟩
  refine ⟨σ.act s, ?_⟩
  have h := hstep 1 s
  rwa [one_mul', hroot', one_mul'] at h

/-- **T1a.** Every census shape with `m ≥ 5` is subholomorphic. -/
theorem subholo_m_ge5 (P : Shape) (hm : 5 ≤ P.m) : subholoBlack P :=
  subholoBlack_of_box_step P (fun φ hroot => box_step_law P hm φ hroot)

/-- The signed-permutation classification of rooted automorphisms on
generators (the P7 feed). -/
theorem step_table_m_ge5 (P : Shape) (hm : 5 ≤ P.m) (φ : BlackAutC P)
    (hroot : φ.IsRooted) :
    ∃ σ : SignedPerm, ∀ s : Step,
      φ.toFun (evalStepC P s) = evalStepC P (σ.act s) := by
  have hroot' : φ.toFun 1 = 1 := hroot
  obtain ⟨σ, hstep⟩ := box_step_law P hm φ hroot'
  refine ⟨σ, fun s => ?_⟩
  have h := hstep 1 s
  rwa [one_mul', hroot', one_mul'] at h

/-! ### Subholomorphy for the FAT m = 3 shapes -/

/-- **Sharp `plane5` at m = 3**: the grid is wrap-free unless it is a
thin cylinder `e12 = 0 ∧ (e11 = 3 ∨ e22 = 3)` (G1 finding 3). -/
theorem plane5_of_m3_fat (P : Shape) (h3 : P.m = 3)
    (hfat : ¬(P.e12 = 0 ∧ (P.e11 = 3 ∨ P.e22 = 3))) : plane5 P := by
  intro d hmem hl1
  obtain ⟨a, b, hdi, hdj⟩ := (memN_gridOf_iff P d).mp hmem
  obtain ⟨k11, hk11⟩ := P.dvd11
  obtain ⟨k12, hk12⟩ := P.dvd12
  obtain ⟨k22, hk22⟩ := P.dvd22
  rw [h3] at hk11 hk12 hk22
  have hp11 := P.pos11
  have hp22 := P.pos22
  have h1222 := P.e12_lt
  -- 3 ∣ d.j (both e12, e22 are multiples of 3)
  have he12I : (3 : Int) ∣ (P.e12 : Int) := by
    have h := dvdI_e12 P; rw [h3] at h; exact_mod_cast h
  have he22I : (3 : Int) ∣ (P.e22 : Int) := by
    have h := dvdI_e22 P; rw [h3] at h; exact_mod_cast h
  have hdj3 : (3 : Int) ∣ d.j := by
    rw [hdj]
    exact Int.dvd_add (dvd_mul_left' he12I a) (dvd_mul_left' he22I b)
  rcases Decidable.em (a = 0) with ha0 | ha0
  · -- a = 0 ⟹ d.i = 0
    subst ha0
    have hi0 : d.i = 0 := by rw [hdi, Int.zero_mul]
    rcases Decidable.em (b = 0) with hb0 | hb0
    · subst hb0
      refine ⟨hi0, ?_⟩
      rw [hdj, Int.zero_mul, Int.zero_mul, Int.add_zero]
    · exfalso
      -- d.j = b·e22, natAbs = |b|·e22 ≤ 4, e22 = 3·k22 ⟹ e22 = 3
      have hdjb : d.j = b * (P.e22 : Int) := by rw [hdj, Int.zero_mul, Int.zero_add]
      have hbn : 1 ≤ b.natAbs := by
        rcases Decidable.em (b.natAbs = 0) with hz | hz
        · exact absurd (Int.natAbs_eq_zero.mp hz) hb0
        · omega
      have hjn : d.j.natAbs = b.natAbs * P.e22 := by
        rw [hdjb, Int.natAbs_mul, Int.natAbs_natCast]
      have hjle : d.j.natAbs ≤ 4 := by
        rw [hi0] at hl1; simpa using hl1
      have he22_3 : P.e22 = 3 := by
        have : b.natAbs * P.e22 ≤ 4 := by rw [← hjn]; exact hjle
        have h1e : 1 * P.e22 ≤ b.natAbs * P.e22 := Nat.mul_le_mul_right _ hbn
        omega
      have he12_0 : P.e12 = 0 := by omega
      exact hfat ⟨he12_0, Or.inr he22_3⟩
  · -- a ≠ 0 ⟹ e11 = 3, then d.j = 0, then e12 = 0
    exfalso
    have han : 1 ≤ a.natAbs := by
      rcases Decidable.em (a.natAbs = 0) with hz | hz
      · exact absurd (Int.natAbs_eq_zero.mp hz) ha0
      · omega
    have hin : d.i.natAbs = a.natAbs * P.e11 := by
      rw [hdi, Int.natAbs_mul, Int.natAbs_natCast]
    have hile : d.i.natAbs ≤ 4 := by omega
    have hh : a.natAbs * P.e11 ≤ 4 := by rw [← hin]; exact hile
    have h1e : 1 * P.e11 ≤ a.natAbs * P.e11 := Nat.mul_le_mul_right _ han
    have he11 : P.e11 = 3 := by omega
    have han1 : a.natAbs = 1 := by
      rw [he11] at hin
      omega
    have hji : d.j.natAbs ≤ 1 := by
      have : d.i.natAbs = 3 := by rw [hin, han1, he11]
      omega
    -- 3 ∣ d.j and |d.j| ≤ 1 ⟹ d.j = 0
    have hdj0 : d.j = 0 := by
      obtain ⟨c, hc⟩ := hdj3
      have : c = 0 := by
        rcases Decidable.em (c = 0) with h0 | h0
        · exact h0
        · exfalso
          have : 1 ≤ c.natAbs := by
            rcases Decidable.em (c.natAbs = 0) with hz | hz
            · exact absurd (Int.natAbs_eq_zero.mp hz) h0
            · omega
          have : d.j.natAbs = 3 * c.natAbs := by
            rw [hc, Int.natAbs_mul]; rfl
          omega
      rw [hc, this, Int.mul_zero]
    -- 0 = a·e12 + b·e22
    have hrel : a * (P.e12 : Int) + b * (P.e22 : Int) = 0 := by
      rw [← hdj, hdj0]
    rcases Decidable.em (b = 0) with hb0 | hb0
    · subst hb0
      have : a * (P.e12 : Int) = 0 := by
        have hr := hrel; rw [Int.zero_mul, Int.add_zero] at hr; exact hr
      have he12_0 : P.e12 = 0 := by
        rcases Int.mul_eq_zero.mp this with h | h
        · exact absurd h ha0
        · have : (P.e12 : Int) = 0 := h
          exact_mod_cast this
      exact hfat ⟨he12_0, Or.inl he11⟩
    · -- b ≠ 0: |a·e12| = e12 < e22 ≤ |b·e22| ⟹ sum ≠ 0
      have hbn : 1 ≤ b.natAbs := by
        rcases Decidable.em (b.natAbs = 0) with hz | hz
        · exact absurd (Int.natAbs_eq_zero.mp hz) hb0
        · omega
      have heq : a * (P.e12 : Int) = -(b * (P.e22 : Int)) := by
        have hr := hrel; omega
      have hn1 : (a * (P.e12 : Int)).natAbs = a.natAbs * P.e12 := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hn2 : (-(b * (P.e22 : Int))).natAbs = b.natAbs * P.e22 := by
        rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      have : a.natAbs * P.e12 = b.natAbs * P.e22 := by
        rw [← hn1, heq, hn2]
      rw [han1] at this
      have h1e : 1 * P.e22 ≤ b.natAbs * P.e22 := Nat.mul_le_mul_right _ hbn
      omega

end QC

end Census
