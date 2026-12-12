/-
# Census.SubholoM3 — subholomorphy for the FAT m = 3 shapes (M3-5a)

The first m = 3 instantiation of the generic glue (consult
`20260612-m3-glue-g1v2-*`): the m = 3 red layer (`fiber_pres_m3`,
Census.M3Red) inhabits `FiberPres`, and for every NON-thin m = 3
shape the grid is wrap-free (`plane5_of_m3_fat`), so `subholo_of`'s
three hypotheses are met and `subholo_m3_fat` follows.  The thin
cylinders `e12 = 0 ∧ (e11 = 3 ∨ e22 = 3)` are deferred to M3-4
(their grids are unskewed `C_m □ C_n` product tori).  Cert-free
beyond the m = 3 red-layer certs inherited through `fiber_pres_m3`.
-/

import Census.Subholo
import Census.DescentGen
import Census.M3Red
import Census.M3Torus

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-- The m = 3 red layer inhabits `FiberPres` (via `fiber_pres_m3`). -/
theorem fiberPres_of_m3 (P : Shape) (h3 : P.m = 3) (φ : BlackAutC P) :
    FiberPres P φ := fun p k => fiber_pres_m3 P h3 φ p k

/-- **T1b (fat shapes).** Every NON-thin census shape with `m = 3` is
subholomorphic.  Thin = `e12 = 0 ∧ (e11 = 3 ∨ e22 = 3)` (the
unskewed product-torus cylinders, M3-4). -/
theorem subholo_m3_fat (P : Shape) (h3 : P.m = 3)
    (hfat : ¬(P.e12 = 0 ∧ (P.e11 = 3 ∨ P.e22 = 3))) : subholoBlack P := by
  have h5 := plane5_of_m3_fat P h3 hfat
  have h11 : 3 ≤ P.e11 := by
    have := P.pos11; obtain ⟨k, hk⟩ := P.dvd11; rw [h3] at hk; omega
  have h22 : 3 ≤ P.e22 := by
    have := P.pos22; obtain ⟨k, hk⟩ := P.dvd22; rw [h3] at hk; omega
  refine subholoBlack_of_box_step P (fun φ hroot => ?_)
  exact box_step_law_of P φ hroot
    (fun ψ _ => fiberPres_of_m3 P h3 ψ)
    (fun F hF => gridStepLaw_of_plane5 P h5 F hF)
    (fun s t h => grid_step_injective_small P h11 h22 h)

/-- Signed-permutation classification on generators for fat m = 3
(the P7 feed). -/
theorem step_table_m3_fat (P : Shape) (h3 : P.m = 3)
    (hfat : ¬(P.e12 = 0 ∧ (P.e11 = 3 ∨ P.e22 = 3)))
    (φ : BlackAutC P) (hroot : φ.IsRooted) :
    ∃ σ : SignedPerm, ∀ s : Step,
      φ.toFun (evalStepC P s) = evalStepC P (σ.act s) := by
  have h5 := plane5_of_m3_fat P h3 hfat
  have h11 : 3 ≤ P.e11 := by
    have := P.pos11; obtain ⟨k, hk⟩ := P.dvd11; rw [h3] at hk; omega
  have h22 : 3 ≤ P.e22 := by
    have := P.pos22; obtain ⟨k, hk⟩ := P.dvd22; rw [h3] at hk; omega
  have hroot' : φ.toFun 1 = 1 := hroot
  obtain ⟨σ, hstep⟩ := box_step_law_of P φ hroot'
    (fun ψ _ => fiberPres_of_m3 P h3 ψ)
    (fun F hF => gridStepLaw_of_plane5 P h5 F hF)
    (fun s t h => grid_step_injective_small P h11 h22 h)
  refine ⟨σ, fun s => ?_⟩
  have h := hstep 1 s
  rwa [one_mul', hroot', one_mul'] at h

/-- **T1b (thin cylinders).** Every thin census shape with `m = 3` —
the unskewed product tori `e12 = 0 ∧ (e11 = 3 ∨ e22 = 3)` — is
subholomorphic.  Same glue as the fat case but with `thin_gridStepLaw`
(the C₃-short-axis-aware grid step law, Census.M3Torus) in place of
`gridStepLaw_of_plane5`.  The `h11/h22` period dichotomies
(`e = 3 ∨ 6 ≤ e`) hold for any `m = 3` shape (`3 ∣ e ∧ 0 < e`). -/
theorem subholo_m3_thin (P : Shape) (h3 : P.m = 3)
    (hthin : P.e12 = 0 ∧ (P.e11 = 3 ∨ P.e22 = 3)) : subholoBlack P := by
  obtain ⟨he12, _⟩ := hthin
  have h11 : P.e11 = 3 ∨ 6 ≤ P.e11 := by
    have := P.pos11; obtain ⟨k, hk⟩ := P.dvd11; rw [h3] at hk; omega
  have h22 : P.e22 = 3 ∨ 6 ≤ P.e22 := by
    have := P.pos22; obtain ⟨k, hk⟩ := P.dvd22; rw [h3] at hk; omega
  have h11a : 3 ≤ P.e11 := by rcases h11 with h | h <;> omega
  have h22a : 3 ≤ P.e22 := by rcases h22 with h | h <;> omega
  refine subholoBlack_of_box_step P (fun φ hroot => ?_)
  exact box_step_law_of P φ hroot
    (fun ψ _ => fiberPres_of_m3 P h3 ψ)
    (fun F hF => thin_gridStepLaw P he12 h11 h22 F hF)
    (fun s t h => grid_step_injective_small P h11a h22a h)

/-- **T1b.** Every census shape with `m = 3` is subholomorphic —
dispatching on thin (`subholo_m3_thin`) vs fat (`subholo_m3_fat`). -/
theorem subholo_m3 (P : Shape) (h3 : P.m = 3) : subholoBlack P := by
  by_cases hthin : P.e12 = 0 ∧ (P.e11 = 3 ∨ P.e22 = 3)
  · exact subholo_m3_thin P h3 hthin
  · exact subholo_m3_fat P h3 hthin

end QC

end Census
