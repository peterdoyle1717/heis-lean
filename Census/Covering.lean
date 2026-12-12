import Census.TwistIso

namespace Census.QC

open Heisenberg

/-- Every neighbor of an image has exactly one neighboring lift. -/
theorem quotientMap_neighbor_unique (P R : Shape)
    (hN : ∀ h : H, memN P h → memN R h) (hm : 3 ≤ R.m)
    (p : QC P) (r : QC R) (hr : blackAdjC R (quotientMap P R hN p) r) :
    ∃ q, blackAdjC P p q ∧ quotientMap P R hN q = r ∧
      ∀ q', blackAdjC P p q' → quotientMap P R hN q' = r → q' = q := by
  obtain ⟨s,hs⟩ := hr
  refine ⟨p*evalStepC P s,⟨s,rfl⟩,?_,?_⟩
  · rw [quotientMap_mul,quotientMap_step]
    exact hs.symm
  · intro q' hq' he
    obtain ⟨t,rfl⟩ := hq'
    rw [quotientMap_mul,quotientMap_step,hs] at he
    have hts := evalStepC_injective R hm (left_cancel _ _ _ he)
    rw [hts]

/-- The actual fiber inside the complete, duplicate-free census enumeration. -/
def fiberList (P R : Shape) (hN : ∀ h : H, memN P h → memN R h)
    (q : QC R) : List (QC P) :=
  (allQC P).filter (fun p => decide (quotientMap P R hN p = q))

theorem mem_fiberList (P R : Shape) (hN : ∀ h : H, memN P h → memN R h)
    (q : QC R) (p : QC P) : p ∈ fiberList P R hN q ↔ quotientMap P R hN p = q := by
  simp [fiberList,mem_allQC]

theorem nodup_fiberList (P R : Shape) (hN : ∀ h : H, memN P h → memN R h)
    (q : QC R) : (fiberList P R hN q).Nodup :=
  (nodup_allQC P).filter _

theorem reduceC_eq_of_plane_central (P : Shape) {a b : H}
    (hi : a.i = b.i) (hj : a.j = b.j) (hk : (P.m : Int) ∣ a.k-b.k) :
    reduceC P a = reduceC P b := by
  have hn : memN P ⟨0,0,a.k-b.k⟩ := by
    refine ⟨0,0,?_,?_,?_⟩
    · simp
    · simp
    · simpa using hk
  have he : (⟨0,0,a.k-b.k⟩ : H)*b = a := by
    apply H.ext <;> simp only [H.mul_i,H.mul_j,H.mul_k,Int.zero_add,Int.zero_mul,Int.add_zero] <;> omega
  have hd := reduceC_left_coset P hn b
  rwa [he] at hd

/-- A lattice quotient that keeps the central period has central kernel. -/
theorem quotientMap_kernel_central (P R : Shape)
    (hN : ∀ h : H, memN P h → memN R h) (hm : R.m = P.m)
    {p : QC P} (hp : quotientMap P R hN p = 1) (q : QC P) : p*q = q*p := by
  obtain ⟨a,b,hi,hj,_⟩ := (quotientMap_kernel_iff P R hN p).mp hp
  have hip : (P.m : Int) ∣ (liftC p).i := by
    rw [hi,← hm]
    exact dvd_mul_left' (dvdI_e11 R) a
  have hjp : (P.m : Int) ∣ (liftC p).j := by
    rw [hj,← hm]
    exact Int.dvd_add (dvd_mul_left' (dvdI_e12 R) a) (dvd_mul_left' (dvdI_e22 R) b)
  change reduceC P (liftC p*liftC q) = reduceC P (liftC q*liftC p)
  apply reduceC_eq_of_plane_central
  · simp only [H.mul_i]; omega
  · simp only [H.mul_j]; omega
  · have hd := Int.dvd_sub (dvd_mul_right' hip (liftC q).j) (dvd_mul_left' hjp (liftC q).i)
    have he : (liftC p*liftC q).k-(liftC q*liftC p).k =
        (liftC p).i*(liftC q).j-(liftC q).i*(liftC p).j := by
      simp only [H.mul_k]; omega
    rwa [he]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem funnel_XB_fiber_two (q : QC funnelB) :
    (fiberList funnelX funnelB funnel_XB_inclusion q).length = 2 := by
  have hc : (allQC funnelB).all (fun q =>
      decide ((fiberList funnelX funnelB funnel_XB_inclusion q).length = 2)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) q (mem_allQC _ q))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem funnel_BB_fiber_two (q : QC funnelBouwer) :
    (fiberList funnelB funnelBouwer funnel_BB_inclusion q).length = 2 := by
  have hc : (allQC funnelBouwer).all (fun q =>
      decide ((fiberList funnelB funnelBouwer funnel_BB_inclusion q).length = 2)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) q (mem_allQC _ q))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem funnel_BX_fiber_two (q : QC funnelHolt) :
    (fiberList funnelBouwer funnelHolt funnel_BX_inclusion q).length = 2 := by
  have hc : (allQC funnelHolt).all (fun q =>
      decide ((fiberList funnelBouwer funnelHolt funnel_BX_inclusion q).length = 2)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) q (mem_allQC _ q))

theorem funnel_kernels_central :
    (∀ p : QC funnelX, funnelXB p = 1 → ∀ q, p*q=q*p) ∧
    (∀ p : QC funnelB, funnelBB p = 1 → ∀ q, p*q=q*p) ∧
    (∀ p : QC funnelBouwer, funnelBX p = 1 → ∀ q, p*q=q*p) := by
  exact ⟨fun _ hp q => quotientMap_kernel_central funnelX funnelB funnel_XB_inclusion rfl hp q,
    fun _ hp q => quotientMap_kernel_central funnelB funnelBouwer funnel_BB_inclusion rfl hp q,
    fun _ hp q => quotientMap_kernel_central funnelBouwer funnelHolt funnel_BX_inclusion rfl hp q⟩

end Census.QC
