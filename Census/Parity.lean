import Census.QuotientMap
import Census.Cardinality

namespace Census.QC

open Heisenberg

/-- Membership of both HNF rows and the central period implies inclusion. -/
theorem memN_mono_of_rows (P R : Shape) (hm : R.m ∣ P.m)
    (h1 : memN R ⟨P.e11, P.e12, P.t1⟩)
    (h2 : memN R ⟨0, P.e22, P.t2⟩) :
    ∀ h : H, memN P h → memN R h := by
  obtain ⟨u, v, hi1, hj1, ht1⟩ := h1
  obtain ⟨w, z, hi2, hj2, ht2⟩ := h2
  intro h hh
  obtain ⟨a, b, hi, hj, ht⟩ := hh
  refine ⟨a*u+b*w, a*v+b*z, ?_, ?_, ?_⟩
  · change (P.e11 : Int) = u * (R.e11 : Int) at hi1
    change (0 : Int) = w * (R.e11 : Int) at hi2
    rw [hi, Int.add_mul, Int.mul_assoc, Int.mul_assoc, ← hi1, ← hi2,
      Int.mul_zero, Int.add_zero]
  · change (P.e12 : Int) = u * (R.e12 : Int) + v * (R.e22 : Int) at hj1
    change (P.e22 : Int) = w * (R.e12 : Int) + z * (R.e22 : Int) at hj2
    rw [hj, hj1, hj2]
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    omega
  · have hmI : (R.m : Int) ∣ (P.m : Int) := by exact_mod_cast hm
    have hd := Int.dvd_add (Int.dvd_add (Int.dvd_trans hmI ht)
      (dvd_mul_left' ht1 a)) (dvd_mul_left' ht2 b)
    have heq : h.k - ((a*u+b*w)*(R.t1 : Int)+(a*v+b*z)*(R.t2 : Int)) =
        (h.k-(a*(P.t1 : Int)+b*(P.t2 : Int))) +
        a*((P.t1 : Int)-(u*(R.t1 : Int)+v*(R.t2 : Int))) +
        b*((P.t2 : Int)-(w*(R.t1 : Int)+z*(R.t2 : Int))) := by
      simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_assoc]
      omega
    rw [heq]
    exact hd

theorem pole_inclusion_iff (c i j : Nat) (hc : 0 < c) :
    (∀ h : H, memN (BShape c 0 j hc) h → memN (XShape c i hc) h) ↔
      (c : Int) ∣ ((j : Int) + 2*(i : Int)) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  let tx := ((intToFinP c (-(i : Int))).val : Int)
  let ty := ((intToFinP c (i : Int)).val : Int)
  let tb := ((intToFinP c (-(j : Int))).val : Int)
  have hx : (c : Int) ∣ tx + (i : Int) := by
    simpa only [Int.sub_neg] using intToFinP_dvd_sub c (-(i : Int))
  have hy : (c : Int) ∣ ty - (i : Int) := intToFinP_dvd_sub c (i : Int)
  have hb : (c : Int) ∣ tb + (j : Int) := by
    simpa only [Int.sub_neg] using intToFinP_dvd_sub c (-(j : Int))
  have hzero : ((intToFinP c 0).val : Int) = 0 := by
    rw [intToFinP_val_int]
    exact Int.zero_emod _
  constructor
  · intro hN
    have hs : memN (BShape c 0 j hc) ⟨0, 2*c, tb⟩ := by
      refine ⟨0, 1, ?_, ?_, ?_⟩ <;> simp [BShape, tb]
    obtain ⟨a, b, ha, hb', ht⟩ := hN _ hs
    change (0 : Int) = a*(c : Int) at ha
    have hci : (0 : Int) < c := by exact_mod_cast hc
    have ha0 : a = 0 := (Int.mul_eq_zero.mp ha.symm).resolve_right (by omega)
    change 2*(c : Int) = a*0+b*(c : Int) at hb'
    rw [ha0] at hb'
    have hb2 : b = 2 := by
      have he : (b-2)*(c : Int) = 0 := by rw [Int.sub_mul]; omega
      exact (Int.mul_eq_zero.mp he).resolve_right (by omega) |> fun h => by omega
    change (c : Int) ∣ tb - (a*tx+b*ty) at ht
    rw [ha0, hb2, Int.zero_mul, Int.zero_add] at ht
    have hd := Int.dvd_sub hb (Int.dvd_add ht (dvd_mul_left' hy 2))
    have he : (tb+(j : Int))-((tb-2*ty)+2*(ty-(i : Int))) = (j : Int)+2*(i : Int) := by
      rw [Int.mul_sub]; omega
    rwa [he] at hd
  · intro hji
    apply memN_mono_of_rows _ _ (Nat.dvd_refl c)
    · refine ⟨1, 1, ?_, ?_, ?_⟩
      · simp [BShape, XShape]
      · simp [BShape, XShape]
      · change (c : Int) ∣ ((intToFinP c 0).val : Int) - (1*tx+1*ty)
        rw [hzero, Int.one_mul, Int.one_mul]
        have hd := Int.dvd_neg.mpr (Int.dvd_add hx hy)
        have he : -((tx+(i : Int))+(ty-(i : Int))) = 0-(tx+ty) := by omega
        rwa [he] at hd
    · refine ⟨0, 2, ?_, ?_, ?_⟩
      · simp [XShape]
      · simp [BShape, XShape]
      · change (c : Int) ∣ ((intToFinP c (0-(j : Int))).val : Int) - (0*tx+2*ty)
        rw [Int.zero_sub]
        change (c : Int) ∣ tb - (0*tx+2*ty)
        rw [Int.zero_mul, Int.zero_add]
        have hd := Int.dvd_sub (Int.dvd_sub hb hji) (dvd_mul_left' hy 2)
        have he : ((tb+(j : Int))-((j : Int)+2*(i : Int)))-2*(ty-(i : Int)) = tb-2*ty := by
          rw [Int.mul_sub]; omega
        rwa [he] at hd

def poleMap (c i j : Nat) (hc : 0 < c)
    (hji : (c : Int) ∣ ((j : Int)+2*(i : Int))) :
    QC (BShape c 0 j hc) → QC (XShape c i hc) :=
  quotientMap _ _ ((pole_inclusion_iff c i j hc).mpr hji)

theorem poleMap_mul (c i j : Nat) (hc : 0 < c) (hji)
    (p q : QC (BShape c 0 j hc)) :
    poleMap c i j hc hji (p*q) = poleMap c i j hc hji p * poleMap c i j hc hji q :=
  quotientMap_mul _ _ _ p q

theorem poleMap_surjective (c i j : Nat) (hc : 0 < c) (hji) :
    ∀ q, ∃ p, poleMap c i j hc hji p = q := quotientMap_surjective _ _ _

theorem poleMap_adj (c i j : Nat) (hc : 0 < c) (hji)
    {p q : QC (BShape c 0 j hc)} (h : blackAdjC _ p q) :
    blackAdjC _ (poleMap c i j hc hji p) (poleMap c i j hc hji q) :=
  quotientMap_adj _ _ _ h

theorem default_pole_inclusion_iff (c : Nat) (hc : 0 < c) :
    (∀ h : H, memN (BShape c 0 1 hc) h → memN (XShape c 1 hc) h) ↔
      c ∣ 3 := by
  rw [pole_inclusion_iff]
  exact Int.natCast_dvd_natCast

theorem default_pole_unique (c : Nat) (hc : 3 ≤ c) :
    (∀ h : H, memN (BShape c 0 1 (by omega)) h →
      memN (XShape c 1 (by omega)) h) ↔ c = 3 := by
  rw [default_pole_inclusion_iff]
  constructor
  · intro hd
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  · intro h; rw [h]; exact Nat.dvd_refl 3

abbrev funnelX : Shape := XShapeGen 3 3 1 2 0 1 (by decide) (by decide) (by decide)
abbrev funnelB : Shape := BShapeGen 3 2 1 1 0 0 1 (by decide) (by decide) (by decide) (by decide)
abbrev funnelBouwer : Shape := BShape 3 0 1 (by decide)
abbrev funnelHolt : Shape := XShape 3 1 (by decide)

theorem funnel_XB_inclusion : ∀ h, memN funnelX h → memN funnelB h := by
  apply memN_mono_of_rows _ _ (by decide)
  · apply memN_of_reduceC_eq_one; decide
  · apply memN_of_reduceC_eq_one; decide

theorem funnel_BB_inclusion : ∀ h, memN funnelB h → memN funnelBouwer h := by
  apply memN_mono_of_rows _ _ (by decide)
  · apply memN_of_reduceC_eq_one; decide
  · apply memN_of_reduceC_eq_one; decide

theorem funnel_BX_inclusion : ∀ h, memN funnelBouwer h → memN funnelHolt h :=
  (pole_inclusion_iff 3 1 1 (by decide)).mpr (by decide)

def funnelXB : QC funnelX → QC funnelB := quotientMap _ _ funnel_XB_inclusion
def funnelBB : QC funnelB → QC funnelBouwer := quotientMap _ _ funnel_BB_inclusion
def funnelBX : QC funnelBouwer → QC funnelHolt := quotientMap _ _ funnel_BX_inclusion

theorem funnel_surjective :
    (∀ q, ∃ p, funnelXB p = q) ∧ (∀ q, ∃ p, funnelBB p = q) ∧
    (∀ q, ∃ p, funnelBX p = q) :=
  ⟨quotientMap_surjective _ _ _, quotientMap_surjective _ _ _, quotientMap_surjective _ _ _⟩

theorem funnel_multiplicative :
    (∀ p q, funnelXB (p*q) = funnelXB p * funnelXB q) ∧
    (∀ p q, funnelBB (p*q) = funnelBB p * funnelBB q) ∧
    (∀ p q, funnelBX (p*q) = funnelBX p * funnelBX q) :=
  ⟨quotientMap_mul _ _ _, quotientMap_mul _ _ _, quotientMap_mul _ _ _⟩

theorem funnel_orders : (allQC funnelX).length = 216 ∧
    (allQC funnelB).length = 108 ∧ (allQC funnelBouwer).length = 54 ∧
    (allQC funnelHolt).length = 27 := by
  simp only [length_allQC]
  decide

/-- The two V-plane legs and hypotenuse satisfy the polynomial identity. -/
theorem vplane_identity (r s : Int) :
    (r*r-s*s)*(r*r-s*s)+(2*r*s)*(2*r*s) = (r*r+s*s)*(r*r+s*s) := by
  have ht : (2*r*s)*(2*r*s) =
      (r*r)*(s*s)+(r*r)*(s*s)+(r*r)*(s*s)+(r*r)*(s*s) := by
    calc
      _ = (2*2)*((r*r)*(s*s)) := by ac_rfl
      _ = _ := by omega
  rw [ht]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  rw [Int.mul_comm (s*s) (r*r)]
  omega

end Census.QC
