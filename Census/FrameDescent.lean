/-
# Census.FrameDescent — descent of frame automorphisms to QC P (P7c headline, packet 2)

Codex-architected (`20260613-p7c-headline-arch-*`, session 019ec257),
packet 2 of the sequence. Descends an `N`-fixing frame `σ` to a group
automorphism `frameC σ (hσ : FrameStable P σ) : AutGS P` — the mirror
of `iotaC`, with the inverse frame `SignedPerm.inv σ` supplying the
inverse map. Cert-free.
-/

import Census.Frame

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### Inverse frame -/

/-- The inverse signed permutation (the order-8 frame group). -/
def SignedPerm.inv : SignedPerm → SignedPerm
  | .id => .id
  | .negI => .negI
  | .negJ => .negJ
  | .negBoth => .negBoth
  | .swap => .swap
  | .swapNegI => .swapNegJ
  | .swapNegJ => .swapNegI
  | .swapNegBoth => .swapNegBoth

/-- `frameH σ` commutes with inversion (it is a homomorphism). -/
theorem frameH_invH (σ : SignedPerm) (v : H) :
    frameH σ v⁻¹ = (frameH σ v)⁻¹ := by
  have hc : v.i * v.j = v.j * v.i := Int.mul_comm _ _
  cases σ <;>
    (apply H.ext <;>
      simp only [frameH, H.inv_i, H.inv_j, H.inv_k, Int.neg_mul, Int.mul_neg,
        Int.neg_neg, Int.sub_eq_add_neg] <;> omega)

/-- The inverse frame undoes `σ`. -/
theorem frameH_inv_apply (σ : SignedPerm) (v : H) :
    frameH (SignedPerm.inv σ) (frameH σ v) = v := by
  have hc : v.i * v.j = v.j * v.i := Int.mul_comm _ _
  cases σ <;>
    (apply H.ext <;>
      simp only [frameH, SignedPerm.inv, Int.neg_mul, Int.mul_neg, Int.neg_neg,
        Int.sub_eq_add_neg] <;> omega)

/-- `σ` undoes the inverse frame. -/
theorem frameH_apply_inv (σ : SignedPerm) (v : H) :
    frameH σ (frameH (SignedPerm.inv σ) v) = v := by
  have hc : v.i * v.j = v.j * v.i := Int.mul_comm _ _
  cases σ <;>
    (apply H.ext <;>
      simp only [frameH, SignedPerm.inv, Int.neg_mul, Int.mul_neg, Int.neg_neg,
        Int.sub_eq_add_neg] <;> omega)

/-- Lattice stability transfers to the inverse frame. -/
theorem frameStable_inv {σ : SignedPerm} (hσ : FrameStable P σ) :
    FrameStable P (SignedPerm.inv σ) := by
  intro v
  rw [hσ (frameH (SignedPerm.inv σ) v), frameH_apply_inv]

/-! ### Quotient descent -/

/-- The frame descent congruence (mirror of `reduceC_iotaH_congr`). -/
theorem reduceC_frameH_congr (σ : SignedPerm) (hσ : FrameStable P σ)
    {x y : H} (hxy : memN P (x * y⁻¹)) :
    reduceC P (frameH σ x) = reduceC P (frameH σ y) := by
  have hn : memN P (frameH σ (x * y⁻¹)) := (hσ _).mp hxy
  rw [frameH_mul, frameH_invH] at hn
  have key := reduceC_left_coset P hn (frameH σ y)
  rw [H.mul_assoc', H.inv_mul_self', H.mul_one'] at key
  exact key

/-- The underlying quotient map of a descended frame. -/
def frameF (P : Shape) (σ : SignedPerm) (q : QC P) : QC P :=
  reduceC P (frameH σ (liftC q))

theorem frameF_lift_reduce (σ : SignedPerm) (hσ : FrameStable P σ) (x : H) :
    reduceC P (frameH σ (liftC (reduceC P x))) = reduceC P (frameH σ x) := by
  apply reduceC_frameH_congr σ hσ
  apply memN_of_reduceC_eq
  rw [reduceC_liftC]

theorem frameF_invol {σ : SignedPerm} (hσ : FrameStable P σ) (q : QC P) :
    frameF P (SignedPerm.inv σ) (frameF P σ q) = q := by
  show reduceC P (frameH (SignedPerm.inv σ)
      (liftC (reduceC P (frameH σ (liftC q))))) = q
  rw [frameF_lift_reduce (SignedPerm.inv σ) (frameStable_inv hσ),
    frameH_inv_apply, reduceC_liftC]

theorem frameF_invol' {σ : SignedPerm} (hσ : FrameStable P σ) (q : QC P) :
    frameF P σ (frameF P (SignedPerm.inv σ) q) = q := by
  show reduceC P (frameH σ
      (liftC (reduceC P (frameH (SignedPerm.inv σ) (liftC q))))) = q
  rw [frameF_lift_reduce σ hσ, frameH_apply_inv, reduceC_liftC]

theorem frameF_mul (σ : SignedPerm) (hσ : FrameStable P σ) (p q : QC P) :
    frameF P σ (p * q) = frameF P σ p * frameF P σ q := by
  show reduceC P (frameH σ (liftC (p * q)))
      = reduceC P (frameH σ (liftC p)) * reduceC P (frameH σ (liftC q))
  rw [← reduceC_mul, ← frameH_mul]
  apply reduceC_frameH_congr σ hσ
  apply memN_of_reduceC_eq
  rw [reduceC_liftC, reduceC_mul, reduceC_liftC, reduceC_liftC]

theorem frameF_step (σ : SignedPerm) (hσ : FrameStable P σ) (s : Step) :
    frameF P σ (evalStepC P s) = evalStepC P (σ.act s) := by
  show reduceC P (frameH σ (liftC (reduceC P (evalStepH s))))
      = reduceC P (evalStepH (σ.act s))
  rw [frameF_lift_reduce σ hσ, frameH_evalStepH]

/-- **The descended frame automorphism.** An `N`-fixing frame `σ`
descends to an `S`-preserving group automorphism of `QC P`. -/
def frameC (P : Shape) (σ : SignedPerm) (hσ : FrameStable P σ) : AutGS P where
  toFun := frameF P σ
  invFun := frameF P (SignedPerm.inv σ)
  left_inv := frameF_invol hσ
  right_inv := frameF_invol' hσ
  map_mul := frameF_mul σ hσ
  maps_S := fun s => ⟨σ.act s, frameF_step σ hσ s⟩

@[simp] theorem frameC_toFun (σ : SignedPerm) (hσ : FrameStable P σ) (q : QC P) :
    (frameC P σ hσ).toFun q = reduceC P (frameH σ (liftC q)) := rfl

theorem frameC_step (σ : SignedPerm) (hσ : FrameStable P σ) (s : Step) :
    (frameC P σ hσ).toFun (evalStepC P s) = evalStepC P (σ.act s) :=
  frameF_step σ hσ s

end QC

end Census
