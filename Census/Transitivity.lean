/-
# Census.Transitivity — the no-twist / arc-reversal characterization (P7c headline)

Codex-architected (`20260613-transitivity-arch-*`, session 019ec27d),
the composition-free heart of the half-arc-transitivity conclusions:

- `noTwist_iff_iotaStable` — the precise no-twist condition: the
  antipodal frame fixes `N` iff `m ∣ 2t1 ∧ m ∣ 2t2` (for odd `m`:
  `t1 = t2 = 0`).
- `frameStable_negBoth_iff_noTwist` — the `negBoth` frame fixes `N` iff
  no twist.
- `hasArcReversingFrame_of_noTwist` — no twist ⟹ an `N`-fixing frame
  reverses the `a`-arc.
- `arcTransitive_imp_hasArcReversingFrame` — if the graph is
  arc-transitive then such a frame exists (subholomorphy + the lift).

The full `ArcTransitive`/`EdgeTransitive` conclusions additionally need
frame-group composition (direction transitivity); deferred. Cert-free.
-/

import Census.FrameLift

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### The precise no-twist condition -/

/-- **No twist ⟺ the antipodal descends.** `NoTwist P` (`m ∣ 2t1 ∧
m ∣ 2t2`) holds iff `ι` fixes the lattice `N`. -/
theorem noTwist_iff_iotaStable (P : Shape) : NoTwist P ↔ IotaStable P := by
  constructor
  · intro hnt
    have hfwd : ∀ w : H, memN P w → memN P (iotaH w) := by
      rintro w ⟨a, b, hi, hj, hk⟩
      refine ⟨-a, -b, ?_, ?_, ?_⟩
      · show -w.i = -a * (P.e11 : Int); rw [hi, Int.neg_mul]
      · show -w.j = -a * (P.e12 : Int) + -b * (P.e22 : Int)
        rw [hj, Int.neg_mul, Int.neg_mul]; omega
      · show (P.m : Int) ∣ (w.k - (-a * (P.t1 : Int) + -b * (P.t2 : Int)))
        rw [Int.neg_mul, Int.neg_mul]
        have hlin : w.k - (-(a * (P.t1 : Int)) + -(b * (P.t2 : Int)))
            = (w.k - (a * (P.t1 : Int) + b * (P.t2 : Int)))
              + (a * (2 * (P.t1 : Int)) + b * (2 * (P.t2 : Int))) := by
          have e1 : a * (2 * (P.t1 : Int)) = 2 * (a * (P.t1 : Int)) := by
            rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
          have e2 : b * (2 * (P.t2 : Int)) = 2 * (b * (P.t2 : Int)) := by
            rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc]
          rw [e1, e2]; omega
        rw [hlin]
        exact Int.dvd_add hk
          (Int.dvd_add (dvd_mul_left' hnt.1 a) (dvd_mul_left' hnt.2 b))
    intro v
    refine ⟨hfwd v, ?_⟩
    intro hvι; have := hfwd _ hvι; rwa [iotaH_involutive] at this
  · intro hι
    refine ⟨?_, ?_⟩
    · have hv : memN P (⟨(P.e11 : Int), (P.e12 : Int), (P.t1 : Int)⟩ : H) :=
        ⟨1, 0, by simp, by simp, by simp⟩
      obtain ⟨a, b, hi, hj, hk⟩ := (hι _).mp hv
      have hi' : -(P.e11 : Int) = a * (P.e11 : Int) := hi
      have hj' : -(P.e12 : Int) = a * (P.e12 : Int) + b * (P.e22 : Int) := hj
      have hk' : (P.m : Int) ∣ ((P.t1 : Int) - (a * (P.t1 : Int) + b * (P.t2 : Int))) := hk
      have ha : a = -1 := by
        have hz : (a + 1) * (P.e11 : Int) = 0 := by
          rw [Int.add_mul, Int.one_mul]; omega
        rcases Int.mul_eq_zero.mp hz with h | h
        · omega
        · exact absurd h (ne11I P)
      have hb : b = 0 := by
        have hz : b * (P.e22 : Int) = 0 := by rw [ha] at hj'; omega
        rcases Int.mul_eq_zero.mp hz with h | h
        · exact h
        · exact absurd h (ne22I P)
      have hfin : (P.t1 : Int) - (a * (P.t1 : Int) + b * (P.t2 : Int))
          = 2 * (P.t1 : Int) := by rw [ha, hb]; omega
      rw [hfin] at hk'; exact hk'
    · have hv : memN P (⟨0, (P.e22 : Int), (P.t2 : Int)⟩ : H) :=
        ⟨0, 1, by simp, by simp, by simp⟩
      obtain ⟨a, b, hi, hj, hk⟩ := (hι _).mp hv
      have hi' : -(0 : Int) = a * (P.e11 : Int) := hi
      have hj' : -(P.e22 : Int) = a * (P.e12 : Int) + b * (P.e22 : Int) := hj
      have hk' : (P.m : Int) ∣ ((P.t2 : Int) - (a * (P.t1 : Int) + b * (P.t2 : Int))) := hk
      have ha : a = 0 := by
        have hz : a * (P.e11 : Int) = 0 := by omega
        rcases Int.mul_eq_zero.mp hz with h | h
        · exact h
        · exact absurd h (ne11I P)
      have hb : b = -1 := by
        have hz : (b + 1) * (P.e22 : Int) = 0 := by
          rw [ha] at hj'; rw [Int.add_mul, Int.one_mul]; omega
        rcases Int.mul_eq_zero.mp hz with h | h
        · omega
        · exact absurd h (ne22I P)
      have hfin : (P.t2 : Int) - (a * (P.t1 : Int) + b * (P.t2 : Int))
          = 2 * (P.t2 : Int) := by rw [ha, hb]; omega
      rw [hfin] at hk'; exact hk'

/-- The `negBoth` frame fixes `N` iff there is no twist. -/
theorem frameStable_negBoth_iff_noTwist (P : Shape) :
    FrameStable P SignedPerm.negBoth ↔ NoTwist P := by
  rw [noTwist_iff_iotaStable]
  constructor
  · intro h v; rw [← frameH_negBoth_eq_iotaH]; exact h v
  · intro h v; rw [frameH_negBoth_eq_iotaH]; exact h v

/-! ### The arc-reversal characterization -/

/-- No twist ⟹ an `N`-fixing frame reverses the `a`-arc. -/
theorem hasArcReversingFrame_of_noTwist (hnt : NoTwist P) :
    HasArcReversingFrame P :=
  ⟨SignedPerm.negBoth, (frameStable_negBoth_iff_noTwist P).mpr hnt, rfl⟩

/-- **Arc-transitive ⟹ an `N`-fixing frame reverses an arc** (the
forward heart: subholomorphy + the lift). -/
theorem arcTransitive_imp_hasArcReversingFrame (hm : 3 ≤ P.m)
    (hsub : subholoBlack P) (harc : ArcTransitive P) :
    HasArcReversingFrame P := by
  obtain ⟨φ, h1, h2⟩ := harc 1 (evalStepC P Step.Ap) 1 (evalStepC P Step.Am)
    ⟨Step.Ap, (one_mul' _).symm⟩ ⟨Step.Am, (one_mul' _).symm⟩
  obtain ⟨ψ, hψ⟩ := hsub φ h1
  refine ⟨autGS_frame_sigma hm ψ,
    autGS_frame_stable ψ _ (autGS_frame_sigma_step hm ψ), ?_⟩
  apply evalStepC_injective P hm
  calc evalStepC P ((autGS_frame_sigma hm ψ).act Step.Ap)
      = ψ.toFun (evalStepC P Step.Ap) := (autGS_frame_sigma_step hm ψ _).symm
    _ = φ.toFun (evalStepC P Step.Ap) := (hψ _).symm
    _ = evalStepC P Step.Am := h2

end QC

end Census
