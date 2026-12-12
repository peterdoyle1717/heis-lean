import Census.XBClassify
import Census.NotSubholoM2

/-!
# Census.Order2 — untwisted swap-symmetric quotients are arc-transitive, at every central order

`Census.QC.arcTransitive_of_noTwist` (`Census/HalfTransitive.lean`) assumes `3 ≤ m`.  That is used only to
make the four generators distinct, so that a composite of two frame automorphisms can be read back as a
signed permutation (`frame_comp_lift`, `AutGS.toBlackAut`).  Composing the graph automorphisms themselves
needs no such thing.  At `m = 2` there is never a twist, so every swap-symmetric quotient there is
arc-transitive.
-/

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-- An `N`-fixing frame is a black-graph automorphism. -/
def frameAut (σ : SignedPerm) (hσ : FrameStable P σ) : BlackAutC P where
  toFun := frameF P σ
  invFun := frameF P (SignedPerm.inv σ)
  left_inv := frameF_invol hσ
  right_inv := frameF_invol' hσ
  map_black := by
    intro p q
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨σ.act s, by rw [frameF_mul σ hσ, frameF_step σ hσ]⟩
    · rintro ⟨s, hs⟩
      refine ⟨(SignedPerm.inv σ).act s, ?_⟩
      have h := congrArg (frameF P (SignedPerm.inv σ)) hs
      rwa [frameF_mul _ (frameStable_inv hσ), frameF_invol hσ, frameF_invol hσ,
        frameF_step _ (frameStable_inv hσ)] at h

theorem frameF_one (σ : SignedPerm) (hσ : FrameStable P σ) : frameF P σ 1 = 1 := by
  have h := frameF_mul σ hσ 1 1
  rw [one_mul'] at h
  apply left_cancel (frameF P σ 1)
  rw [mul_one']
  exact h.symm

/-- **Untwisted swap-symmetric quotients are arc-transitive**, for every central order. -/
theorem arcTransitive_of_noTwist_allOrders (hswap : HasAxisSwap P) (hnt : NoTwist P) :
    ArcTransitive P := by
  have hnb : FrameStable P SignedPerm.negBoth :=
    (frameStable_negBoth_iff_noTwist P).mpr hnt
  obtain ⟨τ, hτ, hτa⟩ := hswap
  -- every direction is the image of `a` under a root-fixing automorphism
  have reach : ∀ v : Step, ∃ α : BlackAutC P,
      α.toFun 1 = 1 ∧ α.toFun (evalStepC P .Ap) = evalStepC P v := by
    intro v
    have one_frame : ∀ (σ : SignedPerm) (hσ : FrameStable P σ), σ.act .Ap = v →
        ∃ α : BlackAutC P, α.toFun 1 = 1 ∧ α.toFun (evalStepC P .Ap) = evalStepC P v :=
      fun σ hσ h => ⟨frameAut σ hσ, frameF_one σ hσ, by
        show frameF P σ (evalStepC P .Ap) = _
        rw [frameF_step σ hσ, h]⟩
    have two_frames : SignedPerm.negBoth.act (τ.act .Ap) = v →
        ∃ α : BlackAutC P, α.toFun 1 = 1 ∧ α.toFun (evalStepC P .Ap) = evalStepC P v := by
      intro h
      refine ⟨{ toFun := fun x => frameF P .negBoth (frameF P τ x)
                invFun := fun x => (frameAut τ hτ).invFun ((frameAut .negBoth hnb).invFun x)
                left_inv := fun x => by
                  show (frameAut τ hτ).invFun ((frameAut .negBoth hnb).invFun
                    ((frameAut .negBoth hnb).toFun ((frameAut τ hτ).toFun x))) = x
                  rw [(frameAut .negBoth hnb).left_inv, (frameAut τ hτ).left_inv]
                right_inv := fun x => by
                  show (frameAut .negBoth hnb).toFun ((frameAut τ hτ).toFun
                    ((frameAut τ hτ).invFun ((frameAut .negBoth hnb).invFun x))) = x
                  rw [(frameAut τ hτ).right_inv, (frameAut .negBoth hnb).right_inv]
                map_black := fun p q => Iff.trans ((frameAut τ hτ).map_black p q)
                  ((frameAut .negBoth hnb).map_black _ _) }, ?_, ?_⟩
      · show frameF P .negBoth (frameF P τ 1) = 1
        rw [frameF_one τ hτ, frameF_one _ hnb]
      · show frameF P .negBoth (frameF P τ (evalStepC P .Ap)) = _
        rw [frameF_step τ hτ, frameF_step _ hnb, h]
    rcases hτa with h | h <;> cases v
    all_goals first
      | exact one_frame .id (fun w => by cases w; exact Iff.rfl) rfl
      | exact one_frame .negBoth hnb rfl
      | exact one_frame τ hτ h
      | exact two_frames (by rw [h]; rfl)
  intro p q r s hpq hrs
  obtain ⟨u, rfl⟩ := hpq
  obtain ⟨v, rfl⟩ := hrs
  obtain ⟨α, hα1, hα⟩ := reach u
  obtain ⟨β, hβ1, hβ⟩ := reach v
  have back1 : α.invFun 1 = 1 := by
    have := α.left_inv 1; rwa [hα1] at this
  have backu : α.invFun (evalStepC P u) = evalStepC P .Ap := by
    have := α.left_inv (evalStepC P .Ap); rwa [hα] at this
  let f : QC P → QC P := fun x => r * β.toFun (α.invFun (invC p * x))
  let g : QC P → QC P := fun x => p * α.toFun (β.invFun (invC r * x))
  have gf : ∀ x, g (f x) = x := fun x => by
    show p * α.toFun (β.invFun (invC r * (r * β.toFun (α.invFun (invC p * x))))) = x
    rw [← mul_assoc' (invC r), invC_mul, one_mul', β.left_inv, α.right_inv,
      ← mul_assoc', mul_invC, one_mul']
  have fg : ∀ x, f (g x) = x := fun x => by
    show r * β.toFun (α.invFun (invC p * (p * α.toFun (β.invFun (invC r * x))))) = x
    rw [← mul_assoc' (invC p), invC_mul, one_mul', α.left_inv, β.right_inv,
      ← mul_assoc', mul_invC, one_mul']
  have adj : ∀ x y, blackAdjC P x y ↔ blackAdjC P (f x) (f y) := fun x y => by
    refine Iff.trans ((leftMulAut (invC p)).map_black x y) ?_
    refine Iff.trans ?_ ((leftMulAut r).map_black _ _)
    refine Iff.trans ?_ (β.map_black _ _)
    have h := α.map_black (α.invFun (invC p * x)) (α.invFun (invC p * y))
    rw [α.right_inv, α.right_inv] at h
    exact h.symm
  refine ⟨⟨f, g, gf, fg, adj⟩, ?_, ?_⟩
  · show r * β.toFun (α.invFun (invC p * p)) = r
    rw [invC_mul, back1, hβ1, mul_one']
  · show r * β.toFun (α.invFun (invC p * (p * evalStepC P u))) = r * evalStepC P v
    rw [← mul_assoc', invC_mul, one_mul', backu, hβ]

/-- **Central order 2**: there is never a twist, so every swap-symmetric quotient is arc-transitive. -/
theorem arcTransitive_of_m_two (hm : P.m = 2) (hswap : HasAxisSwap P) : ArcTransitive P := by
  refine arcTransitive_of_noTwist_allOrders hswap ⟨?_, ?_⟩ <;>
    (rw [hm]; exact Int.dvd_mul_right _ _)

/-- The rhombic and rectangular families at central order 2. -/
theorem arcTransitive_of_isXB_m_two (hm : P.m = 2) (hXB : IsXB P) : ArcTransitive P :=
  arcTransitive_of_m_two hm (hasAxisSwap_of_isXB hXB)

/-- The order-8 quotient (`K₄,₄`), which is not subholomorphic, is arc-transitive. -/
theorem arcTransitive_P8 : ArcTransitive P8 :=
  arcTransitive_of_isXB_m_two rfl isXB_P8

end QC

end Census
