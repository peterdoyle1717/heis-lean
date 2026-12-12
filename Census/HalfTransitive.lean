/-
# Census.HalfTransitive — the half-arc-transitivity conclusions (P7c headline)

Codex-architected (`20260613-dirtrans-arch-*`, session 019ec2b2): the
last mile. Frame-group direction transitivity (composition via the
AutGS layer + FrameLift — no `SignedPerm.comp`/`frameH_comp` needed),
the graph-automorphism builder `arc_aut`, and the conclusions:

- `edgeTransitive_of_axisSwap` / `halfTransitive_of_no_arc_reversing_frame`
  — **half-arc-transitive** (vertex + edge transitive, not arc).
- `arcTransitive_of_noTwist` — **arc-transitive when there's no twist**.

Cert-free. The family hypotheses `HasAxisSwap` / `¬HasArcReversingFrame`
are the inputs (per family).
-/

import Census.Transitivity

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### Frame composition (via the AutGS layer) -/

theorem frameStable_id (P : Shape) : FrameStable P SignedPerm.id := by
  intro v; rfl

/-- Compose two `N`-fixing frames: the result is an `N`-fixing frame
acting as the composite on generators. Built from `AutGS.comp` + the
lift, so no `SignedPerm.comp` is needed. -/
theorem frame_comp_lift (hm : 3 ≤ P.m) {σ τ : SignedPerm}
    (hσ : FrameStable P σ) (hτ : FrameStable P τ) :
    ∃ ρ, FrameStable P ρ ∧ ∀ s, ρ.act s = σ.act (τ.act s) := by
  let F := AutGS.comp (frameC P σ hσ) (frameC P τ hτ)
  refine ⟨autGS_frame_sigma hm F,
    autGS_frame_stable F _ (autGS_frame_sigma_step hm F), ?_⟩
  intro s
  apply evalStepC_injective P hm
  calc evalStepC P ((autGS_frame_sigma hm F).act s)
      = F.toFun (evalStepC P s) := (autGS_frame_sigma_step hm F s).symm
    _ = (frameC P σ hσ).toFun ((frameC P τ hτ).toFun (evalStepC P s)) := rfl
    _ = evalStepC P (σ.act (τ.act s)) := by rw [frameC_step, frameC_step]

/-- A frame with a prescribed composite action is `N`-fixing. -/
theorem frameStable_comp_as (hm : 3 ≤ P.m) {σ τ ρ : SignedPerm}
    (hσ : FrameStable P σ) (hτ : FrameStable P τ)
    (hρ : ∀ s, ρ.act s = σ.act (τ.act s)) : FrameStable P ρ := by
  obtain ⟨ρ', hρ', hact⟩ := frame_comp_lift hm hσ hτ
  have hEq : ρ' = ρ := by
    apply SignedPerm.ext_act; intro s; rw [hact, hρ]
  rwa [← hEq]

/-! ### The graph-automorphism builder -/

/-- From an `N`-fixing frame `σ` and tails `p, r`: a black automorphism
moving the rooted edge at `p` in direction `u` to the one at `r` in
direction `σ.act u`. -/
theorem arc_aut (hm : 3 ≤ P.m) {σ : SignedPerm}
    (hσ : FrameStable P σ) (p r : QC P) :
    ∃ φ : BlackAutC P, φ.toFun p = r ∧
      ∀ u, φ.toFun (p * evalStepC P u) = r * evalStepC P (σ.act u) := by
  refine ⟨BlackAutC.comp (leftMulAut r)
    (BlackAutC.comp (AutGS.toBlackAut hm (frameC P σ hσ)) (leftMulAut (invC p))),
    ?_, ?_⟩
  · show r * (frameC P σ hσ).toFun (invC p * p) = r
    rw [invC_mul, AutGS.root, mul_one']
  · intro u
    show r * (frameC P σ hσ).toFun (invC p * (p * evalStepC P u))
      = r * evalStepC P (σ.act u)
    rw [← mul_assoc', invC_mul, one_mul', frameC_step]

/-! ### Edge direction transitivity (axis-swap only, undirected) -/

theorem exists_frame_edge_step_to_step_or_inv (hswap : HasAxisSwap P)
    (u v : Step) : ∃ σ, FrameStable P σ ∧ (σ.act u = v ∨ σ.act u = v.inv) := by
  rcases hswap with ⟨σ, hσ, hAp | hAp⟩ <;>
    cases σ <;>
    simp only [SignedPerm.act, reduceCtorEq] at hAp <;>
    cases u <;> cases v <;>
      first
        | exact ⟨SignedPerm.id, frameStable_id P, by decide⟩
        | exact ⟨_, hσ, by decide⟩
        | exact ⟨_, frameStable_inv hσ, by decide⟩

/-! ### The conclusions -/

/-- **Half-arc-transitivity: edge-transitivity** (from an axis swap). -/
theorem edgeTransitive_of_axisSwap (hm : 3 ≤ P.m) (hswap : HasAxisSwap P) :
    EdgeTransitive P := by
  intro p q r s hpq hrs
  rcases hpq with ⟨u, rfl⟩
  rcases hrs with ⟨v, rfl⟩
  obtain ⟨σ, hσ, h | h⟩ := exists_frame_edge_step_to_step_or_inv hswap u v
  · obtain ⟨φ, hp, hstep⟩ := arc_aut hm hσ p r
    exact ⟨φ, Or.inl ⟨hp, by rw [hstep, h]⟩⟩
  · obtain ⟨φ, hp, hstep⟩ := arc_aut hm hσ p (r * evalStepC P v)
    refine ⟨φ, Or.inr ⟨hp, ?_⟩⟩
    calc φ.toFun (p * evalStepC P u)
        = (r * evalStepC P v) * evalStepC P (σ.act u) := hstep u
      _ = (r * evalStepC P v) * evalStepC P v.inv := by rw [h]
      _ = r := mul_step_inv P r v

/-- **Half-arc-transitivity.** With an axis swap and no arc-reversing
frame, the black graph is vertex- and edge-transitive but NOT
arc-transitive. -/
theorem halfTransitive_of_no_arc_reversing_frame (hm : 3 ≤ P.m)
    (hsub : subholoBlack P) (hswap : HasAxisSwap P)
    (hno : ¬ HasArcReversingFrame P) : HalfTransitiveBlack P :=
  ⟨vertexTransitive_holds P, edgeTransitive_of_axisSwap hm hswap,
   fun harc => hno (arcTransitive_imp_hasArcReversingFrame hm hsub harc)⟩

/-! ### Arc direction transitivity at no twist (the antipodal reverser) -/

/-- With the antipodal `negBoth` frame fixing `N` (no twist) and an axis
swap, the `N`-fixing frames are transitive on directions. -/
theorem exists_frame_step_to_step_noTwist (hm : 3 ≤ P.m)
    (hnb : FrameStable P SignedPerm.negBoth) (hswap : HasAxisSwap P)
    (u v : Step) : ∃ σ, FrameStable P σ ∧ σ.act u = v := by
  rcases hswap with ⟨σs, hσs, has⟩
  rcases has with has | has <;> cases σs <;>
    simp only [SignedPerm.act, reduceCtorEq] at has <;>
    (obtain ⟨ρ1, hρ1, h1⟩ := frame_comp_lift hm hnb hσs
     obtain ⟨ρ2, hρ2, h2⟩ := frame_comp_lift hm hσs hnb
     cases u <;> cases v <;>
       first
         | exact ⟨SignedPerm.id, frameStable_id P, by decide⟩
         | exact ⟨SignedPerm.negBoth, hnb, by decide⟩
         | exact ⟨_, hσs, by decide⟩
         | exact ⟨_, hρ1, by rw [h1]; decide⟩
         | exact ⟨_, hρ2, by rw [h2]; decide⟩)

/-- **Arc-transitive when there is no twist.** -/
theorem arcTransitive_of_noTwist (hm : 3 ≤ P.m) (hswap : HasAxisSwap P)
    (hnt : NoTwist P) : ArcTransitive P := by
  have hnb : FrameStable P SignedPerm.negBoth :=
    (frameStable_negBoth_iff_noTwist P).mpr hnt
  intro p q r s hpq hrs
  rcases hpq with ⟨u, rfl⟩
  rcases hrs with ⟨v, rfl⟩
  obtain ⟨σ, hσ, huv⟩ := exists_frame_step_to_step_noTwist hm hnb hswap u v
  obtain ⟨φ, hp, hstep⟩ := arc_aut hm hσ p r
  exact ⟨φ, hp, by rw [hstep, huv]⟩

end QC

end Census
