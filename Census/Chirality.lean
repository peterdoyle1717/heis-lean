import Census.LatticeBridges
import Census.TwistIso

namespace Census.QC
open Heisenberg

/-- The canonical positive directed arcs. -/
def Pos (P : Shape) (p q : QC P) : Prop := q=p*aC P ∨ q=p*cC P

theorem pos_step_iff (P : Shape) (p q : QC P) :
    Pos P p q ↔ ∃ s : Step, (s=.Ap ∨ s=.Cp) ∧ q=p*evalStepC P s := by
  constructor
  · rintro (hq | hq)
    · exact ⟨.Ap,Or.inl rfl,hq⟩
    · exact ⟨.Cp,Or.inr rfl,hq⟩
  · rintro ⟨s,(rfl | rfl),hq⟩
    · exact Or.inl hq
    · exact Or.inr hq

theorem pos_black (P : Shape) {p q : QC P} (hp : Pos P p q) : blackAdjC P p q := by
  obtain ⟨s,_,hq⟩ := (pos_step_iff P p q).mp hp
  exact ⟨s,hq⟩

theorem blackAdj_pos_or_reverse (P : Shape) (p q : QC P) :
    blackAdjC P p q ↔ Pos P p q ∨ Pos P q p := by
  constructor
  · rintro ⟨s,rfl⟩
    cases s with
    | Ap => exact Or.inl (Or.inl rfl)
    | Cp => exact Or.inl (Or.inr rfl)
    | Am => exact Or.inr (Or.inl (mul_step_inv P p .Am).symm)
    | Cm => exact Or.inr (Or.inr (mul_step_inv P p .Cm).symm)
  · rintro (hp | hp)
    · exact pos_black P hp
    · obtain ⟨s,_,hq⟩ := (pos_step_iff P q p).mp hp
      exact ⟨s.inv,by rw [hq]; exact (mul_step_inv P q s).symm⟩

theorem pos_disjoint (P : Shape) (hm : 3 ≤ P.m) (p q : QC P) :
    ¬ (Pos P p q ∧ Pos P q p) := by
  rintro ⟨hp,hq⟩
  obtain ⟨s,hs,heq⟩ := (pos_step_iff P p q).mp hp
  obtain ⟨t,ht,hep⟩ := (pos_step_iff P q p).mp hq
  have hqt : q=p*evalStepC P t.inv := by
    rw [hep]; exact (mul_step_inv P q t).symm
  have he := evalStepC_injective P hm (left_cancel p _ _ (heq.symm.trans hqt))
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> cases he

/-- Translations and the actual swap are transitive on positive arcs. -/
theorem pos_transitive {P : Shape} (hm : 3 ≤ P.m) (hXB : IsXB P)
    {p q r t : QC P} (hp : Pos P p q) (hr : Pos P r t) :
    ∃ φ : BlackAutC P, φ.toFun p=r ∧ φ.toFun q=t := by
  obtain ⟨u,hu,rfl⟩ := (pos_step_iff P p q).mp hp
  obtain ⟨v,hv,rfl⟩ := (pos_step_iff P r t).mp hr
  have hf : ∃ σ, FrameStable P σ ∧ σ.act u=v := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact ⟨.id,frameStable_id P,rfl⟩ | exact ⟨.swap,hXB,rfl⟩
  obtain ⟨σ,hσ,hs⟩ := hf
  obtain ⟨φ,hp,hstep⟩ := arc_aut hm hσ p r
  exact ⟨φ,hp,by rw [hstep,hs]⟩

/-- Only the identity and swap frames survive a twist in the swap-stable class. -/
theorem frameStable_twisted_iff {P : Shape} (hm : 3 ≤ P.m)
    (hXB : IsXB P) (hmove : IotaMovesN P) (σ : SignedPerm) :
    FrameStable P σ ↔ σ=.id ∨ σ=.swap := by
  constructor
  · intro hσ
    have hno : ¬ FrameStable P .negBoth := fun h => hmove
      ((noTwist_iff_iotaStable P).mp ((frameStable_negBoth_iff_noTwist P).mp h))
    obtain ⟨ρ1,hρ1,ha1⟩ := frame_comp_lift hm hσ hXB
    obtain ⟨ρ2,hρ2,ha2⟩ := frame_comp_lift hm hρ1 hρ1
    obtain ⟨ρ3,hρ3,ha3⟩ := frame_comp_lift hm hσ hσ
    cases σ <;> first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (exfalso; apply hno; first
          | exact hσ
          | (have he : ρ1=SignedPerm.negBoth := by
               apply SignedPerm.ext_act; intro s; rw [ha1]; cases s <;> rfl
             exact he ▸ hρ1)
          | (have he : ρ2=SignedPerm.negBoth := by
               apply SignedPerm.ext_act; intro s; rw [ha2,ha1,ha1]; cases s <;> rfl
             exact he ▸ hρ2)
          | (have he : ρ3=SignedPerm.negBoth := by
               apply SignedPerm.ext_act; intro s; rw [ha3]; cases s <;> rfl
             exact he ▸ hρ3))
  · rintro (rfl | rfl)
    · exact frameStable_id P
    · exact hXB

/-- Every graph automorphism preserves the canonical arc orientation. -/
theorem aut_preserves_Pos {P : Shape} (hm : 3 ≤ P.m) (hsub : subholoBlack P)
    (hXB : IsXB P) (hmove : IotaMovesN P) (φ : BlackAutC P) (p q : QC P) :
    Pos P p q ↔ Pos P (φ.toFun p) (φ.toFun q) := by
  have hf : ∀ (φ : BlackAutC P) (p q : QC P), Pos P p q → Pos P (φ.toFun p) (φ.toFun q) := by
    intro φ p q hp
    obtain ⟨s,hs,rfl⟩ := (pos_step_iff P p q).mp hp
    obtain ⟨g,ψ,hψ⟩ := blackAut_classify hsub φ
    let σ := autGS_frame_sigma hm ψ
    have hσ : FrameStable P σ := autGS_frame_stable ψ σ (autGS_frame_sigma_step hm ψ)
    have hsg := (frameStable_twisted_iff hm hXB hmove σ).mp hσ
    apply (pos_step_iff P _ _).mpr
    refine ⟨σ.act s,?_,?_⟩
    · rcases hsg with hsg | hsg <;> rw [hsg] <;> rcases hs with rfl | rfl <;> decide
    · calc
        φ.toFun (p*evalStepC P s)=g*ψ.toFun (p*evalStepC P s) := hψ _
        _=(g*ψ.toFun p)*evalStepC P (σ.act s) := by
          rw [ψ.map_mul,autGS_frame_sigma_step hm ψ]; exact (mul_assoc' _ _ _).symm
        _=φ.toFun p*evalStepC P (σ.act s) := by rw [hψ p]
  refine ⟨hf φ p q,?_⟩
  intro h
  have hh := hf φ.inv (φ.toFun p) (φ.toFun q) h
  simpa only [BlackAutC.inv,φ.left_inv] using hh

/-- The positive and reversed-positive arcs are exactly the full automorphism orbits. -/
theorem arc_orbit_iff_Pos {P : Shape} (hm : 3 ≤ P.m) (hsub : subholoBlack P)
    (hXB : IsXB P) (hmove : IotaMovesN P) (p q r s : QC P)
    (hpq : blackAdjC P p q) (hrs : blackAdjC P r s) :
    (∃ φ : BlackAutC P, φ.toFun p=r ∧ φ.toFun q=s) ↔ (Pos P p q ↔ Pos P r s) := by
  constructor
  · rintro ⟨φ,hp,hq⟩
    simpa only [hp,hq] using aut_preserves_Pos hm hsub hXB hmove φ p q
  · intro hiff
    rcases (blackAdj_pos_or_reverse P p q).mp hpq with hp | hp
    · exact pos_transitive hm hXB hp (hiff.mp hp)
    · have hnp : ¬ Pos P p q := fun h => pos_disjoint P hm p q ⟨h,hp⟩
      have hnr : ¬ Pos P r s := fun h => hnp (hiff.mpr h)
      rcases (blackAdj_pos_or_reverse P r s).mp hrs with hr | hr
      · exact False.elim (hnr hr)
      · obtain ⟨φ,hq,hp⟩ := pos_transitive hm hXB hp hr
        exact ⟨φ,hp,hq⟩

/-- Canonical representatives witness that both arc orbits are nonempty and distinct. -/
theorem two_arc_orbits_nonempty {P : Shape} (hm : 3 ≤ P.m) (hsub : subholoBlack P)
    (hXB : IsXB P) (hmove : IotaMovesN P) :
    blackAdjC P 1 (aC P) ∧ blackAdjC P (aC P) 1 ∧
      ¬ ∃ φ : BlackAutC P, φ.toFun 1=aC P ∧ φ.toFun (aC P)=1 := by
  have hp : Pos P 1 (aC P) := Or.inl (one_mul' _).symm
  have h1 := pos_black P hp
  have h2 : blackAdjC P (aC P) 1 := (blackAdj_pos_or_reverse P _ _).mpr (Or.inr hp)
  refine ⟨h1,h2,?_⟩
  intro he
  have hh := (arc_orbit_iff_Pos hm hsub hXB hmove 1 (aC P) (aC P) 1 h1 h2).mp he
  exact pos_disjoint P hm 1 (aC P) ⟨hp,hh.mp hp⟩

private theorem iotaBetween_Pos_forward (P R : Shape)
    (hN : ∀ h, memN P h ↔ memN R (iotaH h)) {p q : QC P} (hp : Pos P p q) :
    Pos R (iotaBetween P R hN q) (iotaBetween P R hN p) := by
  obtain ⟨s,hs,rfl⟩ := (pos_step_iff P p q).mp hp
  rw [iotaBetween_mul,iotaBetween_step]
  rcases hs with rfl | rfl
  · exact Or.inl (mul_step_inv R (iotaBetween P R hN p) .Am).symm
  · exact Or.inr (mul_step_inv R (iotaBetween P R hN p) .Cm).symm

/-- The ambient antipode reverses positive arcs between the lattices it identifies. -/
theorem iotaBetween_Pos_iff (P R : Shape)
    (hN : ∀ h, memN P h ↔ memN R (iotaH h)) (p q : QC P) :
    Pos P p q ↔ Pos R (iotaBetween P R hN q) (iotaBetween P R hN p) := by
  refine ⟨iotaBetween_Pos_forward P R hN,?_⟩
  intro hh
  have h := iotaBetween_Pos_forward R P (iota_reverse_lattice P R hN) hh
  rwa [iotaBetween_roundtrip,iotaBetween_roundtrip] at h

theorem opposite_Pos_iff (P : Shape) (p q : QC P) :
    Pos P p q ↔ Pos (oppositeShape P) (oppositeTo P q) (oppositeTo P p) :=
  iotaBetween_Pos_iff P _ (memN_opposite P) p q

theorem oppositeFrom_adj_iff (P : Shape) (p q : QC (oppositeShape P)) :
    blackAdjC (oppositeShape P) p q ↔ blackAdjC P (oppositeFrom P p) (oppositeFrom P q) :=
  iotaBetween_adj_iff _ P (iota_reverse_lattice P _ (memN_opposite P)) p q

/-- Every isomorphism to the opposite twist reverses the canonical arc orientation. -/
theorem iso_opposite_reverses_Pos {P : Shape} (hm : 3 ≤ P.m) (hsub : subholoBlack P)
    (hXB : IsXB P) (hmove : IotaMovesN P)
    (f : QC P → QC (oppositeShape P)) (g : QC (oppositeShape P) → QC P)
    (hgf : ∀ p, g (f p)=p) (hfg : ∀ q, f (g q)=q)
    (hadj : ∀ p q, blackAdjC P p q ↔ blackAdjC (oppositeShape P) (f p) (f q))
    (p q : QC P) : Pos P p q ↔ Pos (oppositeShape P) (f q) (f p) := by
  let φ : BlackAutC P := {
    toFun := fun p => oppositeFrom P (f p)
    invFun := fun p => g (oppositeTo P p)
    left_inv := by
      intro p
      rw [(opposite_roundtrips P).2,hgf]
    right_inv := by
      intro p
      rw [hfg,(opposite_roundtrips P).1]
    map_black := fun p q => (hadj p q).trans (oppositeFrom_adj_iff P (f p) (f q)) }
  have h1 := aut_preserves_Pos hm hsub hXB hmove φ p q
  have h2 := opposite_Pos_iff P (oppositeFrom P (f p)) (oppositeFrom P (f q))
  rw [(opposite_roundtrips P).2,(opposite_roundtrips P).2] at h2
  exact h1.trans h2

/-- The established good-period theorem supplies subholomorphy for the two-orbit result. -/
theorem arc_orbit_iff_Pos_good_period {P : Shape} (hperiod : P.m=3 ∨ 5 ≤ P.m)
    (hXB : IsXB P) (hmove : IotaMovesN P) (p q r s : QC P)
    (hpq : blackAdjC P p q) (hrs : blackAdjC P r s) :
    (∃ φ : BlackAutC P, φ.toFun p=r ∧ φ.toFun q=s) ↔ (Pos P p q ↔ Pos P r s) :=
  arc_orbit_iff_Pos (by omega) (subholo_of_m P hperiod) hXB hmove p q r s hpq hrs

theorem iso_opposite_reverses_Pos_good_period {P : Shape} (hperiod : P.m=3 ∨ 5 ≤ P.m)
    (hXB : IsXB P) (hmove : IotaMovesN P)
    (f : QC P → QC (oppositeShape P)) (g : QC (oppositeShape P) → QC P)
    (hgf : ∀ p, g (f p)=p) (hfg : ∀ q, f (g q)=q)
    (hadj : ∀ p q, blackAdjC P p q ↔ blackAdjC (oppositeShape P) (f p) (f q))
    (p q : QC P) : Pos P p q ↔ Pos (oppositeShape P) (f q) (f p) :=
  iso_opposite_reverses_Pos (by omega) (subholo_of_m P hperiod) hXB hmove f g hgf hfg hadj p q

end Census.QC
