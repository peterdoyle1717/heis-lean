import Extraspecial.MetricAut

/-!
# Extraspecial.N3Straight — graph-local definitions of `straight2` / `red3` for `n = 3`

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `k` (no
kernel-evaluation tactic, no `native_decide`).

This packet introduces the **graph-local** (`Prop`-style, purely in terms of
`blackAdjP` and the word metric `distLe` / `distEq` for `n = 3`) definitions

* `twoStepUnique p q` — there is a unique 2-step witness `x` between `p` and `q`;
* `degInBall2Eq2 p q` — exactly two black-neighbours of `q` lie in the ball of
  radius 2 around `p`;
* `straight2 p q` — `distEq p 2 q ∧ twoStepUnique p q ∧ degInBall2Eq2 p q`;
* `straight2Alg p q` — the algebraic form `q = p · evalStep d · evalStep d` for
  some directed generator `d : Step k`;
* `red3 p q` — a 3-step "straight × straight" configuration certifying `q` as
  the antipode of `p` in `X k 3` (the rank-`k`, `n = 3` analogue of the rank-1
  `red` predicate).

The algebraic equivalence `straight2 ↔ straight2Alg` and the headline
algebraic identification of `red3` are deferred to a later packet
(N3-3 / N3-4).  Here we only land:

* the five definitions (all graph-local — `straight2Alg` is purely algebraic
  but expressed without metric data);
* the **`BlackAut`-invariance** of the four graph-local predicates
  (`twoStepUnique`, `degInBall2Eq2`, `straight2`, `red3`).

Invariance is by the same forward / inverse pattern as
`BlackAut.maps_redPred_iff` in `Extraspecial.MetricAut`: each forward direction
is direct existential transport (image witnesses are `φ.toFun x`, etc.; the
uniqueness / coverage clauses use surjectivity via `φ.invFun` to pull arbitrary
images back to the original predicate); each reverse direction applies the
forward lemma to `BlackAut.inv k n φ` and cancels `φ.invFun ∘ φ.toFun`
via `φ.left_inv`.

`straight2Alg` is not transported here (it is the *algebraic* side of the
algebraic / graph-local equivalence — its invariance is automatic from
`straight2Alg ↔ straight2` once that equivalence is in hand, but we do not
prove it in this packet).
-/

namespace Extraspecial

/-! ### Graph-local definitions for `n = 3` -/

/-- `degInBall2Eq2 p q`: exactly two distinct black-neighbours of `q` lie in
ball-2 of `p`.  The two witnesses `u`, `v` are distinct, both black-neighbours
of `q`, both at distance ≤ 2 from `p`, and any other black-neighbour of `q` at
distance ≤ 2 from `p` is one of them. -/
def degInBall2Eq2 {k : Nat} [NeZero k] (p q : X k 3) : Prop :=
  ∃ u v : X k 3,
    u ≠ v ∧
    blackAdjP k 3 q u ∧ distLe k 3 p 2 u ∧
    blackAdjP k 3 q v ∧ distLe k 3 p 2 v ∧
    ∀ y, blackAdjP k 3 q y → distLe k 3 p 2 y → y = u ∨ y = v

/-- `twoStepUnique p q`: there is a *unique* middle vertex `x` with
`p ~ x ~ q` in the black graph. -/
def twoStepUnique {k : Nat} [NeZero k] (p q : X k 3) : Prop :=
  ∃ x : X k 3,
    blackAdjP k 3 p x ∧ blackAdjP k 3 x q ∧
    ∀ y, blackAdjP k 3 p y → blackAdjP k 3 y q → y = x

/-- `straight2 p q`: `q` lies at exact black-graph distance 2 from `p`, the
2-step middle is unique, and the black-degree of `q` into ball-2 of `p` is
exactly 2.  Purely graph-local. -/
def straight2 {k : Nat} [NeZero k] (p q : X k 3) : Prop :=
  distEq k 3 p 2 q ∧ twoStepUnique p q ∧ degInBall2Eq2 p q

/-- Algebraic form of `straight2`: `q = p · evalStep d · evalStep d` for some
directed generator `d : Step k`.  Not metric-data; provided here for the
algebraic / graph-local equivalence to be landed in a later packet. -/
def straight2Alg {k : Nat} [NeZero k] (p q : X k 3) : Prop :=
  ∃ d : Step k, q = p * evalStep d * evalStep d

/-- `red3 p q`: there is a 3-step "straight × straight" black configuration
`p ~ x ~ y ~ q` with `straight2 p y` and `straight2 q x`.  The rank-`k`,
`n = 3` analogue of the rank-1 `red` predicate. -/
def red3 {k : Nat} [NeZero k] (p q : X k 3) : Prop :=
  ∃ x y : X k 3,
    blackAdjP k 3 p x ∧ blackAdjP k 3 x y ∧ blackAdjP k 3 y q ∧
    straight2 p y ∧ straight2 q x

/-! ### `BlackAut`-invariance: forward direction for `twoStepUnique` -/

/-- **Forward `twoStepUnique` transport.**  Image witness is `φ x`; the
uniqueness clause uses surjectivity (`φ.invFun y'` is a pre-image of `y'`,
right-inverted by `φ.right_inv`) to pull an arbitrary middle `y'` back to a
candidate `y`, whence `huniq` gives `y = x` and so `y' = φ x`. -/
theorem BlackAut.maps_twoStepUnique_forward {k : Nat} [NeZero k] (φ : BlackAut k 3)
    {p q : X k 3} (h : twoStepUnique p q) :
    twoStepUnique (φ.toFun p) (φ.toFun q) := by
  obtain ⟨x, hpx, hxq, huniq⟩ := h
  refine ⟨φ.toFun x, (φ.map_black p x).mp hpx, (φ.map_black x q).mp hxq, ?_⟩
  intro y' hpy' hy'q
  -- Lift `y'` to its `φ.invFun`-pre-image `y`; rewrite via `right_inv`.
  let y : X k 3 := φ.invFun y'
  have hy_right : φ.toFun y = y' := φ.right_inv y'
  have hpy : blackAdjP k 3 p y := by
    have hb := (φ.map_black p y).mpr
    rw [hy_right] at hb
    exact hb hpy'
  have hyq : blackAdjP k 3 y q := by
    have hb := (φ.map_black y q).mpr
    rw [hy_right] at hb
    exact hb hy'q
  have hy_eq : y = x := huniq y hpy hyq
  -- conclude y' = φ x
  have : y' = φ.toFun y := hy_right.symm
  rw [this, hy_eq]

/-- **`BlackAut`-invariance of `twoStepUnique` (iff).**  Forward is the
direct transport; reverse applies the forward lemma to `BlackAut.inv k 3 φ`
and cancels `φ.invFun ∘ φ.toFun` via `φ.left_inv`. -/
theorem BlackAut.maps_twoStepUnique_iff {k : Nat} [NeZero k] (φ : BlackAut k 3)
    (p q : X k 3) :
    twoStepUnique p q ↔ twoStepUnique (φ.toFun p) (φ.toFun q) := by
  constructor
  · exact φ.maps_twoStepUnique_forward
  · intro h
    have hinv := (BlackAut.inv k 3 φ).maps_twoStepUnique_forward h
    rw [show (BlackAut.inv k 3 φ).toFun = φ.invFun from rfl, φ.left_inv, φ.left_inv] at hinv
    exact hinv

/-! ### `BlackAut`-invariance: forward direction for `degInBall2Eq2` -/

/-- **Forward `degInBall2Eq2` transport.**  Image witnesses are `φ u`, `φ v`;
distinctness uses `φ.injective` (contrapositively); adjacency uses
`φ.map_black`; the two distance-≤-2 facts transport by
`BlackAut.maps_distLe_iff` from `Extraspecial.MetricAut`.  The coverage
clause lifts an arbitrary `y'` to `y := φ.invFun y'`, pulls back via
`right_inv`, applies `hcov` to obtain `y = u ∨ y = v`, and pushes the
disjunction forward to `y' = φ u ∨ y' = φ v`. -/
theorem BlackAut.maps_degInBall2Eq2_forward {k : Nat} [NeZero k] (φ : BlackAut k 3)
    {p q : X k 3} (h : degInBall2Eq2 p q) :
    degInBall2Eq2 (φ.toFun p) (φ.toFun q) := by
  obtain ⟨u, v, huv, hqu, hpu, hqv, hpv, hcov⟩ := h
  refine ⟨φ.toFun u, φ.toFun v, ?_,
    (φ.map_black q u).mp hqu, (φ.maps_distLe_iff k 3).mp hpu,
    (φ.map_black q v).mp hqv, (φ.maps_distLe_iff k 3).mp hpv, ?_⟩
  · -- distinctness of images via injectivity
    intro heq
    exact huv (φ.injective heq)
  · -- coverage: pull `y'` back to `y` and dispatch on `hcov`
    intro y' hqy' hpy'
    let y : X k 3 := φ.invFun y'
    have hy_right : φ.toFun y = y' := φ.right_inv y'
    have hqy : blackAdjP k 3 q y := by
      have hb := (φ.map_black q y).mpr
      rw [hy_right] at hb
      exact hb hqy'
    have hpy : distLe k 3 p 2 y := by
      -- pull `hpy' : distLe (φ p) 2 y'` back to `distLe p 2 y` via the iff
      -- applied to `p` and `y`, rewriting `φ y = y'` in the rhs.
      have hb : distLe k 3 p 2 y ↔ distLe k 3 (φ.toFun p) 2 (φ.toFun y) :=
        φ.maps_distLe_iff k 3 (p := p) (q := y) (r := 2)
      rw [hy_right] at hb
      exact hb.mpr hpy'
    have hy_lift : y' = φ.toFun y := hy_right.symm
    rcases hcov y hqy hpy with hy_u | hy_v
    · left; rw [hy_lift, hy_u]
    · right; rw [hy_lift, hy_v]

/-- **`BlackAut`-invariance of `degInBall2Eq2` (iff).**  Forward is the direct
transport; reverse applies the forward lemma to `BlackAut.inv k 3 φ` and
cancels `φ.invFun ∘ φ.toFun` via `φ.left_inv`. -/
theorem BlackAut.maps_degInBall2Eq2_iff {k : Nat} [NeZero k] (φ : BlackAut k 3)
    (p q : X k 3) :
    degInBall2Eq2 p q ↔ degInBall2Eq2 (φ.toFun p) (φ.toFun q) := by
  constructor
  · exact φ.maps_degInBall2Eq2_forward
  · intro h
    have hinv := (BlackAut.inv k 3 φ).maps_degInBall2Eq2_forward h
    rw [show (BlackAut.inv k 3 φ).toFun = φ.invFun from rfl, φ.left_inv, φ.left_inv] at hinv
    exact hinv

/-! ### `BlackAut`-invariance: `straight2` -/

/-- **`BlackAut`-invariance of `straight2` (iff).**  Conjunction of
`BlackAut.maps_distEq_iff` (from `MetricAut`) with `maps_twoStepUnique_iff`
and `maps_degInBall2Eq2_iff`. -/
theorem BlackAut.maps_straight2_iff {k : Nat} [NeZero k] (φ : BlackAut k 3)
    (p q : X k 3) :
    straight2 p q ↔ straight2 (φ.toFun p) (φ.toFun q) := by
  unfold straight2
  rw [φ.maps_distEq_iff k 3 (r := 2), φ.maps_twoStepUnique_iff p q,
      φ.maps_degInBall2Eq2_iff p q]

/-! ### `BlackAut`-invariance: `red3` -/

/-- **Forward `red3` transport.**  Image witnesses are `φ x`, `φ y`; the three
black-adjacencies transport by `φ.map_black`; the two `straight2` clauses
transport by `BlackAut.maps_straight2_iff`. -/
theorem BlackAut.maps_red3_forward {k : Nat} [NeZero k] (φ : BlackAut k 3)
    {p q : X k 3} (h : red3 p q) :
    red3 (φ.toFun p) (φ.toFun q) := by
  obtain ⟨x, y, hpx, hxy, hyq, hpy, hqx⟩ := h
  refine ⟨φ.toFun x, φ.toFun y,
    (φ.map_black p x).mp hpx,
    (φ.map_black x y).mp hxy,
    (φ.map_black y q).mp hyq,
    (φ.maps_straight2_iff p y).mp hpy,
    (φ.maps_straight2_iff q x).mp hqx⟩

/-- **`BlackAut`-invariance of `red3` (iff).**  Forward is the direct transport;
reverse applies the forward lemma to `BlackAut.inv k 3 φ` and cancels
`φ.invFun ∘ φ.toFun` via `φ.left_inv`. -/
theorem BlackAut.maps_red3_iff {k : Nat} [NeZero k] (φ : BlackAut k 3)
    (p q : X k 3) :
    red3 p q ↔ red3 (φ.toFun p) (φ.toFun q) := by
  constructor
  · exact φ.maps_red3_forward
  · intro h
    have hinv := (BlackAut.inv k 3 φ).maps_red3_forward h
    rw [show (BlackAut.inv k 3 φ).toFun = φ.invFun from rfl, φ.left_inv, φ.left_inv] at hinv
    exact hinv

end Extraspecial
