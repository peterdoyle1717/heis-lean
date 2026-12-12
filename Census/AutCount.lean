/-
# Census.AutCount — the rooted-automorphism / AutGS correspondence (P7a)

Implements the G1-APPROVED P7a design (consult
`20260613-p7a-stab-autgs-g1-*`, session 019ec2…; APPROVED with the
amendment that the correspondence carries `3 ≤ P.m`, since general
step injectivity fails on the degenerate `m ∈ {1, 2}` shapes).  P7a is
the forced algebraic foundation of the `Aut(G, S)` count: a group
structure on `BlackAutC` (`comp`/`id`/`ext`), the coercion
`AutGS.toBlackAut` (an `S`-preserving group automorphism is a black
automorphism — the backward `map_black` direction uses that `ψ`
permutes the four generators), and the bijection between rooted black
automorphisms `Stab₁` and `AutGS`, packaged as a `CBij` (a no-Mathlib
`Equiv`: the dev has no `Equiv` type).  Cert-free.

The numeric count `|Stab₁| = |Aut(G,S)|` (an `allQC` enumeration +
orbit–stabiliser, no `Fintype`) is P7b; the half-transitivity
corollary (ι(N) ≠ N) is P7c (convention-heavy — Peter input).
-/

import Census.Subholo

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### Step injectivity for `3 ≤ m` -/

theorem three_le_e11 (P : Shape) (hm : 3 ≤ P.m) : 3 ≤ P.e11 := by
  obtain ⟨k, hk⟩ := P.dvd11
  have hk1 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have := P.pos11; rw [hk, h, Nat.mul_zero] at this; omega
    · exact h
  have hle : P.m ≤ P.m * k := Nat.le_mul_of_pos_right P.m hk1
  omega

theorem three_le_e22 (P : Shape) (hm : 3 ≤ P.m) : 3 ≤ P.e22 := by
  obtain ⟨k, hk⟩ := P.dvd22
  have hk1 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have := P.pos22; rw [hk, h, Nat.mul_zero] at this; omega
    · exact h
  have hle : P.m ≤ P.m * k := Nat.le_mul_of_pos_right P.m hk1
  omega

/-- The four generators are distinct in `QC P` for `3 ≤ m` (project to
the grid and use small-grid step injectivity). -/
theorem evalStepC_injective (P : Shape) (hm : 3 ≤ P.m) {s t : Step}
    (h : evalStepC P s = evalStepC P t) : s = t := by
  have h11 := three_le_e11 P hm
  have h22 := three_le_e22 P hm
  have hp : evalStepC (gridOf P) s = evalStepC (gridOf P) t := by
    rw [← projGrid_evalStepC P s, ← projGrid_evalStepC P t, h]
  exact grid_step_injective_small P h11 h22 hp

/-! ### A finite pigeonhole on `Step` -/

/-- Index of a step (`Step ≃ Fin 4`, by hand). -/
def stepNat : Step → Nat
  | .Ap => 0
  | .Am => 1
  | .Cp => 2
  | .Cm => 3

theorem stepNat_lt (s : Step) : stepNat s < 4 := by cases s <;> decide

theorem stepNat_inj {s t : Step} (h : stepNat s = stepNat t) : s = t := by
  cases s <;> cases t <;> first | rfl | (simp only [stepNat] at h; omega)

/-- An injective self-map of `Step` is surjective. -/
theorem step_surj_of_inj {g : Step → Step}
    (hg : ∀ {a b : Step}, g a = g b → a = b) (t : Step) :
    ∃ a, g a = t := by
  have hne : ∀ {a b : Step}, a ≠ b → stepNat (g a) ≠ stepNat (g b) := by
    intro a b hab he; exact hab (hg (stepNat_inj he))
  have n1 := hne (a := .Ap) (b := .Am) (by decide)
  have n2 := hne (a := .Ap) (b := .Cp) (by decide)
  have n3 := hne (a := .Ap) (b := .Cm) (by decide)
  have n4 := hne (a := .Am) (b := .Cp) (by decide)
  have n5 := hne (a := .Am) (b := .Cm) (by decide)
  have n6 := hne (a := .Cp) (b := .Cm) (by decide)
  have b1 := stepNat_lt (g .Ap)
  have b2 := stepNat_lt (g .Am)
  have b3 := stepNat_lt (g .Cp)
  have b4 := stepNat_lt (g .Cm)
  have bt := stepNat_lt t
  have hdisj : stepNat (g .Ap) = stepNat t ∨ stepNat (g .Am) = stepNat t
      ∨ stepNat (g .Cp) = stepNat t ∨ stepNat (g .Cm) = stepNat t := by
    omega
  rcases hdisj with h | h | h | h
  · exact ⟨.Ap, stepNat_inj h⟩
  · exact ⟨.Am, stepNat_inj h⟩
  · exact ⟨.Cp, stepNat_inj h⟩
  · exact ⟨.Cm, stepNat_inj h⟩

/-! ### Group structure on `BlackAutC` -/

/-- Composition of black automorphisms. -/
def BlackAutC.comp (φ₁ φ₂ : BlackAutC P) : BlackAutC P where
  toFun := fun q => φ₁.toFun (φ₂.toFun q)
  invFun := fun q => φ₂.invFun (φ₁.invFun q)
  left_inv := fun q => by rw [φ₁.left_inv, φ₂.left_inv]
  right_inv := fun q => by rw [φ₂.right_inv, φ₁.right_inv]
  map_black := fun p q => (φ₂.map_black p q).trans (φ₁.map_black (φ₂.toFun p) (φ₂.toFun q))

/-- The identity black automorphism. -/
def BlackAutC.id (P : Shape) : BlackAutC P where
  toFun := fun q => q
  invFun := fun q => q
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_black := fun _ _ => Iff.rfl

/-- A black automorphism is determined by its `toFun`. -/
theorem BlackAutC.ext {φ ψ : BlackAutC P} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  have hinv : φ.invFun = ψ.invFun := by
    funext q
    have he : ψ.toFun (φ.invFun q) = q := by rw [← h]; exact φ.right_inv q
    have hq := congrArg ψ.invFun he
    rw [ψ.left_inv] at hq
    exact hq
  obtain ⟨tf, inf, _, _, _⟩ := φ
  obtain ⟨tf', inf', _, _, _⟩ := ψ
  subst h; subst hinv; rfl

/-! ### `AutGS` extensionality, rootedness, and the inverse hom -/

/-- A group automorphism is determined by its `toFun`. -/
theorem AutGS.ext {ψ₁ ψ₂ : AutGS P} (h : ψ₁.toFun = ψ₂.toFun) : ψ₁ = ψ₂ := by
  have hinv : ψ₁.invFun = ψ₂.invFun := by
    funext q
    have he : ψ₂.toFun (ψ₁.invFun q) = q := by rw [← h]; exact ψ₁.right_inv q
    have hq := congrArg ψ₂.invFun he
    rw [ψ₂.left_inv] at hq
    exact hq
  obtain ⟨tf, inf, _, _, _, _⟩ := ψ₁
  obtain ⟨tf', inf', _, _, _, _⟩ := ψ₂
  subst h; subst hinv; rfl

/-- An `AutGS` fixes the root (`ψ 1 = 1`). -/
theorem AutGS.root (ψ : AutGS P) : ψ.toFun 1 = 1 := by
  have h1 : ψ.toFun (ψ.invFun 1 * 1) = ψ.toFun (ψ.invFun 1) * ψ.toFun 1 :=
    ψ.map_mul _ _
  rw [mul_one', ψ.right_inv, one_mul'] at h1
  exact h1.symm

/-- `ψ` is injective. -/
theorem AutGS.injective (ψ : AutGS P) {a b : QC P}
    (h : ψ.toFun a = ψ.toFun b) : a = b := by
  have := congrArg ψ.invFun h
  rwa [ψ.left_inv, ψ.left_inv] at this

/-- The inverse of a group automorphism is multiplicative. -/
theorem AutGS.invFun_hom (ψ : AutGS P) (x y : QC P) :
    ψ.invFun (x * y) = ψ.invFun x * ψ.invFun y := by
  apply ψ.injective
  rw [ψ.right_inv, ψ.map_mul, ψ.right_inv, ψ.right_inv]

/-- `ψ.invFun` preserves the generator set: it permutes the four
generators (injective self-map of a 4-element set). -/
theorem AutGS.invFun_maps_S (hm : 3 ≤ P.m) (ψ : AutGS P) (s : Step) :
    ∃ s', ψ.invFun (evalStepC P s) = evalStepC P s' := by
  let g : Step → Step := fun a => Classical.choose (ψ.maps_S a)
  have hg : ∀ a, ψ.toFun (evalStepC P a) = evalStepC P (g a) :=
    fun a => Classical.choose_spec (ψ.maps_S a)
  have hginj : ∀ {a b : Step}, g a = g b → a = b := by
    intro a b hab
    have h2 : ψ.toFun (evalStepC P a) = ψ.toFun (evalStepC P b) := by
      rw [hg a, hg b, hab]
    exact evalStepC_injective P hm (ψ.injective h2)
  obtain ⟨s'', hs''⟩ := step_surj_of_inj hginj s
  refine ⟨s'', ?_⟩
  have h3 : ψ.toFun (evalStepC P s'') = evalStepC P s := by rw [hg s'', hs'']
  have h4 := congrArg ψ.invFun h3
  rw [ψ.left_inv] at h4
  exact h4.symm

/-- Composition of group automorphisms. -/
def AutGS.comp (ψ₁ ψ₂ : AutGS P) : AutGS P where
  toFun := fun q => ψ₁.toFun (ψ₂.toFun q)
  invFun := fun q => ψ₂.invFun (ψ₁.invFun q)
  left_inv := fun q => by rw [ψ₁.left_inv, ψ₂.left_inv]
  right_inv := fun q => by rw [ψ₂.right_inv, ψ₁.right_inv]
  map_mul := fun p q => by rw [ψ₂.map_mul, ψ₁.map_mul]
  maps_S := fun s => by
    obtain ⟨s', hs'⟩ := ψ₂.maps_S s
    obtain ⟨s'', hs''⟩ := ψ₁.maps_S s'
    exact ⟨s'', by
      show ψ₁.toFun (ψ₂.toFun (evalStepC P s)) = evalStepC P s''
      rw [hs', hs'']⟩

/-! ### `AutGS` as a black automorphism -/

/-- An `S`-preserving group automorphism is a black-graph
automorphism. -/
def AutGS.toBlackAut (hm : 3 ≤ P.m) (ψ : AutGS P) : BlackAutC P where
  toFun := ψ.toFun
  invFun := ψ.invFun
  left_inv := ψ.left_inv
  right_inv := ψ.right_inv
  map_black := by
    intro p q
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨s', hs'⟩ := ψ.maps_S s
      exact ⟨s', by rw [ψ.map_mul, hs']⟩
    · rintro ⟨s', hs'⟩
      obtain ⟨s'', hs''⟩ := ψ.invFun_maps_S hm s'
      refine ⟨s'', ?_⟩
      have hqi : q = ψ.invFun (ψ.toFun q) := (ψ.left_inv q).symm
      rw [hqi, hs', ψ.invFun_hom, ψ.left_inv, hs'']

theorem AutGS.toBlackAut_isRooted (hm : 3 ≤ P.m) (ψ : AutGS P) :
    (ψ.toBlackAut hm).IsRooted := ψ.root

/-- `toBlackAut` is a group homomorphism (validation invariant: the
composition order is correct). -/
theorem AutGS.toBlackAut_comp (hm : 3 ≤ P.m) (ψ₁ ψ₂ : AutGS P) :
    (ψ₁.comp ψ₂).toBlackAut hm
      = (ψ₁.toBlackAut hm).comp (ψ₂.toBlackAut hm) :=
  BlackAutC.ext rfl

/-! ### The Stab₁ ≃ AutGS correspondence -/

/-- A no-Mathlib bijection (this dev has no `Equiv`). -/
structure CBij (α : Type _) (β : Type _) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- The stabiliser of the root in the black automorphism group: the
rooted black automorphisms. -/
def Stab₁ (P : Shape) : Type _ := {φ : BlackAutC P // φ.IsRooted}

/-- **P7a headline.** For `3 ≤ m` on a subholomorphic census shape, the
rooted black automorphisms are in bijection with the `S`-preserving
group automorphisms.  (Forward: subholomorphy; backward:
`toBlackAut`.) -/
noncomputable def stab_autGS_equiv (hm : 3 ≤ P.m) (h : subholoBlack P) :
    CBij (Stab₁ P) (AutGS P) where
  toFun := fun φ => Classical.choose (h φ.val φ.property)
  invFun := fun ψ => ⟨ψ.toBlackAut hm, ψ.toBlackAut_isRooted hm⟩
  left_inv := by
    intro φ
    apply Subtype.ext
    apply BlackAutC.ext
    funext g
    exact (Classical.choose_spec (h φ.val φ.property) g).symm
  right_inv := by
    intro ψ
    apply AutGS.ext
    funext g
    exact (Classical.choose_spec
      (h (ψ.toBlackAut hm) (ψ.toBlackAut_isRooted hm)) g).symm

/-- The defining property of the forward equiv: it returns an `AutGS`
inducing the given rooted automorphism. -/
theorem stab_autGS_equiv_spec (hm : 3 ≤ P.m) (h : subholoBlack P)
    (φ' : Stab₁ P) (q : QC P) :
    ((stab_autGS_equiv hm h).toFun φ').toFun q = φ'.val.toFun q :=
  (Classical.choose_spec (h φ'.val φ'.property) q).symm

/-! ### Vertex-transitivity and the Aut ≃ QC P × AutGS factorization (P7b-i) -/

/-- The black Cayley graph is vertex-transitive (via left translation). -/
theorem blackGraph_vertexTransitive (p q : QC P) :
    ∃ φ : BlackAutC P, φ.toFun p = q := by
  refine ⟨leftMulAut (q * invC p), ?_⟩
  show (q * invC p) * p = q
  rw [mul_assoc', invC_mul, mul_one']

/-- The canonical rooted factor of a black automorphism:
`φ = leftMulAut (φ 1) ∘ rootedFactor φ`. -/
def rootedFactor (φ : BlackAutC P) : Stab₁ P :=
  ⟨(leftMulAut (φ.toFun 1)).inv.comp φ, invC_mul (φ.toFun 1)⟩

theorem rootedFactor_spec (φ : BlackAutC P) (q : QC P) :
    φ.toFun q = φ.toFun 1 * (rootedFactor φ).val.toFun q := by
  show φ.toFun q = φ.toFun 1 * (invC (φ.toFun 1) * φ.toFun q)
  rw [← mul_assoc', mul_invC, one_mul']

/-- **The translation–rooted factorization** (orbit–stabiliser, in
structural form). Every black automorphism is a left translation
composed with a rooted one. -/
theorem blackAut_factor (φ : BlackAutC P) :
    ∃ φ₀ : BlackAutC P, φ₀.IsRooted ∧
      ∀ q, φ.toFun q = φ.toFun 1 * φ₀.toFun q :=
  ⟨(rootedFactor φ).val, (rootedFactor φ).property, rootedFactor_spec φ⟩

/-- **Automorphism classification.** On a subholomorphic shape every
black automorphism is a left translation of an `S`-preserving group
automorphism (needs only `subholoBlack`, not `3 ≤ m`). -/
theorem blackAut_classify (h : subholoBlack P) (φ : BlackAutC P) :
    ∃ (g : QC P) (ψ : AutGS P), ∀ q, φ.toFun q = g * ψ.toFun q := by
  obtain ⟨ψ, hψ⟩ := h (rootedFactor φ).val (rootedFactor φ).property
  refine ⟨φ.toFun 1, ψ, fun q => ?_⟩
  rw [rootedFactor_spec φ q, hψ q]

/-- **The structural count `Aut ≃ QC P × AutGS`** (`|Aut| = |G| ·
|Aut(G,S)|` as a bijection — no `Fintype`). -/
noncomputable def aut_prod_equiv (hm : 3 ≤ P.m) (h : subholoBlack P) :
    CBij (BlackAutC P) (QC P × AutGS P) where
  toFun := fun φ => (φ.toFun 1, (stab_autGS_equiv hm h).toFun (rootedFactor φ))
  invFun := fun gp => (leftMulAut gp.1).comp (gp.2.toBlackAut hm)
  left_inv := by
    intro φ
    apply BlackAutC.ext
    funext q
    show φ.toFun 1 * ((stab_autGS_equiv hm h).toFun (rootedFactor φ)).toFun q
        = φ.toFun q
    rw [stab_autGS_equiv_spec hm h (rootedFactor φ) q]
    exact (rootedFactor_spec φ q).symm
  right_inv := by
    intro gp
    obtain ⟨g, ψ⟩ := gp
    refine Prod.ext ?_ ?_
    · show g * ψ.toFun 1 = g
      rw [ψ.root, mul_one']
    · apply AutGS.ext
      funext q
      rw [stab_autGS_equiv_spec hm h
        (rootedFactor ((leftMulAut g).comp (ψ.toBlackAut hm))) q]
      show invC (g * ψ.toFun 1) * (g * ψ.toFun q) = ψ.toFun q
      rw [ψ.root, mul_one', ← mul_assoc', invC_mul, one_mul']

end QC

end Census
