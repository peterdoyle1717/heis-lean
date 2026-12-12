/-
The Holt graph: a 27-vertex graph that is vertex-transitive and
edge-transitive but not arc-transitive ("1.5-transitive").

Reference: P. G. Doyle, "A 27-vertex graph that is vertex-transitive and
edge-transitive but not 1-transitive."
https://math.dartmouth.edu/~doyle/docs/bouwer/bouwer.pdf

We model the group `G = ⟨a, b | a^9, b^3, b⁻¹·a·b = a^4⟩` concretely as
`Fin 9 × Fin 3` with multiplication

  `(i, j) * (k, l) = (i + 7^j · k  mod 9,  j + l  mod 3)`,

where `7 ≡ 4⁻¹ (mod 9)`.  Under this convention `a = (1, 0)`, `b = (0, 1)`,
`c = b · a⁻¹ = (2, 1)`.  The generating set is `S = {a, c, a⁻¹, c⁻¹}`, which
is symmetric, so the Cayley graph is undirected.

All graph-theoretic statements reduce to finite checks over `G × G` (729
pairs) or `G × G × G` (≤ 27³ ≈ 2·10⁴ triples), which Lean's `decide` /
`Decidable` machinery discharges without Mathlib.
-/

namespace Holt

/-! ### The group `G` -/

abbrev I9 : Type := Fin 9
abbrev I3 : Type := Fin 3

/-- An element of the order-27 group, written as a pair `(i, j)`. -/
structure G where
  i : I9
  j : I3
deriving DecidableEq, Repr, Inhabited

namespace G

/-- `7^j` as an element of `Fin 9` for `j : Fin 3`.  Since `7^3 ≡ 1 (mod 9)`,
this is well-defined as a function of `j ∈ Fin 3`. -/
def pow7 : I3 → I9
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 7
  | ⟨2, _⟩ => 4

instance : Mul G where
  mul x y := ⟨x.i + pow7 x.j * y.i, x.j + y.j⟩

instance : One G := ⟨⟨0, 0⟩⟩

/-- `G.inv g` is the multiplicative inverse of `g` in `G`. -/
def invFn (g : G) : G :=
  ⟨- (pow7 (- g.j)) * g.i, - g.j⟩

instance : Inv G := ⟨invFn⟩

@[simp] theorem one_def : (1 : G) = ⟨0, 0⟩ := rfl
@[simp] theorem mul_def (x y : G) :
    x * y = ⟨x.i + pow7 x.j * y.i, x.j + y.j⟩ := rfl
@[simp] theorem inv_def (g : G) :
    g⁻¹ = ⟨- (pow7 (- g.j)) * g.i, - g.j⟩ := rfl

/-! ### Decidability of `∀` over `G`

`G` is finite (27 elements) but does not get a `Fintype` instance from the
core library.  We add a hand-rolled `Decidable` instance so that `decide` can
discharge universally-quantified statements over `G`.
-/

instance decideForall (P : G → Prop) [DecidablePred P] : Decidable (∀ g : G, P g) :=
  decidable_of_iff (∀ i : I9, ∀ j : I3, P ⟨i, j⟩)
    ⟨fun h ⟨i, j⟩ => h i j, fun h i j => h ⟨i, j⟩⟩

/-! ### Named elements -/

/-- The order-9 generator. -/
def a : G := ⟨1, 0⟩
/-- The order-3 generator with `b⁻¹·a·b = a^4`. -/
def b : G := ⟨0, 1⟩
/-- The "other" generator from Doyle's symmetric description, `c = b·a⁻¹`. -/
def c : G := ⟨2, 1⟩

/-! ### Convention checks: Doyle's defining relations hold in this model. -/

/-- Group identity is two-sided. -/
theorem mul_one' (g : G) : g * 1 = g := by revert g; decide
theorem one_mul' (g : G) : 1 * g = g := by revert g; decide

/-- `a` has order 9. -/
theorem a_pow9 : a * a * a * a * a * a * a * a * a = 1 := by decide

/-- `b` has order 3. -/
theorem b_pow3 : b * b * b = 1 := by decide

/-- The convention-pinning Doyle relation `b⁻¹ · a · b = a^4`. -/
theorem b_inv_a_b : b⁻¹ * a * b = a * a * a * a := by decide

/-- `c = b · a⁻¹`. -/
theorem c_eq_b_a_inv : c = b * a⁻¹ := by decide

/-- `c` has order 9. -/
theorem c_pow9 : c * c * c * c * c * c * c * c * c = 1 := by decide

/-- `c^3 = a⁻³`. -/
theorem c_cubed : c * c * c = a⁻¹ * a⁻¹ * a⁻¹ := by decide

/-- The symmetric Doyle relation `c⁻¹ · a · c = a^4`. -/
theorem c_inv_a_c : c⁻¹ * a * c = a * a * a * a := by decide

/-- The symmetric Doyle relation `a⁻¹ · c · a = c^4`. -/
theorem a_inv_c_a : a⁻¹ * c * a = c * c * c * c := by decide

/-- Inverses are two-sided. -/
theorem inv_mul_self (g : G) : g⁻¹ * g = 1 := by revert g; decide

theorem mul_inv_self (g : G) : g * g⁻¹ = 1 := by revert g; decide

/-- Multiplication is associative. -/
theorem mul_assoc' (x y z : G) : (x * y) * z = x * (y * z) := by
  revert x y z; native_decide

/-! ### Cancellation laws (useful below) -/

theorem mul_left_cancel (h x y : G) (e : h * x = h * y) : x = y := by
  have : h⁻¹ * (h * x) = h⁻¹ * (h * y) := by rw [e]
  rw [← mul_assoc', ← mul_assoc', inv_mul_self, one_mul'] at this
  rw [one_mul'] at this
  exact this

theorem mul_right_cancel (h x y : G) (e : x * h = y * h) : x = y := by
  have : (x * h) * h⁻¹ = (y * h) * h⁻¹ := by rw [e]
  rw [mul_assoc', mul_inv_self, mul_one', mul_assoc', mul_inv_self, mul_one'] at this
  exact this

/-! ### The Cayley graph

`S = K ∪ K⁻¹` where `K = {a, c}`.  The four elements are distinct and `1 ∉ S`.
-/

/-- The symmetric generating set, in explicit `(i, j)` form to avoid any
ambiguity. -/
def S : List G := [⟨1, 0⟩, ⟨2, 1⟩, ⟨8, 0⟩, ⟨1, 2⟩]
                  --   a,     c,     a⁻¹,    c⁻¹

theorem S_eq : S = [a, c, a⁻¹, c⁻¹] := by decide

/-- `S` is symmetric: `s ∈ S` iff `s⁻¹ ∈ S`. -/
theorem S_symm (s : G) : s ∈ S ↔ s⁻¹ ∈ S := by
  revert s; decide

/-- `1 ∉ S` -- the Cayley graph has no self-loops. -/
theorem one_notMem_S : (1 : G) ∉ S := by decide

/-- The Cayley graph adjacency. -/
def Adj (u v : G) : Prop := ∃ s ∈ S, v = u * s

instance : DecidableRel Adj := fun u v => by
  unfold Adj; infer_instance

@[simp] theorem adj_iff (u v : G) : Adj u v ↔ ∃ s ∈ S, v = u * s := Iff.rfl

/-- Adjacency is symmetric (because `S = S⁻¹`). -/
theorem Adj.symm {u v : G} : Adj u v → Adj v u := by
  rintro ⟨s, hs, rfl⟩
  refine ⟨s⁻¹, ?_, ?_⟩
  · exact (S_symm s).mp hs
  · rw [mul_assoc', mul_inv_self, mul_one']

/-- Adjacency is irreflexive (because `1 ∉ S`). -/
theorem Adj.irrefl (u : G) : ¬ Adj u u := by
  rintro ⟨s, hs, e⟩
  apply one_notMem_S
  have : u * s = u * 1 := by rw [mul_one']; exact e.symm
  have hs1 : s = 1 := mul_left_cancel u s 1 this
  rw [← hs1]; exact hs

/-! ### Graph automorphisms -/

/-- `f` is bijective.  Local definition to avoid depending on Mathlib. -/
def Bijective (f : G → G) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- A graph automorphism of the Cayley graph is a bijection of `G` preserving
adjacency.  Adjacency-preservation is stated symmetrically so that the inverse
is automatically also an automorphism. -/
structure IsAut (f : G → G) : Prop where
  bij    : Bijective f
  preserves : ∀ u v : G, Adj u v ↔ Adj (f u) (f v)

/-- Composition of automorphisms. -/
theorem IsAut.comp {f g : G → G} (hf : IsAut f) (hg : IsAut g) : IsAut (f ∘ g) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y h
    exact hg.bij.1 _ _ (hf.bij.1 _ _ h)
  · intro y
    obtain ⟨x, hx⟩ := hf.bij.2 y
    obtain ⟨z, hz⟩ := hg.bij.2 x
    exact ⟨z, by simp [Function.comp]; rw [hz]; exact hx⟩
  · intro u v; simp only [Function.comp]
    rw [hg.preserves u v, hf.preserves (g u) (g v)]

/-! ### Left translation is an automorphism -/

/-- Left translation by `h`. -/
def lmul (h : G) : G → G := fun g => h * g

theorem lmul_bijective (h : G) : Bijective (lmul h) := by
  refine ⟨?_, ?_⟩
  · intro x y e
    exact mul_left_cancel h x y e
  · intro y
    refine ⟨h⁻¹ * y, ?_⟩
    unfold lmul
    rw [← mul_assoc', mul_inv_self, one_mul']

/-- Left translation preserves Cayley adjacency. -/
theorem lmul_preserves_adj (h u v : G) : Adj u v ↔ Adj (lmul h u) (lmul h v) := by
  unfold Adj lmul
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, by rw [mul_assoc']⟩
  · rintro ⟨s, hs, e⟩
    refine ⟨s, hs, ?_⟩
    rw [mul_assoc'] at e
    exact mul_left_cancel h _ _ e

theorem lmul_isAut (h : G) : IsAut (lmul h) :=
  ⟨lmul_bijective h, lmul_preserves_adj h⟩

/-! ### Vertex transitivity -/

/-- The Cayley graph is vertex-transitive: for any `u, v`, there is an
automorphism mapping `u` to `v`. -/
theorem vertexTransitive (u v : G) : ∃ f : G → G, IsAut f ∧ f u = v :=
  ⟨lmul (v * u⁻¹), lmul_isAut _, by
    unfold lmul
    rw [mul_assoc', inv_mul_self, mul_one']⟩

/-! ### The "a ↔ c" group automorphism σ

`σ` is the group automorphism of `G` induced by swapping the generators
`a` and `c`.  Since `b = c · a`, we have `σ(b) = a · c = (3, 1)`.  We define
`σ` as a 27-entry table by case analysis on `(i.val, j.val)`, then verify
*by* `native_decide` that it is a multiplicative homomorphism (and indeed
an involution).

The values come from `σ((i, j)) = c^i · (a·c)^j`, evaluated in the concrete
model.  The proof that this is the unique extension is encoded by the
hom-check below; we don't need to derive the table from first principles in
Lean.
-/

def σ (g : G) : G :=
  match g.i.val, g.j.val with
  | 0, 0 => ⟨0, 0⟩
  | 1, 0 => ⟨2, 1⟩
  | 2, 0 => ⟨7, 2⟩
  | 3, 0 => ⟨6, 0⟩
  | 4, 0 => ⟨8, 1⟩
  | 5, 0 => ⟨4, 2⟩
  | 6, 0 => ⟨3, 0⟩
  | 7, 0 => ⟨5, 1⟩
  | 8, 0 => ⟨1, 2⟩
  | 0, 1 => ⟨3, 1⟩
  | 1, 1 => ⟨5, 2⟩
  | 2, 1 => ⟨1, 0⟩
  | 3, 1 => ⟨0, 1⟩
  | 4, 1 => ⟨2, 2⟩
  | 5, 1 => ⟨7, 0⟩
  | 6, 1 => ⟨6, 1⟩
  | 7, 1 => ⟨8, 2⟩
  | 8, 1 => ⟨4, 0⟩
  | 0, 2 => ⟨6, 2⟩
  | 1, 2 => ⟨8, 0⟩
  | 2, 2 => ⟨4, 1⟩
  | 3, 2 => ⟨3, 2⟩
  | 4, 2 => ⟨5, 0⟩
  | 5, 2 => ⟨1, 1⟩
  | 6, 2 => ⟨0, 2⟩
  | 7, 2 => ⟨2, 0⟩
  | 8, 2 => ⟨7, 1⟩
  | _, _ => g    -- unreachable since `g.i.val < 9` and `g.j.val < 3`

/-- σ swaps `a` and `c`. -/
theorem σ_a : σ a = c := by decide
theorem σ_c : σ c = a := by decide
/-- σ fixes the identity. -/
theorem σ_one : σ 1 = 1 := by decide
/-- σ is an involution. -/
theorem σ_invol (g : G) : σ (σ g) = g := by revert g; decide
/-- σ is a multiplicative homomorphism. -/
theorem σ_hom (x y : G) : σ (x * y) = σ x * σ y := by
  revert x y; native_decide
/-- σ maps S into S. -/
theorem σ_S (s : G) (h : s ∈ S) : σ s ∈ S := by
  revert s h; decide

theorem σ_bijective : Bijective σ := by
  refine ⟨?_, ?_⟩
  · intro x y h
    have : σ (σ x) = σ (σ y) := by rw [h]
    rw [σ_invol, σ_invol] at this
    exact this
  · intro y
    exact ⟨σ y, σ_invol y⟩

theorem σ_preserves_adj (u v : G) : Adj u v ↔ Adj (σ u) (σ v) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨σ s, σ_S s hs, σ_hom u s⟩
  · rintro ⟨s, hs, e⟩
    refine ⟨σ s, σ_S s hs, ?_⟩
    have h2 : σ (σ v) = σ (σ u * s) := by rw [e]
    rw [σ_hom, σ_invol, σ_invol] at h2
    exact h2

theorem σ_isAut : IsAut σ := ⟨σ_bijective, σ_preserves_adj⟩

/-! ### Edge transitivity

Edges are unordered pairs `{u, v}` with `v = u·s` for some `s ∈ S`.  Two
edges can be mapped to one another by composing:

* a left-translation `L_{u₁⁻¹}` putting one endpoint at the identity,
* a "type-changer" `φ` chosen from `{id, σ, L_{s₁⁻¹}, σ ∘ L_{s₁⁻¹}}`,
* a left-translation `L_{u₂}` putting the identity at the new base.
-/

private theorem S_cases (s : G) (h : s ∈ S) :
    s = a ∨ s = c ∨ s = ⟨8, 0⟩ ∨ s = ⟨1, 2⟩ := by
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

/-- Identity is a graph automorphism (used in the edge-transitivity case
where the two edges already match). -/
theorem id_isAut : IsAut (id : G → G) := by
  refine ⟨⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩, fun _ _ => Iff.rfl⟩

/-- Helper: composition of two automorphisms. -/
private theorem comp2_isAut {f g : G → G} (hf : IsAut f) (hg : IsAut g) :
    IsAut (fun x => f (g x)) := by
  have : (fun x => f (g x)) = f ∘ g := rfl
  rw [this]; exact hf.comp hg

private theorem comp3_isAut {f g h : G → G} (hf : IsAut f) (hg : IsAut g) (hh : IsAut h) :
    IsAut (fun x => f (g (h x))) := by
  have : (fun x => f (g (h x))) = f ∘ g ∘ h := rfl
  rw [this]; exact hf.comp (hg.comp hh)

/-- Edge transitivity (unordered form): for any two adjacent pairs there is
a graph automorphism mapping one (unordered) edge to the other. -/
theorem edgeTransitive (u₁ v₁ u₂ v₂ : G) (h1 : Adj u₁ v₁) (h2 : Adj u₂ v₂) :
    ∃ f : G → G, IsAut f ∧
      ((f u₁ = u₂ ∧ f v₁ = v₂) ∨ (f u₁ = v₂ ∧ f v₁ = u₂)) := by
  obtain ⟨s₁, hs₁, rfl⟩ := h1
  obtain ⟨s₂, hs₂, rfl⟩ := h2
  -- We will construct `f = (lmul u₂) ∘ φ ∘ (lmul u₁⁻¹)` where `φ` depends
  -- on (s₁, s₂).  After translation, the question is reduced to
  --   ∃ φ aut, {φ 1, φ s₁} = {1, s₂}      (as unordered pairs).
  -- The 16 cases below provide a φ for each (s₁, s₂) ∈ S × S.
  suffices h : ∃ φ : G → G, IsAut φ ∧
      ((φ 1 = 1 ∧ φ s₁ = s₂) ∨ (φ 1 = s₂ ∧ φ s₁ = 1)) by
    obtain ⟨φ, hφ, hφedge⟩ := h
    refine ⟨fun g => u₂ * φ (u₁⁻¹ * g), ?_, ?_⟩
    · -- automorphism: lmul u₂ ∘ φ ∘ lmul u₁⁻¹
      exact comp3_isAut (lmul_isAut u₂) hφ (lmul_isAut u₁⁻¹)
    · -- compute images
      have e1 : u₁⁻¹ * u₁ = 1 := inv_mul_self u₁
      have e2 : u₁⁻¹ * (u₁ * s₁) = s₁ := by
        rw [← mul_assoc', e1, one_mul']
      rcases hφedge with ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
      · left
        refine ⟨?_, ?_⟩
        · simp only [e1, h1a, mul_one']
        · simp only [e2, h1b]
      · right
        refine ⟨?_, ?_⟩
        · simp only [e1, h2a]
        · simp only [e2, h2b, mul_one']
  -- Now the 16-case construction of φ.
  rcases S_cases s₁ hs₁ with rfl | rfl | rfl | rfl <;>
  rcases S_cases s₂ hs₂ with rfl | rfl | rfl | rfl
  -- 16 goals; in each, exhibit a φ as a composition of `id`, `σ`,
  -- `lmul a⁻¹`, `lmul a`, `lmul c⁻¹`, `lmul c`, possibly composed with `σ`.
  -- Each verification is by `decide`.
  -- (a, a)
  · exact ⟨id, id_isAut, Or.inl ⟨rfl, rfl⟩⟩
  -- (a, c)
  · refine ⟨σ, σ_isAut, Or.inl ⟨σ_one, σ_a⟩⟩
  -- (a, a⁻¹)
  · refine ⟨lmul a⁻¹, lmul_isAut _, Or.inr ⟨?_, ?_⟩⟩ <;> decide
  -- (a, c⁻¹)
  · refine ⟨fun g => σ (lmul a⁻¹ g),
      comp2_isAut σ_isAut (lmul_isAut _), Or.inr ⟨?_, ?_⟩⟩ <;> decide
  -- (c, a)
  · refine ⟨σ, σ_isAut, Or.inl ⟨σ_one, σ_c⟩⟩
  -- (c, c)
  · exact ⟨id, id_isAut, Or.inl ⟨rfl, rfl⟩⟩
  -- (c, a⁻¹)
  · refine ⟨fun g => σ (lmul c⁻¹ g),
      comp2_isAut σ_isAut (lmul_isAut _), Or.inr ⟨?_, ?_⟩⟩ <;> decide
  -- (c, c⁻¹)
  · refine ⟨lmul c⁻¹, lmul_isAut _, Or.inr ⟨?_, ?_⟩⟩ <;> decide
  -- (a⁻¹, a)
  · refine ⟨lmul a, lmul_isAut _, Or.inr ⟨?_, ?_⟩⟩ <;> decide
  -- (a⁻¹, c)
  · refine ⟨fun g => σ (lmul a g),
      comp2_isAut σ_isAut (lmul_isAut _), Or.inr ⟨?_, ?_⟩⟩ <;> decide
  -- (a⁻¹, a⁻¹)
  · exact ⟨id, id_isAut, Or.inl ⟨rfl, rfl⟩⟩
  -- (a⁻¹, c⁻¹)
  · refine ⟨σ, σ_isAut, Or.inl ⟨σ_one, ?_⟩⟩
    decide
  -- (c⁻¹, a)
  · refine ⟨fun g => σ (lmul c g),
      comp2_isAut σ_isAut (lmul_isAut _), Or.inr ⟨?_, ?_⟩⟩ <;> decide
  -- (c⁻¹, c)
  · refine ⟨lmul c, lmul_isAut _, Or.inr ⟨?_, ?_⟩⟩ <;> decide
  -- (c⁻¹, a⁻¹)
  · refine ⟨σ, σ_isAut, Or.inl ⟨σ_one, ?_⟩⟩
    decide
  -- (c⁻¹, c⁻¹)
  · exact ⟨id, id_isAut, Or.inl ⟨rfl, rfl⟩⟩

/-! ### Non-arc-transitivity (DEFERRED)

The hand-computed "radius-2 edge count" argument I attempted here was
INCORRECT: in this concrete `n = 3` model, `Adj (a * a) (a * c⁻¹)` is FALSE
(verified by `decide`), so the would-be "extra edge in N(a) \ {1}" does not
exist.  Both `N(a) \ {1}` and `N(a⁻¹) \ {1}` have zero internal edges, so
edge-count alone does not distinguish.

The correct obstruction is now being developed in `Holt/General.lean` for
the general n-parameter family.  When that framework is settled, the
specialization to `n = 3` will live there.

Until then, this file ships only vertex transitivity, edge transitivity, and
the `σ` swap automorphism for the n = 3 case.
-/

end G

end Holt
