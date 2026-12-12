/-
# Holt.General — local framework for the class-2 nilpotent Cayley graph

Following Codex's pivot to the **infinite** universal cover, we work in the
free class-2 nilpotent group `H = ℤ³` with multiplication

    `(i, j, k) · (i', j', k') = (i+i', j+j', k+k' - j·i')`,

i.e. the integer Heisenberg group.  Distinguished elements:

    a := (1, 0, 0)      c := (0, 1, 0)      z := [a, c] = (0, 0, 1)
    a⁻¹ = (-1, 0, 0)    c⁻¹ = (0, -1, 0)    z⁻¹ = (0, 0, -1)

Generating set for the Cayley graph: `S = {a, c, a⁻¹, c⁻¹}`.  Adjacency:
`Adj x y` iff `y = x · s` for some `s ∈ S`.

In this group there are **no** finite-order torsion relations.  The
relations `a^n = z` and `c^n = z⁻¹` that Codex's earlier framing mentioned
turn out (when combined with `z` central and `[a, c] = z`) to imply
`z^n = 1`, so adding them forces a finite quotient of order `n³`.  For the
local obstruction the right object to work in is the free group `H`; the
finite quotient `G_n := H / ⟨ (n, 0, -1), (0, n, 1) ⟩` is treated by a
transfer lemma.

The main mathematical aim of this pass: set up the **rooted-ball
obstruction** framework — radius-`R` ball around the identity, partial
graph automorphism on the ball, and the statement that no partial
automorphism sends `a` to `a⁻¹`.  The actual nonexistence proof (for an
appropriate `R`) is **deferred**.
-/

namespace Holt.General

/-- An element of the integer Heisenberg group `H = ℤ³`. -/
structure H where
  i : Int
  j : Int
  k : Int
deriving DecidableEq, Repr, Inhabited

namespace H

instance : One H := ⟨⟨0, 0, 0⟩⟩

instance : Mul H where
  mul x y := ⟨x.i + y.i, x.j + y.j, x.k + y.k - x.j * y.i⟩

instance : Inv H where
  inv g := ⟨-g.i, -g.j, -g.k - g.j * g.i⟩

@[simp] theorem one_def : (1 : H) = ⟨0, 0, 0⟩ := rfl

@[simp] theorem mul_def (x y : H) :
    x * y = ⟨x.i + y.i, x.j + y.j, x.k + y.k - x.j * y.i⟩ := rfl

@[simp] theorem inv_def (g : H) :
    g⁻¹ = ⟨-g.i, -g.j, -g.k - g.j * g.i⟩ := rfl

/-! ### Distinguished elements -/

def a : H := ⟨1, 0, 0⟩
def c : H := ⟨0, 1, 0⟩
def z : H := ⟨0, 0, 1⟩
def aInv : H := ⟨-1, 0, 0⟩
def cInv : H := ⟨0, -1, 0⟩

/-! ### Group axioms (proved structurally — no mathlib needed) -/

theorem mul_one' (g : H) : g * 1 = g := by
  cases g; simp [mul_def, one_def]

theorem one_mul' (g : H) : 1 * g = g := by
  cases g; simp [mul_def, one_def]

theorem mul_inv_self (g : H) : g * g⁻¹ = 1 := by
  cases g
  rename_i i j k
  simp only [mul_def, inv_def, one_def, H.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · -- k + (-k - j*i) - j*(-i) = 0
    rw [Int.mul_neg]   -- j * (-i) = -(j * i)
    generalize j * i = p
    omega

theorem inv_mul_self (g : H) : g⁻¹ * g = 1 := by
  cases g
  rename_i i j k
  simp only [mul_def, inv_def, one_def, H.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · -- (-k - j*i) + k - (-j)*i = 0
    rw [Int.neg_mul]   -- (-j) * i = -(j * i)
    generalize j * i = p
    omega

theorem mul_assoc' (x y w : H) : (x * y) * w = x * (y * w) := by
  simp only [mul_def, H.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · exact Int.add_assoc _ _ _
  · exact Int.add_assoc _ _ _
  · -- k-coords: (x.k + y.k - x.j * y.i) + w.k - (x.j + y.j) * w.i
    --        = x.k + (y.k + w.k - y.j * w.i) - x.j * (y.i + w.i)
    rw [Int.add_mul, Int.mul_add]
    generalize x.j * y.i = p
    generalize x.j * w.i = q
    generalize y.j * w.i = r
    omega

theorem mul_left_cancel (h x y : H) (e : h * x = h * y) : x = y := by
  have step : h⁻¹ * (h * x) = h⁻¹ * (h * y) := by rw [e]
  rw [← mul_assoc', ← mul_assoc', inv_mul_self, one_mul', one_mul'] at step
  exact step

/-! ### The Cayley graph: generating set, adjacency, step functions -/

/-- The symmetric generating set `S = {a, c, a⁻¹, c⁻¹}`. -/
def S : List H := [a, c, aInv, cInv]

/-- Cayley graph adjacency. -/
def Adj (u v : H) : Prop := ∃ s ∈ S, v = u * s

instance : DecidableRel Adj := fun _ _ => by
  unfold Adj; infer_instance

/-- Right-multiplication by `a` (step along generator `a`). -/
def stepA (g : H) : H := ⟨g.i + 1, g.j, g.k - g.j⟩
def stepC (g : H) : H := ⟨g.i, g.j + 1, g.k⟩
def stepAinv (g : H) : H := ⟨g.i - 1, g.j, g.k + g.j⟩
def stepCinv (g : H) : H := ⟨g.i, g.j - 1, g.k⟩

@[simp] theorem stepA_eq (g : H) : g * a = stepA g := by
  simp [mul_def, a, stepA]
@[simp] theorem stepC_eq (g : H) : g * c = stepC g := by
  simp [mul_def, c, stepC]
@[simp] theorem stepAinv_eq (g : H) : g * aInv = stepAinv g := by
  simp [mul_def, aInv, stepAinv]
  generalize g.j * (-1) = p
  · omega
@[simp] theorem stepCinv_eq (g : H) : g * cInv = stepCinv g := by
  simp [mul_def, cInv, stepCinv]
  generalize g.j * 0 = p
  · omega

/-! ### Words and the rooted ball -/

/-- A word over the generating set is a list of generators in `S`. -/
abbrev Word := List H

/-- The endpoint, starting from `1`, of multiplying a word's letters. -/
def wordEnd : Word → H
  | [] => 1
  | s :: rest => s * wordEnd rest

/-- A word is "valid" if every letter is in `S`. -/
def Word.valid (w : Word) : Prop := ∀ s ∈ w, s ∈ S
instance (w : Word) : Decidable (Word.valid w) := by unfold Word.valid; infer_instance

/-- Membership in the rooted ball of radius `R` around `1`. -/
def InBall (R : Nat) (g : H) : Prop :=
  ∃ w : Word, w.length ≤ R ∧ w.valid ∧ wordEnd w = g

/-- Identity is in every ball. -/
theorem inBall_one (R : Nat) : InBall R 1 :=
  ⟨[], Nat.zero_le R, by simp [Word.valid], rfl⟩

/-- `a` is in every ball of radius ≥ 1. -/
theorem inBall_a {R : Nat} (h : 1 ≤ R) : InBall R a := by
  refine ⟨[a], h, ?_, ?_⟩
  · intro s hs; simp [S] at *
    rcases hs with rfl
    left; rfl
  · show a * wordEnd [] = a
    simp [wordEnd]

/-- `a⁻¹` is in every ball of radius ≥ 1. -/
theorem inBall_aInv {R : Nat} (h : 1 ≤ R) : InBall R aInv := by
  refine ⟨[aInv], h, ?_, ?_⟩
  · intro s hs; simp [S] at *
    rcases hs with rfl
    right; right; left; rfl
  · show aInv * wordEnd [] = aInv
    simp [wordEnd]

/-! ### Rooted-ball partial automorphisms

A `RootedBallAut R` is a permutation of the radius-`R` ball that fixes the
identity and preserves Cayley adjacency between vertices BOTH of which are
in the ball.  It says nothing about behaviour outside the ball.

(We package it as a `Prop`-valued structure for ease of statement.  A
concrete search would unfold this and enumerate candidate functions.)
-/

structure RootedBallAut (R : Nat) where
  φ          : H → H
  fix_one    : φ (1 : H) = 1
  in_ball    : ∀ g, InBall R g → InBall R (φ g)
  inj_on     : ∀ x y, InBall R x → InBall R y → φ x = φ y → x = y
  surj_on    : ∀ y, InBall R y → ∃ x, InBall R x ∧ φ x = y
  preserves  : ∀ u v, InBall R u → InBall R v → (Adj u v ↔ Adj (φ u) (φ v))

/-- The obstruction predicate.  We have `NoArcReversal` if for some radius
`R ≥ 2`, no rooted-ball automorphism sends `a` to `a⁻¹`. -/
def NoArcReversal : Prop :=
  ∃ R : Nat, R ≥ 2 ∧ ∀ φ : RootedBallAut R, φ.φ a ≠ aInv

/-! ### Transfer to finite quotients (architecture only)

A finite quotient `G_n` is `H` modulo the central torsion `(n, 0, -1)` and
`(0, n, 1)`.  If the quotient map is injective on the radius-`R` ball and
preserves adjacency on the ball, then the obstruction `NoArcReversal`
transfers: no rooted-ball automorphism of the quotient ball sends `a` to
`a⁻¹`, hence the quotient Cayley graph is not arc-transitive.

For `n ≥ 5` (and an appropriate `R`), the relevant ball elements have
`|k| ≤ ((n-1))^2 / 2` or so — well within range to avoid any new
identifications from `z^n = 1`.  We do not formalise the radius-vs-`n`
bound in this pass.
-/

/-- Statement of the transfer lemma (proof deferred). -/
theorem notArcTransitive_of_NoArcReversal :
    NoArcReversal →
    -- A full statement requires defining the finite quotient and its Cayley
    -- graph.  For this pass we only mark the place.
    True := fun _ => trivial

/-! ### The `a ↔ c` swap automorphism σ

Closed-form: `σ((i, j, k)) = (j, i, -k - i·j)`.

This swaps `a` and `c` and sends `z` to `z⁻¹`.  Concretely an automorphism
of the integer Heisenberg group (proved structurally below).
-/

def σ (g : H) : H := ⟨g.j, g.i, -g.k - g.i * g.j⟩

@[simp] theorem σ_def (g : H) : σ g = ⟨g.j, g.i, -g.k - g.i * g.j⟩ := rfl

theorem σ_a : σ a = c := by simp [σ, a, c]
theorem σ_c : σ c = a := by simp [σ, a, c]
theorem σ_aInv : σ aInv = cInv := by simp [σ, aInv, cInv]
theorem σ_cInv : σ cInv = aInv := by simp [σ, aInv, cInv]
theorem σ_one : σ (1 : H) = 1 := by simp [σ, one_def]

theorem σ_invol (g : H) : σ (σ g) = g := by
  cases g with
  | mk i j k =>
    show (⟨i, j, -(-k - i*j) - j*i⟩ : H) = ⟨i, j, k⟩
    have hk : -(-k - i*j) - j*i = k := by
      rw [show j * i = i * j from Int.mul_comm j i]
      generalize i * j = p
      omega
    rw [hk]

theorem σ_hom (x y : H) : σ (x * y) = σ x * σ y := by
  cases x with
  | mk x_i x_j x_k =>
  cases y with
  | mk y_i y_j y_k =>
    show (⟨x_j + y_j, x_i + y_i, -(x_k + y_k - x_j * y_i) - (x_i + y_i) * (x_j + y_j)⟩ : H)
       = ⟨x_j + y_j, x_i + y_i, (-x_k - x_i * x_j) + (-y_k - y_i * y_j) - x_i * y_j⟩
    have hk : -(x_k + y_k - x_j * y_i) - (x_i + y_i) * (x_j + y_j)
              = (-x_k - x_i * x_j) + (-y_k - y_i * y_j) - x_i * y_j := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      rw [show y_i * x_j = x_j * y_i from Int.mul_comm y_i x_j]
      generalize x_j * y_i = p
      generalize x_i * x_j = q
      generalize x_i * y_j = r
      generalize y_i * y_j = s
      omega
    rw [hk]

theorem σ_S (s : H) (h : s ∈ S) : σ s ∈ S := by
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem σ_preserves_adj (u v : H) : Adj u v ↔ Adj (σ u) (σ v) := by
  unfold Adj
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨σ s, σ_S _ hs, σ_hom u s⟩
  · rintro ⟨s, hs, e⟩
    refine ⟨σ s, σ_S _ hs, ?_⟩
    have h2 : σ (σ v) = σ (σ u * s) := by rw [e]
    rw [σ_hom, σ_invol, σ_invol] at h2
    exact h2

/-! ### Sanity checks at a few specific elements -/

example : (σ a : H) = c := σ_a
example : (σ (σ a) : H) = a := by rw [σ_invol]

/-! ### The `a ↔ a⁻¹` "edge-reversing" automorphism τ

`τ` is induced by the free-Heisenberg generator-level map

    a  ↦  a⁻¹     c  ↦  c

Since `H` is the free class-2 nilpotent group on `{a, c}`, this extends to a
genuine group automorphism.  On the central commutator it sends
`z = [a, c] ↦ [a⁻¹, c] = z⁻¹`.

Closed form: `τ((i, j, k)) = (-i, j, -k)`.

If `τ` is a graph automorphism of the Cayley graph (which it is, see below),
then `τ` fixes `1` and sends `a` to `a⁻¹`.  Consequently the
**free-Heisenberg rooted-ball obstruction is impossible at every radius**:
the global automorphism `τ` restricts to a rooted-ball automorphism with
exactly the property we were trying to rule out.

This explains the empirical search result that `hasRootedBallReversal R`
was `true` at every `R ∈ {2, 3, 4}` tested.

The obstruction for the finite quotient `G_n` (with `n ≥ 5`) must use the
quotient relations `a^n = z`, `c^n = z⁻¹`:  the map `a ↦ a⁻¹, c ↦ c`
sends `a^n = z` to `a^(-n) = z`, i.e. `z = z`, which is fine, but it
sends `c^n = z⁻¹` to `c^n = z`, i.e. `z⁻¹ = z` — equivalent to `z^2 = 1`.
For `n ≥ 5` and the central-extension structure of `G_n`, `z^2 ≠ 1` (z has
order `n`), so `τ` does NOT descend to `G_n`.  This is the obstruction in
the quotient.
-/

def τ (g : H) : H := ⟨-g.i, g.j, -g.k⟩

@[simp] theorem τ_def (g : H) : τ g = ⟨-g.i, g.j, -g.k⟩ := rfl

theorem τ_one : (τ (1 : H)) = 1 := by simp [τ, one_def]
theorem τ_a : (τ a : H) = aInv := by simp [τ, a, aInv]
theorem τ_aInv : (τ aInv : H) = a := by simp [τ, a, aInv]
theorem τ_c : (τ c : H) = c := by simp [τ, c]
theorem τ_cInv : (τ cInv : H) = cInv := by simp [τ, cInv]

theorem τ_invol (g : H) : τ (τ g) = g := by
  cases g with
  | mk i j k => simp [τ]

theorem τ_hom (x y : H) : τ (x * y) = τ x * τ y := by
  cases x with
  | mk x_i x_j x_k =>
  cases y with
  | mk y_i y_j y_k =>
    show (⟨-(x_i + y_i), x_j + y_j, -(x_k + y_k - x_j * y_i)⟩ : H)
       = ⟨(-x_i) + (-y_i), x_j + y_j, (-x_k) + (-y_k) - x_j * (-y_i)⟩
    -- Components:
    -- i:  -(x_i + y_i)  vs  (-x_i) + (-y_i)   ✓ (omega)
    -- j:  x_j + y_j   vs   x_j + y_j           ✓ (rfl)
    -- k:  -(x_k + y_k - x_j*y_i)  vs  (-x_k) + (-y_k) - x_j*(-y_i)
    --     = -x_k - y_k + x_j*y_i   vs   -x_k - y_k + x_j*y_i        ✓
    have hi : -(x_i + y_i) = (-x_i) + (-y_i) := by omega
    have hk : -(x_k + y_k - x_j * y_i) = (-x_k) + (-y_k) - x_j * (-y_i) := by
      rw [Int.mul_neg]
      generalize x_j * y_i = p
      omega
    rw [hi, hk]

theorem τ_S (s : H) (h : s ∈ S) : τ s ∈ S := by
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem τ_preserves_adj (u v : H) : Adj u v ↔ Adj (τ u) (τ v) := by
  unfold Adj
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨τ s, τ_S _ hs, τ_hom u s⟩
  · rintro ⟨s, hs, e⟩
    refine ⟨τ s, τ_S _ hs, ?_⟩
    have h2 : τ (τ v) = τ (τ u * s) := by rw [e]
    rw [τ_hom, τ_invol, τ_invol] at h2
    exact h2

/-- Headline corollary: the integer Heisenberg Cayley graph DOES have a
graph automorphism that fixes `1` and sends `a` to `a⁻¹`.  This rules out
the rooted-ball obstruction approach for `H` itself. -/
theorem freeHeisenberg_has_arc_reversal :
    ∃ f : H → H,
      (∀ u v, Adj u v ↔ Adj (f u) (f v))      -- preserves adjacency
      ∧ f (1 : H) = 1                          -- fixes identity
      ∧ f a = aInv                             -- reverses `a`-edge
      ∧ Function.LeftInverse f f               -- (involution implies bijection)
    := ⟨τ, τ_preserves_adj, τ_one, τ_a, τ_invol⟩

end H

end Holt.General
