import Extraspecial.Algebra

/-!
# Extraspecial.Graph — the rank-`k` black graph and its automorphisms

Self-contained.  No Mathlib (core Lean 4 only).

This packet is the rank-`k` generalization of the rank-1 `Heisenberg.Q.BlackAut`
scaffolding (`Heisenberg/Aut.lean`).  It introduces:

* `blackAdjP k n` — the **black (Cayley) adjacency** relation on `X k n`: `q` is
  `p` followed by one directed generator `evalStep s` (`s : Step k`);
* `BlackAut k n` — the bundled type of **black-graph automorphisms**: a self-map of
  `X k n` with a two-sided inverse preserving `blackAdjP` in both directions;
* the basic API: the `CoeFun` instance making `φ x` mean `φ.toFun x`, the
  `IsRooted` predicate (fixes the identity `1 : X k n`), injectivity / surjectivity
  derived from the two inverse laws, and the identity automorphism together with
  its rootedness.

This is the structural layer only.  Left-translation automorphisms and any
symmetry automorphisms are handled in later packets.
-/

namespace Extraspecial

/-- Black (Cayley) adjacency: `q` is `p` followed by one directed generator. -/
def blackAdjP (k n : Nat) [NeZero n] (p q : X k n) : Prop :=
  ∃ s : Step k, q = p * evalStep s

/-- A black-graph automorphism of `X k n`: a bijection preserving black adjacency. -/
structure BlackAut (k n : Nat) [NeZero n] where
  toFun : X k n → X k n
  invFun : X k n → X k n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_black : ∀ p q, blackAdjP k n p q ↔ blackAdjP k n (toFun p) (toFun q)

/-- Apply a `BlackAut` directly: `φ x` means `φ.toFun x`. -/
instance (k n : Nat) [NeZero n] : CoeFun (BlackAut k n) (fun _ => X k n → X k n) :=
  ⟨BlackAut.toFun⟩

/-- A black-graph automorphism is *rooted* if it fixes the identity vertex. -/
def IsRooted {k n : Nat} [NeZero n] (φ : BlackAut k n) : Prop := φ.toFun (1 : X k n) = 1

/-- A `BlackAut` is injective: its left inverse `invFun` reconstructs the argument. -/
theorem BlackAut.injective {k n : Nat} [NeZero n] (φ : BlackAut k n) {x y : X k n}
    (h : φ.toFun x = φ.toFun y) : x = y :=
  calc x = φ.invFun (φ.toFun x) := (φ.left_inv x).symm
    _ = φ.invFun (φ.toFun y) := by rw [h]
    _ = y := φ.left_inv y

/-- A `BlackAut` is surjective: `invFun y` is a preimage of `y`. -/
theorem BlackAut.surjective {k n : Nat} [NeZero n] (φ : BlackAut k n) (y : X k n) :
    ∃ x, φ.toFun x = y := ⟨φ.invFun y, φ.right_inv y⟩

/-- The identity automorphism. -/
def idAut (k n : Nat) [NeZero n] : BlackAut k n where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_black := fun _ _ => Iff.rfl

/-- The identity automorphism is rooted: it fixes `1 : X k n`. -/
theorem idAut_rooted (k n : Nat) [NeZero n] : IsRooted (idAut k n) := rfl

end Extraspecial
