/-
# Extraspecial.Basic — rank-`k` extraspecial Heisenberg-type group, definitions only

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`).

This is the rank-`k` "extraspecial" group `X(k, n)`: order `n^(1+2k)`, with `2k`
horizontal coordinates (`a i`, `c i` for `i : Fin k`) and one central coordinate
`z`, all in `Fin n`.  The multiplication is a `k`-fold Heisenberg with a shared
center.

This packet supplies only the basic *definitions* and a coordinatewise
extensionality lemma.  No associativity, no inverse, no group laws, no relators —
those are deferred to a later packet.
-/

namespace Extraspecial

/-- Coordinate vector that is `v` at index `i` and `0` elsewhere. -/
def single {k n : Nat} [NeZero n] (i : Fin k) (v : Fin n) : Fin k → Fin n :=
  fun j => if j = i then v else 0

/-- The rank-`k` extraspecial group `X k n`: horizontal coordinates `a i`, `c i`
(`i : Fin k`) and one central coordinate `z`, all in `Fin n`.  Order `n^(1+2k)`. -/
structure X (k n : Nat) where
  a : Fin k → Fin n
  c : Fin k → Fin n
  z : Fin n

/-- Coordinatewise extensionality. -/
@[ext] theorem X.ext {k n : Nat} {x y : X k n}
    (ha : x.a = y.a) (hc : x.c = y.c) (hz : x.z = y.z) : x = y := by
  cases x; cases y; cases ha; cases hc; cases hz; rfl

/-- Sum of `f i` over `i : Fin k` (fold over `List.finRange k`; no Mathlib). -/
def sumFin (k : Nat) (f : Fin k → Nat) : Nat :=
  ((List.finRange k).map f).foldr (· + ·) 0

/-- Identity element `(0, 0, 0)`. -/
def one (k n : Nat) [NeZero n] : X k n :=
  ⟨fun _ => 0, fun _ => 0, 0⟩

instance (k n : Nat) [NeZero n] : One (X k n) := ⟨one k n⟩

/-- Multiplication: horizontal coordinates add (mod `n`); the central coordinate
accumulates the symplectic pairing `Σ_i a_i · c'_i` plus the per-coordinate carries
`Σ_i carryA_i − Σ_i carryC_i` (the `a`-overflow raises the center, the `c`-overflow
lowers it — the balanced-minus convention giving `a_i^n = z`, `c_i^n = z⁻¹`). -/
instance (k n : Nat) [NeZero n] : Mul (X k n) where
  mul x y :=
    let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    let cross   := sumFin k (fun i => (x.a i).val * (y.c i).val)
    let carryA  := sumFin k (fun i => ((x.a i).val + (y.a i).val) / n)
    let carryC  := sumFin k (fun i => ((x.c i).val + (y.c i).val) / n)
    ⟨fun i => x.a i + y.a i,
     fun i => x.c i + y.c i,
     ⟨(x.z.val + y.z.val + cross + carryA + k * n - carryC) % n, Nat.mod_lt _ hn⟩⟩

/-- Central generator `z = (0, 0, 1)`. -/
def Z (k n : Nat) [NeZero n] : X k n := ⟨fun _ => 0, fun _ => 0, 1⟩

/-- Positive `a`-generator in block `i`: `a_i = (e_i, 0, 0)`. -/
def A {k n : Nat} [NeZero n] (i : Fin k) : X k n := ⟨single i 1, fun _ => 0, 0⟩

/-- Positive `c`-generator in block `i`: `c_i = (0, e_i, 0)`. -/
def C {k n : Nat} [NeZero n] (i : Fin k) : X k n := ⟨fun _ => 0, single i 1, 0⟩

/-- The 4k directed black generators: `Ap i`/`Am i` = `a_i^{±1}`, `Cp i`/`Cm i` = `c_i^{±1}`. -/
inductive Step (k : Nat)
  | Ap : Fin k → Step k
  | Am : Fin k → Step k
  | Cp : Fin k → Step k
  | Cm : Fin k → Step k

/-- Horizontal projection: forget the central coordinate. -/
def proj {k n : Nat} (x : X k n) : (Fin k → Fin n) × (Fin k → Fin n) := (x.a, x.c)

end Extraspecial
