/-
# Heisenberg.Q — finite Heisenberg quotient `Q_n`

Self-contained.  No Mathlib.  Core Lean 4 only (no `Fintype`).

`Q n` is a concrete model of the finite Heisenberg quotient on `Fin n` triples.
This phase ships:

  * the carry-aware multiplication (authorized formula, signs fixed),
  * distinguished elements `one, a, c, z`,
  * a finite `pow`, an `allQ n` enumeration, and an inverse search,
  * a single `Bool`-valued `checkAll n` bundling nine relation checks,
  * `native_decide` proofs that `checkAll n = true` for `n = 5,6,7,8`.

No graph-theoretic structure is defined here.  Universal checks are
phrased as `Bool` (via `List.all`/`List.any` over `List.finRange`) and
discharged with `native_decide`, mirroring `Holt/Basic.lean`.

`NeZero n` supplies `0 < n` (needed for `Nat.mod_lt` and the `Fin n`
numerals `0`, `1`).  At the concrete `n ∈ {5,6,7,8}` of the check
theorems, `NeZero n` is synthesized automatically.
-/

namespace Heisenberg

structure Q (n : Nat) where
  i : Fin n
  j : Fin n
  k : Fin n
deriving DecidableEq, Repr

namespace Q

variable {n : Nat}

instance : BEq (Q n) := ⟨fun x y => decide (x = y)⟩

/-- `0 < n` from `NeZero n`. -/
theorem pos_of_neZero (n : Nat) [NeZero n] : 0 < n :=
  Nat.pos_of_ne_zero (NeZero.ne n)

/-! ### Multiplication (authorized carry formula — signs fixed)

```
Iraw   = x.i + y.i
Jraw   = x.j + y.j
carryA = Iraw / n
carryC = Jraw / n
I      = Iraw % n
J      = Jraw % n
K      = (x.k + y.k + x.i * y.j + carryA + n - carryC) % n
```
-/

instance [NeZero n] : Mul (Q n) where
  mul x y :=
    let hn : 0 < n := pos_of_neZero n
    let Iraw := x.i.val + y.i.val
    let Jraw := x.j.val + y.j.val
    let carryA := Iraw / n
    let carryC := Jraw / n
    ⟨⟨Iraw % n, Nat.mod_lt _ hn⟩,
     ⟨Jraw % n, Nat.mod_lt _ hn⟩,
     ⟨(x.k.val + y.k.val + x.i.val * y.j.val + carryA + n - carryC) % n,
       Nat.mod_lt _ hn⟩⟩

/-- Multiplication on `.val`-level (the same numbers as `mul`, exposed for
checks/inspection). -/
@[simp] theorem mul_i [NeZero n] (x y : Q n) :
    (x * y).i.val = (x.i.val + y.i.val) % n := rfl
@[simp] theorem mul_j [NeZero n] (x y : Q n) :
    (x * y).j.val = (x.j.val + y.j.val) % n := rfl
@[simp] theorem mul_k [NeZero n] (x y : Q n) :
    (x * y).k.val =
      (x.k.val + y.k.val + x.i.val * y.j.val
        + (x.i.val + y.i.val) / n + n - (x.j.val + y.j.val) / n) % n := rfl

/-! ### Distinguished elements -/

def one (n : Nat) [NeZero n] : Q n := ⟨0, 0, 0⟩
def a (n : Nat) [NeZero n] : Q n := ⟨1, 0, 0⟩
def c (n : Nat) [NeZero n] : Q n := ⟨0, 1, 0⟩
def z (n : Nat) [NeZero n] : Q n := ⟨0, 0, 1⟩

/-! ### Finite power (repeated `mul`) -/

def pow [NeZero n] (g : Q n) : Nat → Q n
  | 0     => one n
  | m + 1 => g * pow g m

/-! ### Enumeration of all elements -/

/-- All triples over `Fin n`. -/
def allQ (n : Nat) : List (Q n) :=
  (List.finRange n).flatMap (fun i =>
    (List.finRange n).flatMap (fun j =>
      (List.finRange n).map (fun k => ⟨i, j, k⟩)))

/-! ### Inverse via search

`inv? g` returns the first `x ∈ allQ` with `mul g x = one`, or `none`.
`inv g` is the `getD`-defaulted total version (default `one`); when the
inverse exists — proved by check 2 — `inv g` is the true inverse. -/

def inv? [NeZero n] (g : Q n) : Option (Q n) :=
  (allQ n).find? (fun x => g * x == one n)

def inv [NeZero n] (g : Q n) : Q n := (inv? g).getD (one n)

/-! ### Executable `Bool` checks -/

/-- 1. Two-sided identity. -/
def checkIdentity (n : Nat) [NeZero n] : Bool :=
  (allQ n).all (fun x => (one n * x == x) && (x * one n == x))

/-- 2. Unique two-sided inverse: each `x` has exactly one right inverse `y`
(`mul x y = one`), and that `y` also satisfies `mul y x = one`. -/
def checkInverse (n : Nat) [NeZero n] : Bool :=
  (allQ n).all (fun x =>
    let rinvs := (allQ n).filter (fun y => x * y == one n)
    match rinvs with
    | [y] => y * x == one n
    | _   => false)

/-- 3. Associativity. -/
def checkAssoc (n : Nat) [NeZero n] : Bool :=
  (allQ n).all (fun x =>
    (allQ n).all (fun y =>
      (allQ n).all (fun z =>
        (x * y) * z == x * (y * z))))

/-- 4. `z` has order exactly `n`: `pow z n = one` and `pow z m ≠ one` for
`0 < m < n`. -/
def checkZOrder (n : Nat) [NeZero n] : Bool :=
  (pow (z n) n == one n)
    && ((List.finRange n).all (fun m =>
          if 0 < m.val then pow (z n) m.val != one n else true))

/-- 5. `z` is central. -/
def checkZCentral (n : Nat) [NeZero n] : Bool :=
  (allQ n).all (fun x => z n * x == x * z n)

/-- 6. `pow a n = z`. -/
def checkAPow (n : Nat) [NeZero n] : Bool :=
  pow (a n) n == z n

/-- 7. `pow c n = zinv` (computed inverse of `z`). -/
def checkCPow (n : Nat) [NeZero n] : Bool :=
  pow (c n) n == inv (z n)

/-- 8. `mul a c = mul (mul c a) z`. -/
def checkRelACZ (n : Nat) [NeZero n] : Bool :=
  (a n * c n) == ((c n * a n) * z n)

/-- 9. Generator sanity: `a, ainv, c, cinv` are 4 distinct elements, none
equal to `one`. -/
def checkGenerators (n : Nat) [NeZero n] : Bool :=
  let ai := inv (a n)
  let ci := inv (c n)
  let gens := [a n, ai, c n, ci]
  -- pairwise distinct
  let distinct :=
    (a n != ai) && (a n != c n) && (a n != ci)
      && (ai != c n) && (ai != ci) && (c n != ci)
  -- none equal to `one`
  let nonId := gens.all (fun g => g != one n)
  distinct && nonId

/-- All nine checks combined. -/
def checkAll (n : Nat) [NeZero n] : Bool :=
  checkIdentity n
    && checkInverse n
    && checkAssoc n
    && checkZOrder n
    && checkZCentral n
    && checkAPow n
    && checkCPow n
    && checkRelACZ n
    && checkGenerators n

/-! ### Verification at `n = 5,6,7,8` -/

theorem check_Q5 : checkAll 5 = true := by native_decide
theorem check_Q6 : checkAll 6 = true := by native_decide
theorem check_Q7 : checkAll 7 = true := by native_decide
theorem check_Q8 : checkAll 8 = true := by native_decide

end Q

end Heisenberg
