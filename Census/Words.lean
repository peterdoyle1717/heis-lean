/-
# Census.Words — the word layer over `QC` (packet P2)

Self-contained over `Census.Basic` (no Mathlib, no `Fintype`, no
kernel-evaluation tactic).  Implements the G1-APPROVED P2 design
(consult `20260611-p2-words-g1-*`): black words, their evaluation in
`H` and in `QC P`, the eval bridge through `reduceC`, length-bounded
word/endpoint enumerations, the `Bool` word-distance predicates
(root and based), the based→root transport lemmas (the AllP shapes,
ported onto the `Census.Basic` group laws), and the based root-red
predicate `qRedPredAt`.

`Step`/`Word`/`wordsOfLength` mirror the frozen rank-1 shapes
(Heisenberg/WordMetric.lean and friends); they are re-declared here
because the frozen word files carry `native_decide` certificates,
which stay out of the `Census` build path (same import-isolation
pattern as `intToFinP`, documented in Census/Basic.lean).
-/

import Census.Basic

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### `BEq` (decide-based, as in the frozen `Q n`) -/

instance : BEq (QC P) := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq (QC P) where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-! ### Words and evaluation -/

/-- The four directed black generators. -/
inductive Step where
  | Ap | Am | Cp | Cm
deriving DecidableEq, Repr

/-- A black word. -/
abbrev Word := List Step

/-- Step evaluation in the integer cover `H`. -/
def evalStepH : Step → H
  | .Ap => H.A
  | .Am => H.A⁻¹
  | .Cp => H.C
  | .Cm => H.C⁻¹

/-- Word evaluation in `H` (frozen cons convention:
`eval (s :: w) = eval s * eval w`). -/
def evalWordH : Word → H
  | [] => 1
  | s :: w => evalStepH s * evalWordH w

/-- Step evaluation in the quotient. -/
def evalStepC (P : Shape) (s : Step) : QC P := reduceC P (evalStepH s)

/-- Word evaluation in the quotient (same cons convention). -/
def evalWordC (P : Shape) : Word → QC P
  | [] => 1
  | s :: w => evalStepC P s * evalWordC P w

/-- **The eval bridge**: quotient evaluation is the reduction of cover
evaluation.  Induction on the word via `reduceC_one`/`reduceC_mul`. -/
theorem evalWordC_eq (P : Shape) (w : Word) :
    evalWordC P w = reduceC P (evalWordH w) := by
  induction w with
  | nil => exact (reduceC_one P).symm
  | cons s w ih =>
    show evalStepC P s * evalWordC P w = reduceC P (evalStepH s * evalWordH w)
    rw [ih, reduceC_mul]
    exact rfl

/-- Based bridge: left translation commutes with the bridge
(useful in the P3/P4 transfer arguments). -/
theorem mul_evalWordC (P : Shape) (p : QC P) (w : Word) :
    p * evalWordC P w = reduceC P (liftC p * evalWordH w) := by
  have h := reduceC_mul P (liftC p) (evalWordH w)
  rw [reduceC_liftC] at h
  rw [evalWordC_eq, ← h]

/-! ### Length-bounded enumerations -/

/-- The four steps. -/
def allSteps : List Step := [.Ap, .Am, .Cp, .Cm]

/-- All black words of length exactly `k`. -/
def wordsOfLength : Nat → List Word
  | 0 => [[]]
  | k + 1 => (wordsOfLength k).flatMap fun w => allSteps.map fun s => s :: w

/-- All black words of length `≤ r`. -/
def wordsUpToLength (r : Nat) : List Word :=
  (List.range (r + 1)).flatMap wordsOfLength

/-- Endpoints in `QC P` of all black words of length `≤ r` (root). -/
def qEndpointsUpTo (P : Shape) (r : Nat) : List (QC P) :=
  (wordsUpToLength r).map (evalWordC P)

/-- Endpoints left-translated by a basepoint `p`. -/
def qEndpointsAt (P : Shape) (p : QC P) (r : Nat) : List (QC P) :=
  (wordsUpToLength r).map fun w => p * evalWordC P w

/-! ### `Bool` word-distance predicates -/

/-- Root word-distance `≤ r`. -/
def qDistLe (P : Shape) (r : Nat) (q : QC P) : Bool :=
  (qEndpointsUpTo P r).contains q

/-- Root word-distance exactly `r` (for `r ≥ 1`). -/
def qDistEq (P : Shape) (r : Nat) (q : QC P) : Bool :=
  qDistLe P r q && ! qDistLe P (r - 1) q

/-- Based word-distance `≤ r` from `p`. -/
def qDistLeAt (P : Shape) (p : QC P) (r : Nat) (q : QC P) : Bool :=
  (qEndpointsAt P p r).contains q

/-- Based word-distance exactly `r` from `p`. -/
def qDistEqAt (P : Shape) (p : QC P) (r : Nat) (q : QC P) : Bool :=
  qDistLeAt P p r q && ! qDistLeAt P p (r - 1) q

/-! ### The left-translation solve and the transports (AllP ports) -/

/-- Solving a left-translation equation: `p * e = q ↔ e = invC p * q`.
Pure group algebra over the Census.Basic laws. -/
theorem mul_eq_iff_eq_invC_mul (p e q : QC P) :
    p * e = q ↔ e = invC p * q := by
  constructor
  · intro h
    calc e = 1 * e := (one_mul' e).symm
      _ = (invC p * p) * e := by rw [invC_mul]
      _ = invC p * (p * e) := mul_assoc' _ _ _
      _ = invC p * q := by rw [h]
  · intro h
    calc p * e = p * (invC p * q) := by rw [h]
      _ = (p * invC p) * q := (mul_assoc' _ _ _).symm
      _ = 1 * q := by rw [mul_invC]
      _ = q := one_mul' q

/-- The based endpoint list is the root list left-multiplied by `p`. -/
theorem qEndpointsAt_eq_map (P : Shape) (p : QC P) (r : Nat) :
    qEndpointsAt P p r = (qEndpointsUpTo P r).map (fun e => p * e) := by
  unfold qEndpointsAt qEndpointsUpTo
  rw [List.map_map]
  rfl

/-- **Transport (≤ r)**: the based predicate equals the root predicate
at the left-translated argument. -/
theorem qDistLeAt_transport (P : Shape) (p : QC P) (r : Nat) (q : QC P) :
    qDistLeAt P p r q = qDistLe P r (invC p * q) := by
  rw [Bool.eq_iff_iff]
  unfold qDistLeAt qDistLe
  rw [List.contains_eq_mem, decide_eq_true_iff,
    List.contains_eq_mem, decide_eq_true_iff,
    qEndpointsAt_eq_map, List.mem_map]
  constructor
  · rintro ⟨e, he, hpe⟩
    rw [(mul_eq_iff_eq_invC_mul p e q).mp hpe] at he
    exact he
  · intro hq
    exact ⟨invC p * q, hq, (mul_eq_iff_eq_invC_mul p (invC p * q) q).mpr rfl⟩

/-- **Transport (= r)**. -/
theorem qDistEqAt_transport (P : Shape) (p : QC P) (r : Nat) (q : QC P) :
    qDistEqAt P p r q = qDistEq P r (invC p * q) := by
  unfold qDistEqAt qDistEq
  rw [qDistLeAt_transport P p r q, qDistLeAt_transport P p (r - 1) q]

/-! ### Black neighbours and the based root-red predicate -/

/-- The four black neighbours of `q`. -/
def qBlackNeighbors (P : Shape) (q : QC P) : List (QC P) :=
  [q * aC P, q * invC (aC P), q * cC P, q * invC (cC P)]

/-- Left translation carries the neighbour list to the neighbour list
of the translate (pure associativity, entry by entry). -/
theorem qBlackNeighbors_left_translate (P : Shape) (p q : QC P) :
    (qBlackNeighbors P q).map (fun r => invC p * r)
      = qBlackNeighbors P (invC p * q) := by
  unfold qBlackNeighbors
  simp only [List.map_cons, List.map_nil]
  rw [(mul_assoc' (invC p) q (aC P)).symm,
    (mul_assoc' (invC p) q (invC (aC P))).symm,
    (mul_assoc' (invC p) q (cC P)).symm,
    (mul_assoc' (invC p) q (invC (cC P))).symm]

/-- Root red predicate: distance exactly 4 with all four black
neighbours at distance exactly 3 (the distance-4 sink). -/
def qRootRedPred (P : Shape) (q : QC P) : Bool :=
  qDistEq P 4 q && (qBlackNeighbors P q).all fun r => qDistEq P 3 r

/-- Based red predicate at basepoint `p`. -/
def qRedPredAt (P : Shape) (p q : QC P) : Bool :=
  qDistEqAt P p 4 q && (qBlackNeighbors P q).all fun r => qDistEqAt P p 3 r

/-- **Transport (based root-red)**: the based predicate equals the
root predicate at the left-translated argument. -/
theorem qRedPredAt_transport (P : Shape) (p q : QC P) :
    qRedPredAt P p q = qRootRedPred P (invC p * q) := by
  unfold qRedPredAt qRootRedPred
  rw [qDistEqAt_transport P p 4 q]
  congr 1
  unfold qBlackNeighbors
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    qDistEqAt_transport P p 3]
  rw [mul_assoc' (invC p) q (aC P),
    mul_assoc' (invC p) q (invC (aC P)),
    mul_assoc' (invC p) q (cC P),
    mul_assoc' (invC p) q (invC (cC P))]

end QC

end Census
