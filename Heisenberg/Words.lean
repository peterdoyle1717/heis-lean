/-
# Heisenberg.Words — words over the four black step symbols

We work over an explicit four-symbol alphabet `{Ap, Am, Cp, Cm}` that
labels the black generators `{A, A⁻¹, C, C⁻¹}` of `H`.

The two commutator-word evaluations below are checked by Lean's
kernel (`rfl` on concrete `H` values) — see report for the verified
signs.

No `Mathlib`; no incomplete proofs.
-/

import Heisenberg.BlackGraph

namespace Heisenberg

namespace H

/-! ### Step symbols -/

inductive Step where
  | Ap | Am | Cp | Cm
deriving DecidableEq, Repr

def Step.eval : Step → H
  | Step.Ap => A
  | Step.Am => A⁻¹
  | Step.Cp => C
  | Step.Cm => C⁻¹

def Step.inv : Step → Step
  | Step.Ap => Step.Am
  | Step.Am => Step.Ap
  | Step.Cp => Step.Cm
  | Step.Cm => Step.Cp

/-! ### Words and evaluation -/

abbrev Word := List Step

def evalWord : Word → H
  | [] => 1
  | s :: ss => Step.eval s * evalWord ss

@[simp] theorem evalWord_nil : evalWord ([] : Word) = 1 := rfl
@[simp] theorem evalWord_cons (s : Step) (ss : Word) :
    evalWord (s :: ss) = Step.eval s * evalWord ss := rfl

def allSteps : List Step := [Step.Ap, Step.Am, Step.Cp, Step.Cm]

/-- All length-`n` words over `allSteps`.  Cartesian product. -/
def wordsOfLength : Nat → List Word
  | 0     => [[]]
  | n + 1 => (wordsOfLength n).flatMap (fun w => allSteps.map (fun s => s :: w))

def words4 : List Word := wordsOfLength 4

/-- Inverse of a word: reverse order, invert each symbol. -/
def reverseInvWord (w : Word) : Word := (w.map Step.inv).reverse

/-! ### Helper lemmas on `H` (inverse / append) -/

theorem inv_inv (x : H) : x⁻¹⁻¹ = x := by
  ext
  · simp
  · simp
  · simp
    rw [Int.neg_mul, Int.mul_neg]
    generalize x.i * x.j = p
    omega

theorem inv_mul' (x y : H) : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  ext
  · simp; omega
  · simp; omega
  · simp
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add]
    generalize x.i * y.j = p
    generalize x.i * x.j = q
    generalize y.i * y.j = r
    generalize y.i * x.j = s
    omega

theorem evalWord_append (u v : Word) :
    evalWord (u ++ v) = evalWord u * evalWord v := by
  induction u with
  | nil =>
    show evalWord v = (1 : H) * evalWord v
    rw [one_mul']
  | cons s ss ih =>
    show Step.eval s * evalWord (ss ++ v) = Step.eval s * evalWord ss * evalWord v
    rw [ih, mul_assoc']

/-! ### Step inverse evaluation -/

theorem Step.eval_inv (s : Step) : Step.eval s.inv = (Step.eval s)⁻¹ := by
  cases s with
  | Ap => rfl
  | Am =>
    show A = (A⁻¹)⁻¹
    rw [inv_inv]
  | Cp => rfl
  | Cm =>
    show C = (C⁻¹)⁻¹
    rw [inv_inv]

/-! ### The two commutator-word evaluations

These are concrete `H` equalities — Lean's kernel reduces both sides to
the same Mal'cev normal form. -/

theorem evalWord_Ap_Cp_Am_Cm :
    evalWord [Step.Ap, Step.Cp, Step.Am, Step.Cm] = Z := by
  decide

theorem evalWord_Cp_Ap_Cm_Am :
    evalWord [Step.Cp, Step.Ap, Step.Cm, Step.Am] = Z⁻¹ := by
  decide

/-! ### Reverse-inverse word evaluation -/

theorem evalWord_reverseInvWord (w : Word) :
    evalWord (reverseInvWord w) = (evalWord w)⁻¹ := by
  induction w with
  | nil =>
    -- reverseInvWord [] = [], evalWord [] = 1, 1⁻¹ = 1.
    show (1 : H) = (1 : H)⁻¹
    ext
    · simp
    · simp
    · simp
  | cons s ss ih =>
    -- reverseInvWord (s :: ss) = (List.map Step.inv ss).reverse ++ [s.inv]
    --                          = reverseInvWord ss ++ [s.inv]
    have hrev : reverseInvWord (s :: ss) = reverseInvWord ss ++ [s.inv] := by
      unfold reverseInvWord
      simp
    rw [hrev, evalWord_append, ih]
    -- Goal: (evalWord ss)⁻¹ * evalWord [s.inv] = (Step.eval s * evalWord ss)⁻¹
    show (evalWord ss)⁻¹ * (Step.eval s.inv * 1) = (Step.eval s * evalWord ss)⁻¹
    rw [mul_one', Step.eval_inv, inv_mul']

/-! ### Cheap sanity (no expensive enumeration) -/

#eval words4.length

end H

end Heisenberg
