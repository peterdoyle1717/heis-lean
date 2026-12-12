import Extraspecial.MetricAut

/-!
# Extraspecial.CoverWords — cover-word evaluation, the `reduce`-bridge, and the central commutators

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` and `k`
(no kernel-evaluation tactic, no `native_decide`).

This packet supplies the rank-`k` analogue of the rank-1 `Heisenberg.Reduce`
word bridge:

  * `reduce_inv`: the reduction map carries the cover inverse `H.inv` to the
    finite inverse `invX` (uniqueness of inverses, via a right-cancellation chain);
  * `H.evalStep`/`H.evalWord`: evaluation of a directed black generator / black
    word in the integer cover `H k`, mirroring `evalStep`/`evalWord` on `X k n`;
  * `reduce_evalStep`/`reduce_evalWord`: the bridge `reduce (H.evalWord w) =
    evalWord w` (and the per-step version);
  * the central commutators `H.evalWord_comm0` / `evalWord_comm0` and their
    inverses, exhibiting explicit four-step words that evaluate to `Z` / `Z⁻¹`.
-/

namespace Extraspecial

/-! ### Cover inverse commutes with reduce -/

/-- `reduce` carries the cover inverse `H.inv` to the finite inverse `invX`.
Both `reduce (H.inv h)` and `invX (reduce h)` are right inverses of `c := reduce h`
in `X k n` (`reduce_mul`/`H.inv_mul_self`/`reduce_one`, resp. `invX_mul`); the
inverse is unique, so they agree.  Proof is a right-inverse-cancellation chain:
`reduce (H.inv h) = reduce (H.inv h) * (c * invX c) = (reduce (H.inv h) * c) * invX c
= 1 * invX c = invX c`. -/
theorem reduce_inv (k n : Nat) [NeZero n] (h : H k) :
    reduce k n (H.inv h) = invX k n (reduce k n h) := by
  -- Write `c := reduce h`; `reduce (H.inv h) * c = 1` and `invX c * c = 1`.
  have hleft : reduce k n (H.inv h) * reduce k n h = 1 := by
    rw [← reduce_mul, H.inv_mul_self, reduce_one]
  calc reduce k n (H.inv h)
      = reduce k n (H.inv h) * (reduce k n h * invX k n (reduce k n h)) := by
        rw [mul_invX, mul_one_X]
    _ = (reduce k n (H.inv h) * reduce k n h) * invX k n (reduce k n h) := by
        rw [← mul_assoc_X]
    _ = (1 : X k n) * invX k n (reduce k n h) := by rw [hleft]
    _ = invX k n (reduce k n h) := by rw [one_mul_X]

/-! ### Cover step/word evaluation -/

/-- Evaluate a directed black generator `Step k` to its element of the integer
cover `H k`. -/
def H.evalStep {k : Nat} : Step k → H k
  | Step.Ap i => H.A i
  | Step.Am i => H.inv (H.A i)
  | Step.Cp i => H.C i
  | Step.Cm i => H.inv (H.C i)

/-- Evaluate a black word to its element of the integer cover `H k`
(left-to-right product). -/
def H.evalWord {k : Nat} : Word k → H k
  | [] => 1
  | s :: ss => H.evalStep s * H.evalWord ss

@[simp] theorem H.evalWord_nil {k} : H.evalWord ([] : Word k) = 1 := rfl

@[simp] theorem H.evalWord_cons {k} (s) (ss) :
    H.evalWord (s :: ss : Word k) = H.evalStep s * H.evalWord ss := rfl

/-- Evaluation in the cover is multiplicative under concatenation. -/
theorem H.evalWord_append {k} (w1 w2 : Word k) :
    H.evalWord (w1 ++ w2) = H.evalWord w1 * H.evalWord w2 := by
  induction w1 with
  | nil => rw [List.nil_append, H.evalWord_nil, H.one_mul]
  | cons s ss ih =>
    rw [List.cons_append, H.evalWord_cons, H.evalWord_cons, ih, H.mul_assoc]

/-! ### The reduce bridge -/

/-- `reduce` carries the cover evaluation of a single step to the finite
evaluation. -/
theorem reduce_evalStep (k n : Nat) [NeZero n] (s : Step k) :
    reduce k n (H.evalStep s) = evalStep s := by
  cases s with
  | Ap i => exact reduce_A k n i
  | Am i =>
    show reduce k n (H.inv (H.A i)) = invX k n (A i)
    rw [reduce_inv, reduce_A]
  | Cp i => exact reduce_C k n i
  | Cm i =>
    show reduce k n (H.inv (H.C i)) = invX k n (C i)
    rw [reduce_inv, reduce_C]

/-- `reduce` carries the cover evaluation of a black word to the finite
evaluation. -/
theorem reduce_evalWord (k n : Nat) [NeZero n] (w : Word k) :
    reduce k n (H.evalWord w) = evalWord k n w := by
  induction w with
  | nil => rw [H.evalWord_nil, reduce_one, evalWord_nil]
  | cons s ss ih =>
    rw [H.evalWord_cons, reduce_mul, reduce_evalStep, ih, evalWord_cons]

/-! ### Commutator words for `Z` and `Z⁻¹` -/

/-- A single-supported vector sums to its single value: `sumFinInt k (singleI i v)
= v`.  Since `singleI i v = updateFin (fun _ => 0) i v`, this is one application of
`sumFinInt_updateFin` against the all-zero base sum. -/
theorem sumFinInt_singleI {k : Nat} (i : Fin k) (v : Int) :
    sumFinInt k (singleI i v) = v := by
  have hupd : singleI i v = updateFin (fun _ => (0 : Int)) i v := by
    funext j
    show (if j = i then v else 0) = (if j = i then v else (fun _ => (0 : Int)) j)
    rfl
  rw [hupd, sumFinInt_updateFin, sumFinInt_zero]
  show (0 : Int) - 0 + v = v
  omega

/-- The product of two single-supported (same index) vectors is single-supported:
`singleI i a · singleI i b = singleI i (a · b)` pointwise. -/
theorem singleI_mul_singleI {k : Nat} (i : Fin k) (a b : Int) :
    (fun j => singleI i a j * singleI i b j) = singleI i (a * b) := by
  funext j
  show (if j = i then a else 0) * (if j = i then b else 0)
      = (if j = i then a * b else 0)
  by_cases hj : j = i
  · rw [if_pos hj, if_pos hj, if_pos hj]
  · rw [if_neg hj, if_neg hj, if_neg hj, Int.mul_zero]

/-- The `H`-inverse of `H.A i` is `⟨-eᵢ, 0, 0⟩` (its central coordinate vanishes
because the symplectic self-pairing `Σ (A i).a · (A i).c` is `0`). -/
theorem H.inv_A {k} (i : Fin k) :
    H.inv (H.A i) = ⟨fun j => - singleI i 1 j, fun _ => 0, 0⟩ := by
  apply H.ext
  · rfl
  · funext j; show - (0 : Int) = 0; omega
  · show - (0 : Int) + sumFinInt k (fun j => singleI i 1 j * (0 : Int)) = 0
    rw [sumFinInt_eq_zero (fun j => Int.mul_zero _)]; omega

/-- The `H`-inverse of `H.C i` is `⟨0, -eᵢ, 0⟩`. -/
theorem H.inv_C {k} (i : Fin k) :
    H.inv (H.C i) = ⟨fun _ => 0, fun j => - singleI i 1 j, 0⟩ := by
  apply H.ext
  · funext j; show - (0 : Int) = 0; omega
  · rfl
  · show - (0 : Int) + sumFinInt k (fun j => (0 : Int) * singleI i 1 j) = 0
    rw [sumFinInt_eq_zero (fun j => Int.zero_mul _)]; omega

/-- **The central commutator in the cover.**  The four-step black word
`[a₀, c₀, a₀⁻¹, c₀⁻¹]` evaluates in `H k` to the central generator `H.Z k`.  The
two horizontal coordinates cancel; the central coordinate accumulates the single
symplectic cross-term `a₀·c₀ = 1`. -/
theorem H.evalWord_comm0 {k} [NeZero k] :
    H.evalWord [Step.Ap (0 : Fin k), Step.Cp 0, Step.Am 0, Step.Cm 0] = H.Z k := by
  -- Build the product inside-out as explicit literals via `H.ext`.  Write
  -- `e := singleI 0 1`.  The intermediate values are
  --   g4 = (C 0)⁻¹ * 1   = ⟨0, -e, 0⟩
  --   g3 = (A 0)⁻¹ * g4  = ⟨-e, -e, 1⟩   (cross (-e)·(-e) = +1 raises the center)
  --   g2 = C 0 * g3       = ⟨-e, 0, 1⟩
  --   g1 = A 0 * g2       = ⟨0, 0, 1⟩ = Z.
  have hg4 : H.inv (H.C (0:Fin k)) * (1 : H k)
      = ⟨fun _ => 0, fun j => - singleI (0:Fin k) 1 j, 0⟩ := by
    rw [H.mul_one, H.inv_C]
  have hg3 : H.inv (H.A (0:Fin k)) * (H.inv (H.C (0:Fin k)) * (1 : H k))
      = ⟨fun j => - singleI (0:Fin k) 1 j, fun j => - singleI (0:Fin k) 1 j, 1⟩ := by
    rw [hg4, H.inv_A]
    apply H.ext
    · funext j; show - singleI (0:Fin k) 1 j + 0 = - singleI (0:Fin k) 1 j; omega
    · funext j; show (0:Int) + (- singleI (0:Fin k) 1 j) = - singleI (0:Fin k) 1 j; omega
    · -- z: 0 + 0 + Σ (-e)·(-e) = Σ e·e = 1.
      show (0:Int) + 0 + sumFinInt k (fun j => (- singleI (0:Fin k) 1 j) * (- singleI (0:Fin k) 1 j)) = 1
      have hfun : (fun j => (- singleI (0:Fin k) 1 j) * (- singleI (0:Fin k) 1 j))
          = singleI (0:Fin k) (1 * 1) := by
        rw [← singleI_mul_singleI (0:Fin k) 1 1]
        funext j; rw [Int.neg_mul_neg]
      rw [hfun, sumFinInt_singleI]; omega
  have hg2 : H.C (0:Fin k) * (H.inv (H.A (0:Fin k)) * (H.inv (H.C (0:Fin k)) * (1 : H k)))
      = ⟨fun j => - singleI (0:Fin k) 1 j, fun _ => 0, 1⟩ := by
    rw [hg3]
    apply H.ext
    · funext j; show (0:Int) + (- singleI (0:Fin k) 1 j) = - singleI (0:Fin k) 1 j; omega
    · funext j; show singleI (0:Fin k) 1 j + (- singleI (0:Fin k) 1 j) = 0; omega
    · -- z: (C 0).z + g3.z + Σ (C 0).a · g3.c = 0 + 1 + Σ 0·(-e) = 1.
      show (0:Int) + 1 + sumFinInt k (fun j => (0:Int) * (- singleI (0:Fin k) 1 j)) = 1
      rw [sumFinInt_eq_zero (fun j => Int.zero_mul _)]; omega
  -- g1 = A 0 * g2 = Z.
  show H.A (0:Fin k) * (H.C (0:Fin k) * (H.inv (H.A (0:Fin k)) * (H.inv (H.C (0:Fin k)) * (1 : H k)))) = H.Z k
  rw [hg2]
  apply H.ext
  · funext j; show singleI (0:Fin k) 1 j + (- singleI (0:Fin k) 1 j) = 0; omega
  · funext j; show (0:Int) + 0 = 0; omega
  · -- z: (A 0).z + g2.z + Σ (A 0).a · g2.c = 0 + 1 + Σ e·0 = 1.
    show (0:Int) + 1 + sumFinInt k (fun j => singleI (0:Fin k) 1 j * (0:Int)) = (1:Int)
    rw [sumFinInt_eq_zero (fun j => Int.mul_zero _)]; omega

/-- The finite image of the central commutator word is the central generator
`Z k n` (bridge `reduce_evalWord` + `H.evalWord_comm0` + `reduce_Z`). -/
theorem evalWord_comm0 (k n : Nat) [NeZero n] [NeZero k] :
    evalWord k n [Step.Ap (0:Fin k), Step.Cp 0, Step.Am 0, Step.Cm 0] = Z k n := by
  rw [← reduce_evalWord, H.evalWord_comm0, reduce_Z]

/-- The `H`-inverse of the central generator is `⟨0, 0, -1⟩`. -/
theorem H.inv_Z {k} : H.inv (H.Z k) = ⟨fun _ => 0, fun _ => 0, -1⟩ := by
  apply H.ext
  · funext j; show - (0:Int) = 0; omega
  · funext j; show - (0:Int) = 0; omega
  · show - (1:Int) + sumFinInt k (fun j => (0:Int) * (0:Int)) = -1
    rw [sumFinInt_eq_zero (fun j => Int.zero_mul _)]; omega

/-- **The opposite central commutator in the cover.**  The four-step black word
`[c₀, a₀, c₀⁻¹, a₀⁻¹]` (the reverse-order commutator) evaluates in `H k` to the
inverse `H.inv (H.Z k)` of the central generator.  The two horizontal coordinates
cancel; the single symplectic cross-term `a₀·(-c₀) = -1` lowers the center.
Intermediate values (with `e := singleI 0 1`):
`h4 = (A 0)⁻¹ * 1 = ⟨-e, 0, 0⟩`, `h3 = (C 0)⁻¹ * h4 = ⟨-e, -e, 0⟩`,
`h2 = A 0 * h3 = ⟨0, -e, -1⟩`, `h1 = C 0 * h2 = ⟨0, 0, -1⟩ = Z⁻¹`. -/
theorem H.evalWord_comm0_inv {k} [NeZero k] :
    H.evalWord [Step.Cp (0 : Fin k), Step.Ap 0, Step.Cm 0, Step.Am 0] = H.inv (H.Z k) := by
  have hh4 : H.inv (H.A (0:Fin k)) * (1 : H k)
      = ⟨fun j => - singleI (0:Fin k) 1 j, fun _ => 0, 0⟩ := by
    rw [H.mul_one, H.inv_A]
  have hh3 : H.inv (H.C (0:Fin k)) * (H.inv (H.A (0:Fin k)) * (1 : H k))
      = ⟨fun j => - singleI (0:Fin k) 1 j, fun j => - singleI (0:Fin k) 1 j, 0⟩ := by
    rw [hh4, H.inv_C]
    apply H.ext
    · funext j; show (0:Int) + (- singleI (0:Fin k) 1 j) = - singleI (0:Fin k) 1 j; omega
    · funext j; show - singleI (0:Fin k) 1 j + 0 = - singleI (0:Fin k) 1 j; omega
    · -- z: (C 0)⁻¹.z + h4.z + Σ (C 0)⁻¹.a · h4.c = 0 + 0 + Σ 0·0 = 0.
      show (0:Int) + 0 + sumFinInt k (fun j => (0:Int) * (0:Int)) = 0
      rw [sumFinInt_eq_zero (fun j => Int.zero_mul _)]; omega
  have hh2 : H.A (0:Fin k) * (H.inv (H.C (0:Fin k)) * (H.inv (H.A (0:Fin k)) * (1 : H k)))
      = ⟨fun _ => 0, fun j => - singleI (0:Fin k) 1 j, -1⟩ := by
    rw [hh3]
    apply H.ext
    · funext j; show singleI (0:Fin k) 1 j + (- singleI (0:Fin k) 1 j) = 0; omega
    · funext j; show (0:Int) + (- singleI (0:Fin k) 1 j) = - singleI (0:Fin k) 1 j; omega
    · -- z: (A 0).z + h3.z + Σ (A 0).a · h3.c = 0 + 0 + Σ e·(-e) = -1.
      show (0:Int) + 0 + sumFinInt k (fun j => singleI (0:Fin k) 1 j * (- singleI (0:Fin k) 1 j)) = -1
      have hfun : (fun j => singleI (0:Fin k) 1 j * (- singleI (0:Fin k) 1 j))
          = (fun j => - singleI (0:Fin k) (1 * 1) j) := by
        rw [← singleI_mul_singleI (0:Fin k) 1 1]
        funext j; rw [Int.mul_neg]
      rw [hfun, sumFinInt_neg, sumFinInt_singleI]; omega
  -- h1 = C 0 * h2 = Z⁻¹.
  show H.C (0:Fin k) * (H.A (0:Fin k) * (H.inv (H.C (0:Fin k)) * (H.inv (H.A (0:Fin k)) * (1 : H k)))) = H.inv (H.Z k)
  rw [hh2, H.inv_Z]
  apply H.ext
  · funext j; show (0:Int) + 0 = 0; omega
  · funext j; show singleI (0:Fin k) 1 j + (- singleI (0:Fin k) 1 j) = 0; omega
  · -- z: (C 0).z + h2.z + Σ (C 0).a · h2.c = 0 + (-1) + Σ 0·(-e) = -1.
    show (0:Int) + (-1) + sumFinInt k (fun j => (0:Int) * (- singleI (0:Fin k) 1 j)) = -1
    rw [sumFinInt_eq_zero (fun j => Int.zero_mul _)]; omega

/-- The finite image of the opposite central commutator word is the inverse
`invX k n (Z k n)` of the central generator (bridge `reduce_evalWord` +
`H.evalWord_comm0_inv` + `reduce_inv` + `reduce_Z`). -/
theorem evalWord_comm0_inv (k n : Nat) [NeZero n] [NeZero k] :
    evalWord k n [Step.Cp (0:Fin k), Step.Ap 0, Step.Cm 0, Step.Am 0] = invX k n (Z k n) := by
  rw [← reduce_evalWord, H.evalWord_comm0_inv, reduce_inv, reduce_Z]

end Extraspecial
