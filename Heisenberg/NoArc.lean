/-
# Heisenberg.NoArc — projection of `a` / `a⁻¹` and the signed-permutation arc

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` (no
kernel-evaluation tactic).

This file records the small bridge facts used downstream to rule out a rooted
black automorphism that sends the based generator `a = ⟨1, 0, 0⟩` to its inverse
`a⁻¹`.  Concretely:

  * `proj_a_eq_torusE` / `proj_inva_eq_torusW`: under the `(i, j)`-projection,
    `a` lands on the east torus point `(finSucc 0, 0)` and `a⁻¹` on the west
    point `(finPred 0, 0)`.  Both hold for any `[NeZero n]`.
  * `signedPerm_act_E_eq_W_cases`: the only signed permutations sending the east
    point to the west point are `negI` and `negBoth` (the two `i`-negations).
  * `BlackAut.maps_word_by_signed_root`: for a *rooted* black automorphism
    realised on the torus by a signed permutation `σ`, the word evaluator
    intertwines with `σ`'s symbol substitution at the identity base point.
-/

import Heisenberg.Reconstruct

namespace Heisenberg

namespace Q

variable {n : Nat}

/-- **`proj a = torusE`.**  `a = ⟨1, 0, 0⟩`, so `proj a = ((1 : Fin n), 0)`; the
east point is `(finSucc n 0, 0)` and `finSucc n 0 = ⟨(0 + 1) % n, _⟩`, whose
value `1 % n` matches `(1 : Fin n).val`.  Only `[NeZero n]` is needed. -/
theorem proj_a_eq_torusE (n : Nat) [NeZero n] : proj (Q.a n) = torusE n := by
  unfold proj torusE Q.a
  apply Prod.ext
  · show (1 : Fin n) = finSucc n 0
    apply Fin.ext
    show (1 : Fin n).val = ((0 : Fin n).val + 1) % n
    rw [Fin.val_zero, Nat.zero_add]
    rfl
  · show (0 : Fin n) = (0 : Fin n)
    rfl

/-- **`proj a⁻¹ = torusW`.**  `(a⁻¹).i.val = n - 1` (`inva_i_val`) and
`(a⁻¹).j = 0` (`inva_j`); the west point is `(finPred n 0, 0)` with
`(finPred n 0).val = (0 + n - 1) % n = n - 1`.  Only `[NeZero n]` is needed. -/
theorem proj_inva_eq_torusW (n : Nat) [NeZero n] : proj (Q.inv (Q.a n)) = torusW n := by
  unfold proj torusW
  apply Prod.ext
  · show (Q.inv (Q.a n)).i = finPred n 0
    apply Fin.ext
    rw [inva_i_val n]
    show n - 1 = ((0 : Fin n).val + n - 1) % n
    rw [Fin.val_zero, Nat.zero_add,
        Nat.mod_eq_of_lt (show n - 1 < n by have := pos_of_neZero n; omega)]
  · show (Q.inv (Q.a n)).j = (0 : Fin n)
    exact inva_j n

/-- **Which signed permutations send east to west (`n ≥ 5`).**  Splitting over
the eight constructors, the images of the east point `(finSucc 0, 0)` are:
`id`/`negJ` → east, `negI`/`negBoth` → west, `swap`/`swapNegI` → north,
`swapNegJ`/`swapNegBoth` → south (each by the corresponding `act_*_torusE`
lemma).  Only `negI` and `negBoth` are consistent with the hypothesis; the
other six give `E = W`, `N = W`, or `S = W`, contradicting the distinctness
lemmas `torusE_ne_torusW`, `torusW_ne_torusN`, `torusW_ne_torusS`. -/
theorem signedPerm_act_E_eq_W_cases (n : Nat) [NeZero n] (hn : 5 ≤ n) (σ : SignedPerm)
    (h : SignedPerm.act n σ (torusE n) = torusW n) :
    σ = SignedPerm.negI ∨ σ = SignedPerm.negBoth := by
  cases σ with
  | id =>
      rw [act_id_torusE] at h
      exact absurd h (torusE_ne_torusW n hn)
  | negI => exact Or.inl rfl
  | negJ =>
      rw [act_negJ_torusE] at h
      exact absurd h (torusE_ne_torusW n hn)
  | negBoth => exact Or.inr rfl
  | swap =>
      rw [act_swap_torusE] at h
      exact absurd h (torusW_ne_torusN n hn).symm
  | swapNegI =>
      rw [act_swapNegI_torusE] at h
      exact absurd h (torusW_ne_torusN n hn).symm
  | swapNegJ =>
      rw [act_swapNegJ_torusE n hn] at h
      exact absurd h (torusW_ne_torusS n hn).symm
  | swapNegBoth =>
      rw [act_swapNegBoth_torusE n hn] at h
      exact absurd h (torusW_ne_torusS n hn).symm

/-- **Word substitution at the identity for a rooted signed realisation
(`n ≥ 5`).**  Specialising `BlackAut.maps_word_by_signed` to the base point
`Q.one n`: the left identity `one_mul_Q` removes the base point on the source,
rootedness `hroot` and a second `one_mul_Q` remove it on the target, leaving
`φ (evalWord w) = evalWord (mapWord σ w)`. -/
theorem BlackAut.maps_word_by_signed_root (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (σ : SignedPerm) (hroot : IsRooted φ)
    (htorus : ∀ v, torusMap n φ v = SignedPerm.act n σ v) (w : H.Word) :
    φ.toFun (Q.evalWord w) = Q.evalWord (SignedPerm.mapWord σ w) := by
  have h := BlackAut.maps_word_by_signed n hn φ σ htorus (Q.one n) w
  rw [one_mul_Q] at h
  unfold IsRooted at hroot
  rw [hroot, one_mul_Q] at h
  exact h

/-- **No rooted black automorphism sends `a` to `a⁻¹` (`n ≥ 5`).**  Suppose
`φ` is rooted with `φ a = a⁻¹`.  Realise `φ` on the torus by a signed
permutation `σ` (`exists_signedPerm_matching_EN` + `torusMap_eq_signedPerm_act`).
Projecting `φ a = a⁻¹` through the descent square (`torusMap_proj`) and the two
projection facts (`proj_a_eq_torusE`, `proj_inva_eq_torusW`) shows
`act σ (torusE) = torusW`, so `signedPerm_act_E_eq_W_cases` forces
`σ ∈ {negI, negBoth}`.  In each case the word-substitution lemma
(`BlackAut.maps_word_by_signed_root`) on `A^n`, `C^n`, `[A,C]` forces both
`φ z = z⁻¹` and either `φ z⁻¹ = z⁻¹` (case `negI`) or `φ z = z` (case
`negBoth`); injectivity of `φ` then yields `z = z⁻¹`, contradicting
`z_ne_zinv_nge5`. -/
theorem no_rooted_maps_a_to_ainv (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    ¬ ∃ φ : BlackAut n, IsRooted φ ∧ φ.toFun (Q.a n) = Q.inv (Q.a n) := by
  rintro ⟨φ, hroot, ha⟩
  obtain ⟨σ, hEm, hNm⟩ := exists_signedPerm_matching_EN n hn φ hroot
  have htorus := torusMap_eq_signedPerm_act n hn φ σ hroot hEm hNm
  -- act σ E = W
  have hEW : SignedPerm.act n σ (torusE n) = torusW n := by
    rw [hEm, ← proj_a_eq_torusE, torusMap_proj n hn φ (Q.a n), ha, proj_inva_eq_torusW]
  rcases signedPerm_act_E_eq_W_cases n hn σ hEW with rfl | rfl
  · -- σ = negI : φ(z) = inv z  and  φ(inv z) = inv z
    have hz : φ.toFun (Q.z n) = Q.inv (Q.z n) := by
      have h := BlackAut.maps_word_by_signed_root n hn φ SignedPerm.negI hroot htorus (wordA n)
      rw [eval_wordA, eval_mapWord_negI_wordA] at h; exact h
    have hzinv : φ.toFun (Q.inv (Q.z n)) = Q.inv (Q.z n) := by
      have h := BlackAut.maps_word_by_signed_root n hn φ SignedPerm.negI hroot htorus (wordC n)
      rw [eval_wordC, eval_mapWord_negI_wordC] at h; exact h
    exact z_ne_zinv_nge5 n hn (φ.injective (hz.trans hzinv.symm))
  · -- σ = negBoth : φ(z) = inv z  and  φ(z) = z
    have hz_inv : φ.toFun (Q.z n) = Q.inv (Q.z n) := by
      have h := BlackAut.maps_word_by_signed_root n hn φ SignedPerm.negBoth hroot htorus (wordA n)
      rw [eval_wordA, eval_mapWord_negBoth_wordA] at h; exact h
    have hz_z : φ.toFun (Q.z n) = Q.z n := by
      have h := BlackAut.maps_word_by_signed_root n hn φ SignedPerm.negBoth hroot htorus commAC
      rw [eval_commAC, eval_mapWord_negBoth_commAC] at h; exact h
    exact z_ne_zinv_nge5 n hn (hz_z.symm.trans hz_inv)

end Q

end Heisenberg
