import Extraspecial.CoverWords
import Extraspecial.RedFiber

/-!
# Extraspecial.WordSurj — word-surjectivity of the principal quotient (packet 2b)

Target: `∀ q : X k n, ∃ w, q = evalWord k n w` — every element is a black word,
the pure connectivity input to `subholoBlack_of_box_step` (`hsurj`); no `5 ≤ n`.

Route: `projT` is additive onto the torus `(Z/n)^{2k}` (coordinates add; only the
centre carries the cocycle), so a plane word `∏ A_i^{a_i} ∏ C_i^{c_i}` matches
`projT q`; the residual centre is a `zPow`, word-reachable from `evalWord_comm0`;
the two are glued by `redReach_iff_same_proj`.

Headline: `exists_word`. Built from `exists_word_zPow` (central fibre), the
per-axis pieces `replicate_{Ap,Cp}_*`, the coordinate buildup
`buildA_aux`/`buildC_aux`, and `exists_word_proj` (the plane word). A local
`evalWord_rep_succ` avoids importing the heavy `QHolonomy`. No `5 ≤ n`.
-/

namespace Extraspecial

/-- **Central powers are words.** `z^r` is reached by `r` copies of the
commutator word `[a₀,c₀,a₀⁻¹,c₀⁻¹]` (`evalWord_comm0`). -/
theorem exists_word_zPow (k n : Nat) [NeZero k] [NeZero n] (r : Nat) :
    ∃ w : Word k, evalWord k n w = zPow k n r := by
  induction r with
  | zero => exact ⟨[], by rw [evalWord_nil, zPow_zero]⟩
  | succ r ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w ++ [Step.Ap (0 : Fin k), Step.Cp 0, Step.Am 0, Step.Cm 0], ?_⟩
    rw [evalWord_append, hw, evalWord_comm0, zPow_succ]

/-- `evalWord` of `r+1` copies of `s` is `evalWord` of `r` copies, then `s` on the
right. (Local copy of `QHolonomy.evalWord_replicate_succ` to avoid that import.) -/
theorem evalWord_rep_succ (k n : Nat) [NeZero n] (s : Step k) (r : Nat) :
    evalWord k n (List.replicate (r + 1) s)
      = evalWord k n (List.replicate r s) * evalStep s := by
  rw [List.replicate_succ', evalWord_append, evalWord_cons, evalWord_nil, mul_one_X]

/-- `single i v` at its own index is `v`. -/
private theorem single_self {k n : Nat} [NeZero n] (i : Fin k) (v : Fin n) :
    single i v i = v := by
  show (if i = i then v else (0 : Fin n)) = v
  exact if_pos rfl

/-- `single i v` off its index is `0`. -/
private theorem single_ne {k n : Nat} [NeZero n] {i j : Fin k} (v : Fin n) (h : j ≠ i) :
    single i v j = (0 : Fin n) := by
  show (if j = i then v else (0 : Fin n)) = (0 : Fin n)
  exact if_neg h

/-! ### Per-axis plane pieces: `a_i^m` and `c_i^m` -/

/-- `a_i^m` has zero `c`-coordinate (the `Ap` steps never touch `c`). -/
theorem replicate_Ap_c (k n : Nat) [NeZero n] (i j : Fin k) (m : Nat) :
    ((evalWord k n (List.replicate m (Step.Ap i))).c j).val = 0 := by
  induction m with
  | zero => exact Nat.zero_mod n
  | succ m ih =>
    rw [evalWord_rep_succ]
    show ((evalWord k n (List.replicate m (Step.Ap i))).c j
        + (evalStep (Step.Ap i)).c j).val = 0
    rw [Fin.val_add, ih]
    have hc : ((evalStep (Step.Ap i)).c j).val = 0 := Nat.zero_mod n
    rw [hc]; exact Nat.zero_mod n

/-- `a_i^m` has `a`-coordinate `m mod n` at its own index `i`. -/
theorem replicate_Ap_a_self (k n : Nat) [NeZero n] (i : Fin k) (m : Nat) :
    ((evalWord k n (List.replicate m (Step.Ap i))).a i).val = m % n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [evalWord_rep_succ]
    show ((evalWord k n (List.replicate m (Step.Ap i))).a i
        + (evalStep (Step.Ap i)).a i).val = (m + 1) % n
    rw [Fin.val_add, ih]
    have hev : (evalStep (Step.Ap i)).a i = single i (1 : Fin n) i := rfl
    rw [hev, single_self]
    show (m % n + 1 % n) % n = (m + 1) % n
    exact (Nat.add_mod m 1 n).symm

/-- `a_i^m` has zero `a`-coordinate off its own index. -/
theorem replicate_Ap_a_ne (k n : Nat) [NeZero n] {i j : Fin k} (hij : j ≠ i) (m : Nat) :
    ((evalWord k n (List.replicate m (Step.Ap i))).a j).val = 0 := by
  induction m with
  | zero => exact Nat.zero_mod n
  | succ m ih =>
    rw [evalWord_rep_succ]
    show ((evalWord k n (List.replicate m (Step.Ap i))).a j
        + (evalStep (Step.Ap i)).a j).val = 0
    rw [Fin.val_add, ih]
    have hev : (evalStep (Step.Ap i)).a j = single i (1 : Fin n) j := rfl
    rw [hev, single_ne 1 hij]
    show (0 + 0 % n) % n = 0
    simp

/-- `c_i^m` has zero `a`-coordinate. -/
theorem replicate_Cp_a (k n : Nat) [NeZero n] (i j : Fin k) (m : Nat) :
    ((evalWord k n (List.replicate m (Step.Cp i))).a j).val = 0 := by
  induction m with
  | zero => exact Nat.zero_mod n
  | succ m ih =>
    rw [evalWord_rep_succ]
    show ((evalWord k n (List.replicate m (Step.Cp i))).a j
        + (evalStep (Step.Cp i)).a j).val = 0
    rw [Fin.val_add, ih]
    have hc : ((evalStep (Step.Cp i)).a j).val = 0 := Nat.zero_mod n
    rw [hc]; exact Nat.zero_mod n

/-- `c_i^m` has `c`-coordinate `m mod n` at its own index `i`. -/
theorem replicate_Cp_c_self (k n : Nat) [NeZero n] (i : Fin k) (m : Nat) :
    ((evalWord k n (List.replicate m (Step.Cp i))).c i).val = m % n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [evalWord_rep_succ]
    show ((evalWord k n (List.replicate m (Step.Cp i))).c i
        + (evalStep (Step.Cp i)).c i).val = (m + 1) % n
    rw [Fin.val_add, ih]
    have hev : (evalStep (Step.Cp i)).c i = single i (1 : Fin n) i := rfl
    rw [hev, single_self]
    show (m % n + 1 % n) % n = (m + 1) % n
    exact (Nat.add_mod m 1 n).symm

/-- `c_i^m` has zero `c`-coordinate off its own index. -/
theorem replicate_Cp_c_ne (k n : Nat) [NeZero n] {i j : Fin k} (hij : j ≠ i) (m : Nat) :
    ((evalWord k n (List.replicate m (Step.Cp i))).c j).val = 0 := by
  induction m with
  | zero => exact Nat.zero_mod n
  | succ m ih =>
    rw [evalWord_rep_succ]
    show ((evalWord k n (List.replicate m (Step.Cp i))).c j
        + (evalStep (Step.Cp i)).c j).val = 0
    rw [Fin.val_add, ih]
    have hev : (evalStep (Step.Cp i)).c j = single i (1 : Fin n) j := rfl
    rw [hev, single_ne 1 hij]
    show (0 + 0 % n) % n = 0
    simp

/-! ### Coordinate buildup: a word hitting a prescribed projection -/

/-- A word whose `a`-projection is `f` on the indices in `L` (and `0` off `L`),
with zero `c`-projection. Built by stacking `a_i^{f i}` over `i ∈ L`. -/
theorem buildA_aux (k n : Nat) [NeZero n] (f : Fin k → Fin n) :
    ∀ (L : List (Fin k)), L.Nodup →
      ∃ w : Word k,
        (∀ j, ((evalWord k n w).a j).val = (if j ∈ L then (f j).val else 0))
        ∧ (∀ j, ((evalWord k n w).c j).val = 0) := by
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨[], fun j => ?_, fun j => ?_⟩
    · rw [if_neg (by simp)]; exact Nat.zero_mod n
    · exact Nat.zero_mod n
  | cons i L' ih =>
    intro hL
    have hi : i ∉ L' := (List.nodup_cons.mp hL).1
    obtain ⟨w', hw'a, hw'c⟩ := ih (List.nodup_cons.mp hL).2
    refine ⟨List.replicate (f i).val (Step.Ap i) ++ w', fun j => ?_, fun j => ?_⟩
    · rw [evalWord_append]
      show ((evalWord k n (List.replicate (f i).val (Step.Ap i))).a j
          + (evalWord k n w').a j).val = (if j ∈ i :: L' then (f j).val else 0)
      rw [Fin.val_add, hw'a j]
      by_cases hj : j = i
      · subst hj
        rw [replicate_Ap_a_self, Nat.mod_eq_of_lt (f j).isLt, if_neg hi,
          if_pos (by simp), Nat.add_zero, Nat.mod_eq_of_lt (f j).isLt]
      · rw [replicate_Ap_a_ne (k := k) (n := n) (hij := hj), Nat.zero_add]
        by_cases hjL : j ∈ L'
        · rw [if_pos hjL, if_pos (by simp [hjL]), Nat.mod_eq_of_lt (f j).isLt]
        · rw [if_neg hjL, if_neg (by simp [hj, hjL])]; exact Nat.zero_mod n
    · rw [evalWord_append]
      show ((evalWord k n (List.replicate (f i).val (Step.Ap i))).c j
          + (evalWord k n w').c j).val = 0
      rw [Fin.val_add, replicate_Ap_c, hw'c j]; exact Nat.zero_mod n

/-- A word whose `c`-projection is `g` on the indices in `L`, zero `a`-projection. -/
theorem buildC_aux (k n : Nat) [NeZero n] (g : Fin k → Fin n) :
    ∀ (L : List (Fin k)), L.Nodup →
      ∃ w : Word k,
        (∀ j, ((evalWord k n w).c j).val = (if j ∈ L then (g j).val else 0))
        ∧ (∀ j, ((evalWord k n w).a j).val = 0) := by
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨[], fun j => ?_, fun j => ?_⟩
    · rw [if_neg (by simp)]; exact Nat.zero_mod n
    · exact Nat.zero_mod n
  | cons i L' ih =>
    intro hL
    have hi : i ∉ L' := (List.nodup_cons.mp hL).1
    obtain ⟨w', hw'c, hw'a⟩ := ih (List.nodup_cons.mp hL).2
    refine ⟨List.replicate (g i).val (Step.Cp i) ++ w', fun j => ?_, fun j => ?_⟩
    · rw [evalWord_append]
      show ((evalWord k n (List.replicate (g i).val (Step.Cp i))).c j
          + (evalWord k n w').c j).val = (if j ∈ i :: L' then (g j).val else 0)
      rw [Fin.val_add, hw'c j]
      by_cases hj : j = i
      · subst hj
        rw [replicate_Cp_c_self, Nat.mod_eq_of_lt (g j).isLt, if_neg hi,
          if_pos (by simp), Nat.add_zero, Nat.mod_eq_of_lt (g j).isLt]
      · rw [replicate_Cp_c_ne (k := k) (n := n) (hij := hj), Nat.zero_add]
        by_cases hjL : j ∈ L'
        · rw [if_pos hjL, if_pos (by simp [hjL]), Nat.mod_eq_of_lt (g j).isLt]
        · rw [if_neg hjL, if_neg (by simp [hj, hjL])]; exact Nat.zero_mod n
    · rw [evalWord_append]
      show ((evalWord k n (List.replicate (g i).val (Step.Cp i))).a j
          + (evalWord k n w').a j).val = 0
      rw [Fin.val_add, replicate_Cp_a, hw'a j]; exact Nat.zero_mod n

/-- **The plane word.** Every torus point is the projection of some word. -/
theorem exists_word_proj (k n : Nat) [NeZero n] (v : Torus k n) :
    ∃ w : Word k, projT (evalWord k n w) = v := by
  obtain ⟨wa, hwaa, hwac⟩ := buildA_aux k n v.1 (List.finRange k) (List.nodup_finRange k)
  obtain ⟨wc, hwcc, hwca⟩ := buildC_aux k n v.2 (List.finRange k) (List.nodup_finRange k)
  refine ⟨wa ++ wc, ?_⟩
  have hmem : ∀ j : Fin k, j ∈ List.finRange k := fun j => List.mem_finRange j
  apply Prod.ext
  · funext j
    apply Fin.ext
    rw [evalWord_append]
    show ((evalWord k n wa).a j + (evalWord k n wc).a j).val = (v.1 j).val
    rw [Fin.val_add, hwaa j, hwca j, if_pos (hmem j), Nat.add_zero, Nat.mod_eq_of_lt (v.1 j).isLt]
  · funext j
    apply Fin.ext
    rw [evalWord_append]
    show ((evalWord k n wa).c j + (evalWord k n wc).c j).val = (v.2 j).val
    rw [Fin.val_add, hwac j, hwcc j, if_pos (hmem j), Nat.zero_add, Nat.mod_eq_of_lt (v.2 j).isLt]

/-- **Word-surjectivity.** Every element of `X k n` is a black word. -/
theorem exists_word (k n : Nat) [NeZero k] [NeZero n] (q : X k n) :
    ∃ w : Word k, q = evalWord k n w := by
  obtain ⟨w0, hw0⟩ := exists_word_proj k n (projT q)
  have hrr : redReach k n (evalWord k n w0) q :=
    (redReach_iff_same_proj k n _ q).mpr (by rw [hw0])
  obtain ⟨r, hr⟩ := hrr
  obtain ⟨wz, hwz⟩ := exists_word_zPow k n r
  exact ⟨w0 ++ wz, by rw [evalWord_append, hwz, ← hr]⟩

end Extraspecial
