import Extraspecial.N3Straight
import Extraspecial.EpsilonHolonomy

/-!
# Extraspecial.N3Red — algebraic-to-graph-local direction (`straight2Alg → straight2`)

Self-contained.  No Mathlib.  Core Lean 4 only.  No `native_decide`.

This packet (N3-3a) establishes the **easier direction** of the algebraic /
graph-local equivalence: if `q = p · evalStep d · evalStep d` for some directed
generator `d : Step k`, then the graph-local `straight2 p q` holds.

The hard direction (`straight2 → straight2Alg`) is deferred to a later packet
(N3-3b).
-/

namespace Extraspecial

/-! ### Section A: cover-side cyclic identity `d^3 = Z^{qSign d}` (`n = 3`) -/

/-- For any signed axis `d`, the three-fold product
`(evalStep s_d)^3 = zEpsPow k 3 (qSign d)` in `X k 3`.  Direct corollary of
`evalWord_axis_n` (with `n = 3`), unwinding the length-3 word
`[s_d, s_d, s_d]` into its explicit product. -/
theorem evalStep_cube_eq_qSign {k : Nat} [NeZero k] (d : SignedAxis k) :
    evalStep (signedAxisStep d) * evalStep (signedAxisStep d) * evalStep (signedAxisStep d)
      = zEpsPow k 3 (qSign d) := by
  have h : evalWord k 3 (List.replicate 3 (signedAxisStep d))
          = zEpsPow k 3 (qSign d) := evalWord_axis_n k 3 d
  have hunfold : evalWord k 3 (List.replicate 3 (signedAxisStep d))
                 = evalStep (signedAxisStep d) * evalStep (signedAxisStep d)
                   * evalStep (signedAxisStep d) := by
    show evalStep (signedAxisStep d)
          * (evalStep (signedAxisStep d)
              * (evalStep (signedAxisStep d) * 1))
        = evalStep (signedAxisStep d) * evalStep (signedAxisStep d)
          * evalStep (signedAxisStep d)
    rw [mul_one_X, mul_assoc_X]
  rw [hunfold] at h
  exact h

/-- For any `Step k` `s`, view it as a signed axis via `toSignedAxis` and obtain
the cube identity in `X k 3`: `(evalStep s)^3 = zEpsPow 3 (qSign (toSignedAxis s))`. -/
theorem evalStep_cube_eq_qSign_step {k : Nat} [NeZero k] (s : Step k) :
    evalStep s * evalStep s * evalStep s
      = zEpsPow k 3 (qSign (toSignedAxis s)) := by
  have h := evalStep_cube_eq_qSign (k := k) (toSignedAxis s)
  rw [signedAxisStep_toSignedAxis] at h
  exact h

/-! ### Section B: `Z^{±1}` has zero horizontal projection -/

/-- For any `e : Int`, the central element `zEpsPow k n e` has `.a` coord
identically zero. -/
theorem zEpsPow_a_zero (k n : Nat) [NeZero k] [NeZero n] (e : Int) (j : Fin k) :
    (zEpsPow k n e).a j = (0 : Fin n) := by
  unfold zEpsPow
  by_cases h1 : e = 1
  · rw [if_pos h1]
    show (Z k n).a j = (0 : Fin n)
    rfl
  · rw [if_neg h1]
    by_cases hm1 : e = -1
    · rw [if_pos hm1]
      -- (invX (Z k n)).a j = 0; same proof as projT_invX_Z.
      have hprojT := projT_invX_Z (k := k) (n := n)
      have h1 : (projT (invX k n (Z k n))).1 = (torusZero k n).1 := by rw [hprojT]
      have h2 : (projT (invX k n (Z k n))).1 j = (torusZero k n).1 j := by rw [h1]
      show (invX k n (Z k n)).a j = (0 : Fin n)
      exact h2
    · rw [if_neg hm1]
      show ((1 : X k n).a j) = (0 : Fin n)
      rfl

/-- For any `e : Int`, the central element `zEpsPow k n e` has `.c` coord
identically zero. -/
theorem zEpsPow_c_zero (k n : Nat) [NeZero k] [NeZero n] (e : Int) (j : Fin k) :
    (zEpsPow k n e).c j = (0 : Fin n) := by
  unfold zEpsPow
  by_cases h1 : e = 1
  · rw [if_pos h1]
    show (Z k n).c j = (0 : Fin n)
    rfl
  · rw [if_neg h1]
    by_cases hm1 : e = -1
    · rw [if_pos hm1]
      have hprojT := projT_invX_Z (k := k) (n := n)
      have h1 : (projT (invX k n (Z k n))).2 = (torusZero k n).2 := by rw [hprojT]
      have h2 : (projT (invX k n (Z k n))).2 j = (torusZero k n).2 j := by rw [h1]
      show (invX k n (Z k n)).c j = (0 : Fin n)
      exact h2
    · rw [if_neg hm1]
      show ((1 : X k n).c j) = (0 : Fin n)
      rfl

/-! ### Section C: `single i v ≠ 0` (when `v ≠ 0`), evaluated at `i` -/

@[simp] theorem single_at_self_n3 (k : Nat) (i : Fin k) (v : Fin 3) :
    single (n := 3) i v i = v := by
  show (if i = i then v else 0) = v
  rw [if_pos rfl]

/-- In `Fin 3`, the value `1` is nonzero (i.e., `1 ≠ 0`). -/
theorem one_ne_zero_fin3 : (1 : Fin 3) ≠ (0 : Fin 3) := by decide

/-- `negFin 3 = 2 : Fin 3`, hence `≠ 0`. -/
theorem negFin_3_eq_two : negFin 3 = (⟨2, by decide⟩ : Fin 3) := by
  unfold negFin
  rfl

theorem negFin_3_ne_zero : negFin 3 ≠ (0 : Fin 3) := by
  rw [negFin_3_eq_two]
  decide

/-! ### Section D: the `.a` / `.c` axis-coordinate of `evalStep` at its block -/

theorem evalStep_Ap_a_self_eq_one {k : Nat} (i : Fin k) :
    (evalStep (Step.Ap i) : X k 3).a i = (1 : Fin 3) := by
  rw [evalStep_Ap_a, single_at_self_n3]

theorem evalStep_Am_a_self_eq_negFin {k : Nat} (i : Fin k) :
    (evalStep (Step.Am i) : X k 3).a i = negFin 3 := by
  rw [evalStep_Am_a, single_at_self_n3]

theorem evalStep_Cp_c_self_eq_one {k : Nat} (i : Fin k) :
    (evalStep (Step.Cp i) : X k 3).c i = (1 : Fin 3) := by
  rw [evalStep_Cp_c, single_at_self_n3]

theorem evalStep_Cm_c_self_eq_negFin {k : Nat} (i : Fin k) :
    (evalStep (Step.Cm i) : X k 3).c i = negFin 3 := by
  rw [evalStep_Cm_c, single_at_self_n3]

/-! ### Section E: H1 — distance is exactly 2 -/

/-- For all `d`, at least one of `(evalStep d).a` or `(evalStep d).c` is nonzero
at the block index, i.e. `evalStep d ≠ zEpsPow k 3 e` for `e ∈ {-1, 0, 1}`. -/
theorem evalStep_ne_zEpsPow {k : Nat} [NeZero k] (d : Step k)
    (e : Int) (he : e = 0 ∨ e = 1 ∨ e = -1) :
    evalStep d ≠ zEpsPow k 3 e := by
  intro hcontr
  cases d with
  | Ap i =>
    -- evalStep (Ap i) has .a i = 1, but zEpsPow has .a j = 0 ∀ j.
    have h1 : (evalStep (Step.Ap i) : X k 3).a i = (1 : Fin 3) :=
      evalStep_Ap_a_self_eq_one i
    have h2 : (zEpsPow k 3 e).a i = (0 : Fin 3) := zEpsPow_a_zero k 3 e i
    have : (1 : Fin 3) = (0 : Fin 3) := by rw [← h1, hcontr, h2]
    exact one_ne_zero_fin3 this
  | Am i =>
    have h1 : (evalStep (Step.Am i) : X k 3).a i = negFin 3 :=
      evalStep_Am_a_self_eq_negFin i
    have h2 : (zEpsPow k 3 e).a i = (0 : Fin 3) := zEpsPow_a_zero k 3 e i
    have : negFin 3 = (0 : Fin 3) := by rw [← h1, hcontr, h2]
    exact negFin_3_ne_zero this
  | Cp i =>
    have h1 : (evalStep (Step.Cp i) : X k 3).c i = (1 : Fin 3) :=
      evalStep_Cp_c_self_eq_one i
    have h2 : (zEpsPow k 3 e).c i = (0 : Fin 3) := zEpsPow_c_zero k 3 e i
    have : (1 : Fin 3) = (0 : Fin 3) := by rw [← h1, hcontr, h2]
    exact one_ne_zero_fin3 this
  | Cm i =>
    have h1 : (evalStep (Step.Cm i) : X k 3).c i = negFin 3 :=
      evalStep_Cm_c_self_eq_negFin i
    have h2 : (zEpsPow k 3 e).c i = (0 : Fin 3) := zEpsPow_c_zero k 3 e i
    have : negFin 3 = (0 : Fin 3) := by rw [← h1, hcontr, h2]
    exact negFin_3_ne_zero this

/-- `qSign d ∈ {-1, 1}` (never 0). -/
theorem qSign_eq_neg_one_or_one {k : Nat} (d : SignedAxis k) :
    qSign d = 1 ∨ qSign d = -1 := by
  rcases d with ⟨s, ax⟩
  cases s <;> cases ax <;> (first | (left; rfl) | (right; rfl))

theorem qSign_eq_neg_one_or_one_step {k : Nat} (s : Step k) :
    qSign (toSignedAxis s) = 1 ∨ qSign (toSignedAxis s) = -1 := by
  cases s <;> (first | (left; rfl) | (right; rfl))

/-- **H1 (distEq2 of square).**  `q = p · evalStep d · evalStep d` is at exact
distance 2 from `p` in the black graph. -/
theorem evalStep_sq_distEq2 {k : Nat} [NeZero k] (p : X k 3) (d : Step k) :
    distEq k 3 p 2 (p * evalStep d * evalStep d) := by
  refine ⟨?_, ?_⟩
  · -- distLe 2 via the explicit word [d, d].
    refine ⟨[d, d], ?_, ?_⟩
    · show ([d, d] : Word k).length ≤ 2
      rw [List.length_cons, List.length_cons, List.length_nil]
      omega
    · show p * evalStep d * evalStep d = p * evalWord k 3 [d, d]
      rw [evalWord_cons, evalWord_cons, evalWord_nil, mul_one_X, ← mul_assoc_X]
  · -- ¬ distLe 1.
    intro hdLe1
    obtain ⟨w, hwlen, hwq⟩ := hdLe1
    -- w has length ≤ 1, so either [] or [s].
    match w, hwlen, hwq with
    | [], _, hwq =>
      -- evalStep d * evalStep d = 1, then cube ⟹ evalStep d ∈ {Z, invX Z}.
      rw [evalWord_nil, mul_one_X] at hwq
      have hdd1 : evalStep d * evalStep d = (1 : X k 3) := by
        have hp : p * (evalStep d * evalStep d) = p * (1 : X k 3) := by
          rw [mul_one_X, mul_assoc_X] at *
          exact hwq
        exact left_cancel_X k 3 hp
      -- Cube identity: evalStep d * evalStep d * evalStep d = Z^{qSign (toSignedAxis d)}.
      have hcube : evalStep d * evalStep d * evalStep d
                   = zEpsPow k 3 (qSign (toSignedAxis d)) :=
        evalStep_cube_eq_qSign_step d
      -- LHS = 1 * evalStep d = evalStep d via hdd1.
      have hLHS : (evalStep d : X k 3) * evalStep d * evalStep d = evalStep d := by
        rw [hdd1]
        exact one_mul_X k 3 _
      rw [hLHS] at hcube
      -- hcube : evalStep d = zEpsPow k 3 (qSign (toSignedAxis d))
      have hq := qSign_eq_neg_one_or_one_step d
      have hq' : qSign (toSignedAxis d) = 0 ∨ qSign (toSignedAxis d) = 1
                 ∨ qSign (toSignedAxis d) = -1 := by
        rcases hq with h | h
        · right; left; exact h
        · right; right; exact h
      exact evalStep_ne_zEpsPow d _ hq' hcube
    | [s], _, hwq =>
      -- d^2 = evalStep s.  Then d^3 = d * evalStep s, but also d^3 = Z^{qSign d}.
      -- So d * evalStep s = Z^{qSign d}, i.e., evalStep s = (evalStep d)^{-1} * Z^{qSign d}.
      rw [evalWord_cons, evalWord_nil, mul_one_X] at hwq
      have hdd : (evalStep d : X k 3) * evalStep d = evalStep s := by
        have hp : p * ((evalStep d : X k 3) * evalStep d) = p * evalStep s := by
          rw [mul_assoc_X] at hwq; exact hwq
        exact left_cancel_X k 3 hp
      -- Multiply by evalStep d on the right: d^3 = d * s.
      have hcube : (evalStep d : X k 3) * evalStep d * evalStep d
                   = zEpsPow k 3 (qSign (toSignedAxis d)) :=
        evalStep_cube_eq_qSign_step d
      have hdds : (evalStep d : X k 3) * evalStep d * evalStep d = evalStep s * evalStep d := by
        rw [hdd]
      rw [hdds] at hcube
      -- hcube : evalStep s * evalStep d = zEpsPow k 3 (qSign (toSignedAxis d)).
      -- evalStep s = zEpsPow * (evalStep d)^{-1} = zEpsPow * evalStep (invStep d).
      have hd_inv : evalStep (invStep d) = invX k 3 (evalStep d) := evalStep_invStep d
      -- From hcube: evalStep s = zEpsPow * invX (evalStep d).
      have hs : evalStep s = zEpsPow k 3 (qSign (toSignedAxis d)) * evalStep (invStep d) := by
        -- evalStep s * evalStep d = Z^q
        -- => evalStep s = Z^q * (evalStep d)^{-1} = Z^q * evalStep (invStep d).
        have hcontract : evalStep s = zEpsPow k 3 (qSign (toSignedAxis d)) * invX k 3 (evalStep d) := by
          have h1 : evalStep s * evalStep d * invX k 3 (evalStep d)
                    = zEpsPow k 3 (qSign (toSignedAxis d)) * invX k 3 (evalStep d) := by
            rw [hcube]
          rw [mul_assoc_X, mul_invX, mul_one_X] at h1
          exact h1
        rw [hcontract, hd_inv]
      -- evalStep s has .a or .c = (single i 1) or (single i (negFin 3)) at the block index;
      -- the RHS Z^q * evalStep (invStep d) has the same projT as evalStep (invStep d)
      -- (since Z^q has zero .a, .c).
      -- Therefore evalStep s and evalStep (invStep d) have the same .a and .c.
      -- The .a, .c of evalStep s determine s up to: same axis-kind, same block, but the
      -- sign of the single-coord and the index i can differ.
      -- We extract: (evalStep s).a = ((Z^q) * evalStep (invStep d)).a = (evalStep (invStep d)).a.
      have h_zero_a : ∀ j, (zEpsPow k 3 (qSign (toSignedAxis d))).a j = (0 : Fin 3) :=
        fun j => zEpsPow_a_zero k 3 _ j
      have h_zero_c : ∀ j, (zEpsPow k 3 (qSign (toSignedAxis d))).c j = (0 : Fin 3) :=
        fun j => zEpsPow_c_zero k 3 _ j
      have hsa : ∀ j, (evalStep s : X k 3).a j = (evalStep (invStep d) : X k 3).a j := by
        intro j
        rw [hs]
        show (zEpsPow k 3 (qSign (toSignedAxis d))).a j + (evalStep (invStep d) : X k 3).a j
            = (evalStep (invStep d) : X k 3).a j
        rw [h_zero_a j, Fin.zero_add]
      have hsc : ∀ j, (evalStep s : X k 3).c j = (evalStep (invStep d) : X k 3).c j := by
        intro j
        rw [hs]
        show (zEpsPow k 3 (qSign (toSignedAxis d))).c j + (evalStep (invStep d) : X k 3).c j
            = (evalStep (invStep d) : X k 3).c j
        rw [h_zero_c j, Fin.zero_add]
      -- Now case-split on d and s; use hsa or hsc at the block index to force s = invStep d
      -- (modulo .z difference), then use the .z to derive contradiction.
      -- Plan: show s = invStep d (as a Step), then derive evalStep s = evalStep (invStep d),
      -- then derive (zEpsPow k 3 ...) = 1 from hs, contradicting Z ≠ 1.
      have hs_eq : s = invStep d := by
        -- Use hsa / hsc at appropriate blocks to identify (s, d).
        cases d with
        | Ap i =>
          -- invStep d = Am i.  (evalStep (Am i)).a = single i (negFin 3), .c = 0.
          -- So evalStep s has .a = single i (negFin 3), .c = 0.
          show s = Step.Am i
          have hsa_i := hsa i
          have hinv_eq : invStep (Step.Ap i) = Step.Am i := rfl
          rw [hinv_eq, evalStep_Am_a, single_at_self_n3] at hsa_i
          have hsa_i' : (evalStep s : X k 3).a i = negFin 3 := hsa_i
          cases s with
          | Ap j =>
            -- (Ap j).a i = single j 1 i.  Need single j 1 i = negFin 3.
            rw [evalStep_Ap_a] at hsa_i'
            -- single j 1 i = if i = j then 1 else 0.  Must equal negFin 3.
            by_cases hij : i = j
            · subst hij
              rw [single_at_self_n3] at hsa_i'
              -- hsa_i' : (1 : Fin 3) = negFin 3 — contradiction.
              exfalso
              rw [negFin_3_eq_two] at hsa_i'
              exact absurd hsa_i' (by decide)
            · -- i ≠ j: single j 1 i = 0 = negFin 3, contradiction.
              exfalso
              show False
              have h0 : single (n := 3) j (1 : Fin 3) i = (0 : Fin 3) := by
                show (if i = j then (1 : Fin 3) else 0) = (0 : Fin 3)
                rw [if_neg hij]
              rw [h0] at hsa_i'
              exact negFin_3_ne_zero hsa_i'.symm
          | Am j =>
            -- (Am j).a i = single j (negFin 3) i.  Must equal negFin 3.
            rw [evalStep_Am_a] at hsa_i'
            by_cases hij : i = j
            · subst hij; rfl
            · exfalso
              have h0 : single (n := 3) j (negFin 3) i = (0 : Fin 3) := by
                show (if i = j then negFin 3 else 0) = (0 : Fin 3)
                rw [if_neg hij]
              rw [h0] at hsa_i'
              exact negFin_3_ne_zero hsa_i'.symm
          | Cp j =>
            -- (Cp j).a i = 0.  Must equal negFin 3.  Contradiction.
            exfalso
            rw [evalStep_Cp_a] at hsa_i'
            exact negFin_3_ne_zero hsa_i'.symm
          | Cm j =>
            exfalso
            rw [evalStep_Cm_a] at hsa_i'
            exact negFin_3_ne_zero hsa_i'.symm
        | Am i =>
          -- invStep d = Ap i.  (evalStep (Ap i)).a = single i 1, .c = 0.
          show s = Step.Ap i
          have hsa_i := hsa i
          have hinv_eq : invStep (Step.Am i) = Step.Ap i := rfl
          rw [hinv_eq, evalStep_Ap_a, single_at_self_n3] at hsa_i
          have hsa_i' : (evalStep s : X k 3).a i = (1 : Fin 3) := hsa_i
          cases s with
          | Ap j =>
            rw [evalStep_Ap_a] at hsa_i'
            by_cases hij : i = j
            · subst hij; rfl
            · exfalso
              have h0 : single (n := 3) j (1 : Fin 3) i = (0 : Fin 3) := by
                show (if i = j then (1 : Fin 3) else 0) = (0 : Fin 3)
                rw [if_neg hij]
              rw [h0] at hsa_i'
              exact one_ne_zero_fin3 hsa_i'.symm
          | Am j =>
            rw [evalStep_Am_a] at hsa_i'
            by_cases hij : i = j
            · subst hij
              rw [single_at_self_n3] at hsa_i'
              exfalso
              rw [negFin_3_eq_two] at hsa_i'
              exact absurd hsa_i' (by decide)
            · exfalso
              have h0 : single (n := 3) j (negFin 3) i = (0 : Fin 3) := by
                show (if i = j then negFin 3 else 0) = (0 : Fin 3)
                rw [if_neg hij]
              rw [h0] at hsa_i'
              exact one_ne_zero_fin3 hsa_i'.symm
          | Cp j =>
            exfalso
            rw [evalStep_Cp_a] at hsa_i'
            exact one_ne_zero_fin3 hsa_i'.symm
          | Cm j =>
            exfalso
            rw [evalStep_Cm_a] at hsa_i'
            exact one_ne_zero_fin3 hsa_i'.symm
        | Cp i =>
          -- invStep d = Cm i.  (evalStep (Cm i)).c = single i (negFin 3).
          show s = Step.Cm i
          have hsc_i := hsc i
          have hinv_eq : invStep (Step.Cp i) = Step.Cm i := rfl
          rw [hinv_eq, evalStep_Cm_c, single_at_self_n3] at hsc_i
          have hsc_i' : (evalStep s : X k 3).c i = negFin 3 := hsc_i
          cases s with
          | Ap j =>
            exfalso
            rw [evalStep_Ap_c] at hsc_i'
            exact negFin_3_ne_zero hsc_i'.symm
          | Am j =>
            exfalso
            rw [evalStep_Am_c] at hsc_i'
            exact negFin_3_ne_zero hsc_i'.symm
          | Cp j =>
            rw [evalStep_Cp_c] at hsc_i'
            by_cases hij : i = j
            · subst hij
              rw [single_at_self_n3] at hsc_i'
              exfalso
              rw [negFin_3_eq_two] at hsc_i'
              exact absurd hsc_i' (by decide)
            · exfalso
              have h0 : single (n := 3) j (1 : Fin 3) i = (0 : Fin 3) := by
                show (if i = j then (1 : Fin 3) else 0) = (0 : Fin 3)
                rw [if_neg hij]
              rw [h0] at hsc_i'
              exact negFin_3_ne_zero hsc_i'.symm
          | Cm j =>
            rw [evalStep_Cm_c] at hsc_i'
            by_cases hij : i = j
            · subst hij; rfl
            · exfalso
              have h0 : single (n := 3) j (negFin 3) i = (0 : Fin 3) := by
                show (if i = j then negFin 3 else 0) = (0 : Fin 3)
                rw [if_neg hij]
              rw [h0] at hsc_i'
              exact negFin_3_ne_zero hsc_i'.symm
        | Cm i =>
          -- invStep d = Cp i.  (evalStep (Cp i)).c = single i 1.
          have hsc_i := hsc i
          show s = Step.Cp i
          have hinv_eq : invStep (Step.Cm i) = Step.Cp i := rfl
          rw [hinv_eq, evalStep_Cp_c, single_at_self_n3] at hsc_i
          have hsc_i' : (evalStep s : X k 3).c i = (1 : Fin 3) := hsc_i
          cases s with
          | Ap j =>
            exfalso
            rw [evalStep_Ap_c] at hsc_i'
            exact one_ne_zero_fin3 hsc_i'.symm
          | Am j =>
            exfalso
            rw [evalStep_Am_c] at hsc_i'
            exact one_ne_zero_fin3 hsc_i'.symm
          | Cp j =>
            rw [evalStep_Cp_c] at hsc_i'
            by_cases hij : i = j
            · subst hij; rfl
            · exfalso
              have h0 : single (n := 3) j (1 : Fin 3) i = (0 : Fin 3) := by
                show (if i = j then (1 : Fin 3) else 0) = (0 : Fin 3)
                rw [if_neg hij]
              rw [h0] at hsc_i'
              exact one_ne_zero_fin3 hsc_i'.symm
          | Cm j =>
            rw [evalStep_Cm_c] at hsc_i'
            by_cases hij : i = j
            · subst hij
              rw [single_at_self_n3] at hsc_i'
              exfalso
              rw [negFin_3_eq_two] at hsc_i'
              exact absurd hsc_i' (by decide)
            · exfalso
              have h0 : single (n := 3) j (negFin 3) i = (0 : Fin 3) := by
                show (if i = j then negFin 3 else 0) = (0 : Fin 3)
                rw [if_neg hij]
              rw [h0] at hsc_i'
              exact one_ne_zero_fin3 hsc_i'.symm
      -- hs_eq : s = invStep d.  Subst into hs:
      -- evalStep (invStep d) = zEpsPow k 3 (qSign (toSignedAxis d)) * evalStep (invStep d).
      -- So 1 = zEpsPow k 3 (qSign (toSignedAxis d)), contradicting Z ≠ 1 / invX Z ≠ 1.
      subst hs_eq
      -- hs : evalStep (invStep d) = zEpsPow k 3 (qSign (toSignedAxis d)) * evalStep (invStep d)
      have hzep : zEpsPow k 3 (qSign (toSignedAxis d)) = (1 : X k 3) := by
        have h1 : zEpsPow k 3 (qSign (toSignedAxis d)) * evalStep (invStep d)
                  = (1 : X k 3) * evalStep (invStep d) := by
          rw [← hs, one_mul_X]
        -- right-cancel via mul_invX.
        have h2 : zEpsPow k 3 (qSign (toSignedAxis d))
                  = zEpsPow k 3 (qSign (toSignedAxis d)) * (1 : X k 3) := (mul_one_X _ _ _).symm
        rw [h2, ← mul_invX k 3 (evalStep (invStep d))]
        rw [← mul_assoc_X, h1, mul_assoc_X, mul_invX, mul_one_X]
      -- Now hzep : zEpsPow k 3 (qSign (toSignedAxis d)) = 1.  But qSign ∈ {-1, 1}, both giving
      -- Z or Z⁻¹, neither of which equals 1.  Establish Z ≠ 1 first via the .z coord.
      have hZne1 : (Z k 3) ≠ (1 : X k 3) := by
        intro h
        have hz : ((Z k 3).z).val = ((1 : X k 3).z).val := by rw [h]
        have hL : ((Z k 3).z).val = 1 := rfl
        have hR : ((1 : X k 3).z).val = 0 := rfl
        rw [hL, hR] at hz
        exact absurd hz (by decide)
      rcases qSign_eq_neg_one_or_one_step d with hq | hq
      · rw [hq, zEpsPow_one] at hzep
        exact hZne1 hzep
      · -- invX Z = 1 ⟹ Z * invX Z = Z * 1 = Z, but also Z * invX Z = 1 (mul_invX), so Z = 1.
        rw [hq, zEpsPow_neg_one] at hzep
        have h1 : Z k 3 * invX k 3 (Z k 3) = (1 : X k 3) := mul_invX k 3 (Z k 3)
        rw [hzep, mul_one_X] at h1
        exact hZne1 h1

/-! ### Section F: H2 — partial — the middle witness `p · evalStep d` -/

/-- Helper: `Z ≠ 1` in `X k 3`. -/
theorem Z_ne_one_X_k_3 (k : Nat) [NeZero k] : (Z k 3) ≠ (1 : X k 3) := by
  intro h
  have hz : ((Z k 3).z).val = ((1 : X k 3).z).val := by rw [h]
  have hL : ((Z k 3).z).val = 1 := rfl
  have hR : ((1 : X k 3).z).val = 0 := rfl
  rw [hL, hR] at hz
  exact absurd hz (by decide)

theorem invX_Z_ne_one_X_k_3 (k : Nat) [NeZero k] : invX k 3 (Z k 3) ≠ (1 : X k 3) := by
  intro h
  have h1 : Z k 3 * invX k 3 (Z k 3) = (1 : X k 3) := mul_invX k 3 (Z k 3)
  rw [h, mul_one_X] at h1
  exact Z_ne_one_X_k_3 k h1

theorem zEpsPow_ne_one_of_nonzero (k : Nat) [NeZero k] (e : Int)
    (he : e = 1 ∨ e = -1) :
    zEpsPow k 3 e ≠ (1 : X k 3) := by
  rcases he with h | h
  · rw [h, zEpsPow_one]; exact Z_ne_one_X_k_3 k
  · rw [h, zEpsPow_neg_one]; exact invX_Z_ne_one_X_k_3 k

/-- **H2 existence (partial).**  `p · evalStep d` is a 2-step middle between `p`
and `q = p · evalStep d · evalStep d`.  Both adjacencies are direct from
`blackAdjP` via `evalStep d`.

The uniqueness clause (that any `y` with `blackAdjP p y` and `blackAdjP y q`
equals `p · evalStep d`) is supplied by `twoStepUnique_of_step_sq` below. -/
theorem twoStep_witness_of_step_sq {k : Nat} [NeZero k] (p : X k 3) (d : Step k) :
    blackAdjP k 3 p (p * evalStep d) ∧
      blackAdjP k 3 (p * evalStep d) (p * evalStep d * evalStep d) := by
  refine ⟨⟨d, rfl⟩, ⟨d, rfl⟩⟩

/-! ### Section G: H2 — uniqueness via the torus two-step double identity (`n = 3`) -/

/-- Associativity of `Fin 3` addition (kernel `decide`). -/
theorem fin3_add_assoc : ∀ a b c : Fin 3, (a + b) + c = a + (b + c) := by decide

/-- Left cancellation of `Fin 3` addition (kernel `decide`). -/
theorem fin3_add_left_cancel : ∀ a b c : Fin 3, a + b = a + c → b = c := by decide

/-- `single i v j` written as an explicit `if` (definitional). -/
theorem single_eq_ite {k : Nat} (i : Fin k) (v : Fin 3) (j : Fin k) :
    single (n := 3) i v j = (if j = i then v else 0) := rfl

-- The H2 core below is a 64-leaf (4×4×4) mechanical case-split that runs just
-- past the default heartbeat budget; raise it locally (2×).
set_option maxHeartbeats 400000 in
/-- **H2 torus core (`n = 3`).**  In the `n = 3` torus, a two-step walk
`torusStep t (torusStep s v)` that equals the doubled walk
`torusStep d (torusStep d v)` forces `s = d` and `t = d`.

Bespoke to `n = 3`: `torusStep` adds `evalStep`'s single `±1` torus displacement
(`Ap i`: `+1` at a-coord `i`; `Am i`: `negFin 3 = 2 ≡ -1` at a-coord `i`;
`Cp i`: `+1` at c-coord `i`; `Cm i`: `-1` at c-coord `i`).  Cancelling `v`
coordinatewise gives, per coordinate, `disp(s) + disp(t) = 2·disp(d)`; at `n = 3`
the right side is supported on exactly one cell with value `±2 ≡ ∓1 ≠ 0`, which
pins `s` and `t` onto `d`'s block / axis with `d`'s sign. -/
theorem torus_two_step_eq_double
    {k : Nat} [NeZero k] (s t d : Step k) (v : Torus k 3)
    (h : torusStep t (torusStep s v) = torusStep d (torusStep d v)) :
    s = d ∧ t = d := by
  -- Extract the per-coordinate `.a` / `.c` equations from `h`.
  have ha_full : ∀ j,
      (v.1 j + (evalStep s : X k 3).a j) + (evalStep t : X k 3).a j
        = (v.1 j + (evalStep d : X k 3).a j) + (evalStep d : X k 3).a j := by
    intro j; exact congrFun (congrArg Prod.fst h) j
  have hc_full : ∀ j,
      (v.2 j + (evalStep s : X k 3).c j) + (evalStep t : X k 3).c j
        = (v.2 j + (evalStep d : X k 3).c j) + (evalStep d : X k 3).c j := by
    intro j; exact congrFun (congrArg Prod.snd h) j
  -- Strip the arbitrary `v.1 j` / `v.2 j` via assoc + left-cancel.
  have ha : ∀ j,
      (evalStep s : X k 3).a j + (evalStep t : X k 3).a j
        = (evalStep d : X k 3).a j + (evalStep d : X k 3).a j := by
    intro j
    have h1 := ha_full j
    rw [fin3_add_assoc, fin3_add_assoc] at h1
    exact fin3_add_left_cancel _ _ _ h1
  have hc : ∀ j,
      (evalStep s : X k 3).c j + (evalStep t : X k 3).c j
        = (evalStep d : X k 3).c j + (evalStep d : X k 3).c j := by
    intro j
    have h1 := hc_full j
    rw [fin3_add_assoc, fin3_add_assoc] at h1
    exact fin3_add_left_cancel _ _ _ h1
  -- Case on `d`, `s`, `t` (4×4×4 leaves) with blocks `i`, `js`, `jt`; discharge
  -- each leaf with concrete Fin 3 arithmetic at the three active indices.
  cases d <;> cases s <;> cases t <;>
    (rename_i i js jt
     have A1 := ha i; have A2 := ha js; have A3 := ha jt
     have C1 := hc i; have C2 := hc js; have C3 := hc jt
     clear ha hc ha_full hc_full h
     simp only [evalStep_Ap_a, evalStep_Am_a, evalStep_Cp_a, evalStep_Cm_a,
       evalStep_Ap_c, evalStep_Am_c, evalStep_Cp_c, evalStep_Cm_c,
       single_at_self_n3, single_eq_ite, negFin_3_eq_two] at A1 A2 A3 C1 C2 C3
     repeat' first
       | split at A1 | split at A2 | split at A3
       | split at C1 | split at C2 | split at C3
     all_goals (subst_vars <;>
       first
       | exact ⟨rfl, rfl⟩
       | contradiction
       | exact absurd A1 (by decide)
       | exact absurd A2 (by decide)
       | exact absurd A3 (by decide)
       | exact absurd C1 (by decide)
       | exact absurd C2 (by decide)
       | exact absurd C3 (by decide)))

/-- **H2 (uniqueness of the 2-step middle).**  For `q = p · evalStep d · evalStep d`
the middle vertex `p · evalStep d` is the *unique* black 2-step witness between
`p` and `q`.  Existence is `twoStep_witness_of_step_sq`; uniqueness reduces (via
`projT` and `projT_mul_evalStep`) to the torus two-step double identity
`torus_two_step_eq_double`. -/
theorem twoStepUnique_of_step_sq {k : Nat} [NeZero k] (p : X k 3) (d : Step k) :
    twoStepUnique p (p * evalStep d * evalStep d) := by
  refine ⟨p * evalStep d, ⟨d, rfl⟩, ⟨d, rfl⟩, ?_⟩
  rintro y ⟨s, hy⟩ ⟨t, hq⟩
  -- Substitute the witness `y = p * evalStep s` into the second adjacency.
  subst hy
  -- `hq : p * evalStep d * evalStep d = p * evalStep s * evalStep t`.
  -- Project to the torus.
  have hproj : torusStep t (torusStep s (projT p))
             = torusStep d (torusStep d (projT p)) := by
    have hX : projT (p * evalStep s * evalStep t)
            = projT (p * evalStep d * evalStep d) := by rw [hq]
    rw [projT_mul_evalStep, projT_mul_evalStep,
        projT_mul_evalStep, projT_mul_evalStep] at hX
    exact hX
  -- The torus core forces `s = d`.
  have hsd : s = d := (torus_two_step_eq_double s t d (projT p) hproj).1
  -- Hence `y = p * evalStep s = p * evalStep d`.
  rw [hsd]

/-! ### Section H: the perpendicular generator `crossStep` and `D²` rewrites (`n = 3`)

This section lands the **witness pieces** of H3 (`degInBall2Eq2`) for the square
`q = p · evalStep d · evalStep d`.  Besides the obvious "back-step" witness
`u = q · evalStep (invStep d) = p · evalStep d`, there is a *second* black
neighbour of `q` lying inside the ball `distLe … 2 p`, obtained by stepping along
the **positive perpendicular axis** `crossStep d` instead.  The two witnesses are
distinct, which (with the later coverage clause) pins the in-ball black-degree of
`q` at exactly 2.

The crux is `step_sq_crossStep`, a genuinely `n = 3` identity proved by the
commutator-collapse route (Route A): commute `evalStep d` past
`evalStep (crossStep d)` twice (picking up `zEpsPow k 3 q` each time via
`commute_epsilon_relation`), collapse the cube `D³ = zEpsPow k 3 q`, and finally
use that the central element has order 3 at `n = 3` (`zEpsPow k 3 q` cubed `= 1`).
-/

/-- The **positive perpendicular generator**: from an `a`-axis step (either sign)
go to the *positive* `c`-axis step on the same block, and vice versa.  Crucially
this is `+`-signed regardless of `d`'s sign — the audited convention. -/
def crossStep {k : Nat} : Step k → Step k
  | Step.Ap i => Step.Cp i
  | Step.Am i => Step.Cp i
  | Step.Cp i => Step.Ap i
  | Step.Cm i => Step.Ap i

/-- **Back-step square identity.**  `(D · D) · D⁻¹ = D` where `D = evalStep d`
and `D⁻¹ = evalStep (invStep d)`.  Pure group algebra, `n`-independent. -/
theorem step_sq_invStep {k : Nat} [NeZero k] (d : Step k) :
    (evalStep d * evalStep d) * evalStep (invStep d) = (evalStep d : X k 3) := by
  rw [mul_assoc_X, evalStep_invStep, mul_invX, mul_one_X]

/-! #### Central order-3 facts at `n = 3` -/

/-- `Z³ = 1` in `X k 3`.  The horizontal coordinates of `Z` are zero, so the
product accumulates only the central coordinate: `1 + 1 + 1 = 3 ≡ 0 (mod 3)`. -/
theorem Z_cube_eq_one_n3 (k : Nat) [NeZero k] :
    Z k 3 * Z k 3 * Z k 3 = (1 : X k 3) := by
  apply X.ext
  · funext j
    show (0 : Fin 3) + (0 : Fin 3) + (0 : Fin 3) = (0 : Fin 3)
    decide
  · funext j
    show (0 : Fin 3) + (0 : Fin 3) + (0 : Fin 3) = (0 : Fin 3)
    decide
  · apply Fin.ext
    -- Compute the `.z.val` of `Z*Z*Z` by unfolding the multiplication twice.
    -- Inner product `Z*Z` first.
    have h0val : (0 : Fin 3).val = 0 := rfl
    have hZzval : (Z k 3).z.val = 1 := rfl
    -- `.z.val` of `Z*Z`.
    have hZZ : ((Z k 3 * Z k 3).z).val = 2 := by
      show ((Z k 3).z.val + (Z k 3).z.val
            + sumFin k (fun i => ((Z k 3).a i).val * ((Z k 3).c i).val)
            + sumFin k (fun i => (((Z k 3).a i).val + ((Z k 3).a i).val) / 3)
            + k * 3
            - sumFin k (fun i => (((Z k 3).c i).val + ((Z k 3).c i).val) / 3)) % 3
          = 2
      have hcross : sumFin k (fun i => ((Z k 3).a i).val * ((Z k 3).c i).val) = 0 :=
        sumFin_eq_zero (fun _ => by
          show ((0 : Fin 3).val) * ((0 : Fin 3).val) = 0; rw [h0val])
      have hcA : sumFin k (fun i => (((Z k 3).a i).val + ((Z k 3).a i).val) / 3) = 0 :=
        sumFin_eq_zero (fun _ => by
          show ((0 : Fin 3).val + (0 : Fin 3).val) / 3 = 0; rfl)
      have hcC : sumFin k (fun i => (((Z k 3).c i).val + ((Z k 3).c i).val) / 3) = 0 :=
        sumFin_eq_zero (fun _ => by
          show ((0 : Fin 3).val + (0 : Fin 3).val) / 3 = 0; rfl)
      rw [hZzval, hcross, hcA, hcC]
      show (1 + 1 + 0 + 0 + k * 3 - 0) % 3 = 2
      have heq : 1 + 1 + 0 + 0 + k * 3 - 0 = 2 + k * 3 := by omega
      rw [heq, Nat.add_mul_mod_self_right]
    -- Now `.z.val` of `(Z*Z)*Z`.
    show (((Z k 3 * Z k 3).z).val + (Z k 3).z.val
          + sumFin k (fun i => ((Z k 3 * Z k 3).a i).val * ((Z k 3).c i).val)
          + sumFin k (fun i => (((Z k 3 * Z k 3).a i).val + ((Z k 3).a i).val) / 3)
          + k * 3
          - sumFin k (fun i => (((Z k 3 * Z k 3).c i).val + ((Z k 3).c i).val) / 3)) % 3
        = ((1 : X k 3).z).val
    -- `(Z*Z).a i = 0`, `(Z*Z).c i = 0`, `Z.a i = Z.c i = 0`.
    have hZZa : ∀ i, ((Z k 3 * Z k 3).a i).val = 0 := fun i => by
      show ((0 : Fin 3) + (0 : Fin 3)).val = 0; rfl
    have hZZc : ∀ i, ((Z k 3 * Z k 3).c i).val = 0 := fun i => by
      show ((0 : Fin 3) + (0 : Fin 3)).val = 0; rfl
    have hZa0 : ∀ i, ((Z k 3).a i).val = 0 := fun _ => rfl
    have hZc0 : ∀ i, ((Z k 3).c i).val = 0 := fun _ => rfl
    have hcross : sumFin k (fun i => ((Z k 3 * Z k 3).a i).val * ((Z k 3).c i).val) = 0 :=
      sumFin_eq_zero (fun i => by rw [hZZa i]; exact Nat.zero_mul _)
    have hcA : sumFin k (fun i => (((Z k 3 * Z k 3).a i).val + ((Z k 3).a i).val) / 3) = 0 :=
      sumFin_eq_zero (fun i => by rw [hZZa i, hZa0 i])
    have hcC : sumFin k (fun i => (((Z k 3 * Z k 3).c i).val + ((Z k 3).c i).val) / 3) = 0 :=
      sumFin_eq_zero (fun i => by rw [hZZc i, hZc0 i])
    rw [hZZ, hZzval, hcross, hcA, hcC]
    show (2 + 1 + 0 + 0 + k * 3 - 0) % 3 = ((1 : X k 3).z).val
    have hR : ((1 : X k 3).z).val = 0 := rfl
    rw [hR]
    have heq : 2 + 1 + 0 + 0 + k * 3 - 0 = 3 * (k + 1) := by omega
    rw [heq, Nat.mul_mod_right]

/-- `(Z⁻¹)³ = 1` in `X k 3`.  Derived from `Z³ = 1`: since `Z` is central,
`Z⁻¹ = Z⁻¹ · Z³ = (Z⁻¹·Z)·Z² = Z²`, hence `(Z⁻¹)³ = Z⁶ = (Z³)² = 1`. -/
theorem invX_Z_cube_eq_one_n3 (k : Nat) [NeZero k] :
    invX k 3 (Z k 3) * invX k 3 (Z k 3) * invX k 3 (Z k 3) = (1 : X k 3) := by
  -- First: invX Z = Z * Z.
  have hZ3 := Z_cube_eq_one_n3 k
  have hinv_eq : invX k 3 (Z k 3) = Z k 3 * Z k 3 := by
    calc invX k 3 (Z k 3)
        = invX k 3 (Z k 3) * (1 : X k 3) := (mul_one_X k 3 _).symm
      _ = invX k 3 (Z k 3) * (Z k 3 * Z k 3 * Z k 3) := by rw [hZ3]
      _ = invX k 3 (Z k 3) * (Z k 3 * (Z k 3 * Z k 3)) := by rw [mul_assoc_X]
      _ = (invX k 3 (Z k 3) * Z k 3) * (Z k 3 * Z k 3) := by rw [mul_assoc_X]
      _ = (1 : X k 3) * (Z k 3 * Z k 3) := by rw [invX_mul]
      _ = Z k 3 * Z k 3 := one_mul_X k 3 _
  rw [hinv_eq]
  -- Goal: (Z*Z)*(Z*Z)*(Z*Z) = 1.  Reassociate to expose two cubes and collapse.
  calc Z k 3 * Z k 3 * (Z k 3 * Z k 3) * (Z k 3 * Z k 3)
      = Z k 3 * (Z k 3 * (Z k 3 * Z k 3)) * (Z k 3 * Z k 3) := by
          rw [mul_assoc_X k 3 (Z k 3) (Z k 3) (Z k 3 * Z k 3)]
    _ = Z k 3 * (Z k 3 * Z k 3 * Z k 3) * (Z k 3 * Z k 3) := by
          rw [mul_assoc_X k 3 (Z k 3) (Z k 3) (Z k 3)]
    _ = Z k 3 * (Z k 3 * Z k 3 * Z k 3 * (Z k 3 * Z k 3)) := by
          rw [mul_assoc_X k 3 (Z k 3) (Z k 3 * Z k 3 * Z k 3) (Z k 3 * Z k 3)]
    _ = Z k 3 * ((1 : X k 3) * (Z k 3 * Z k 3)) := by rw [hZ3]
    _ = Z k 3 * (Z k 3 * Z k 3) := by rw [one_mul_X k 3 (Z k 3 * Z k 3)]
    _ = Z k 3 * Z k 3 * Z k 3 := by rw [← mul_assoc_X k 3 (Z k 3) (Z k 3) (Z k 3)]
    _ = (1 : X k 3) := hZ3

/-- The central cube collapses at `n = 3`: `(zEpsPow k 3 q)³ = 1` for
`q ∈ {1, -1}`. -/
theorem zEpsPow_cube_eq_one_n3 (k : Nat) [NeZero k] (q : Int) (hq : q = 1 ∨ q = -1) :
    zEpsPow k 3 q * zEpsPow k 3 q * zEpsPow k 3 q = (1 : X k 3) := by
  rcases hq with h | h
  · rw [h, zEpsPow_one]; exact Z_cube_eq_one_n3 k
  · rw [h, zEpsPow_neg_one]; exact invX_Z_cube_eq_one_n3 k

/-- **`ε`-value along the perpendicular.**  `ε (toSignedAxis d) (toSignedAxis
(crossStep d)) = qSign (toSignedAxis d)`.  Concrete per constructor (audited
sign convention). -/
theorem epsilon_crossStep {k : Nat} (d : Step k) :
    epsilon (toSignedAxis d) (toSignedAxis (crossStep d))
      = qSign (toSignedAxis d) := by
  cases d with
  | Ap i =>
    show epsilon ((Sign.pos, Axis.AAxis i) : SignedAxis k)
          ((Sign.pos, Axis.CAxis i) : SignedAxis k) = qSign (toSignedAxis (Step.Ap i))
    rw [epsilon_AAxis_CAxis, if_pos rfl]; rfl
  | Am i =>
    show epsilon ((Sign.neg, Axis.AAxis i) : SignedAxis k)
          ((Sign.pos, Axis.CAxis i) : SignedAxis k) = qSign (toSignedAxis (Step.Am i))
    rw [epsilon_AAxis_CAxis, if_pos rfl]; rfl
  | Cp i =>
    show epsilon ((Sign.pos, Axis.CAxis i) : SignedAxis k)
          ((Sign.pos, Axis.AAxis i) : SignedAxis k) = qSign (toSignedAxis (Step.Cp i))
    rw [epsilon_CAxis_AAxis, if_pos rfl]; rfl
  | Cm i =>
    show epsilon ((Sign.neg, Axis.CAxis i) : SignedAxis k)
          ((Sign.pos, Axis.AAxis i) : SignedAxis k) = qSign (toSignedAxis (Step.Cm i))
    rw [epsilon_CAxis_AAxis, if_pos rfl]; rfl

/-- **Commutation of `D` past `Xc`.**  `D · Xc = Xc · D · zEpsPow k 3 q` where
`D = evalStep d`, `Xc = evalStep (crossStep d)`, `q = qSign (toSignedAxis d)`.
Direct specialization of `commute_epsilon_relation` along `crossStep`. -/
theorem evalStep_comm_crossStep {k : Nat} [NeZero k] (d : Step k) :
    evalStep d * evalStep (crossStep d)
      = evalStep (crossStep d) * evalStep d
          * zEpsPow k 3 (qSign (toSignedAxis d)) := by
  have h := commute_epsilon_relation k 3 (toSignedAxis d) (toSignedAxis (crossStep d))
  rw [signedAxisStep_toSignedAxis, signedAxisStep_toSignedAxis, epsilon_crossStep] at h
  exact h

/-! ### Section I: the crux `step_sq_crossStep` (`n = 3`, Route A) -/

/-- **The perpendicular square identity (CRUX, `n = 3`).**
`(D · D) · Xc = Xc · D⁻¹` where `D = evalStep d`, `Xc = evalStep (crossStep d)`,
`D⁻¹ = evalStep (invStep d)`.

Route A (commutator collapse).  Set `z = zEpsPow k 3 q`, `q = qSign (toSignedAxis
d)`.  Commuting `D` past `Xc` twice (via `evalStep_comm_crossStep`, central `z`)
gives `D·D·Xc = Xc·D·D·z²`.  The cube `D·D·D = z` (`evalStep_cube_eq_qSign_step`)
yields `D·D = z·D⁻¹`, so the right side becomes `Xc·D⁻¹·z³`.  At `n = 3` the
center has order 3 (`zEpsPow_cube_eq_one_n3`), so `z³ = 1` and the claim follows. -/
theorem step_sq_crossStep {k : Nat} [NeZero k] (d : Step k) :
    ((evalStep d : X k 3) * evalStep d) * evalStep (crossStep d)
      = evalStep (crossStep d) * evalStep (invStep d) := by
  -- Abbreviating: D, Xc, Dinv, z := zEpsPow k 3 q.
  have hcomm := evalStep_comm_crossStep (k := k) d
  have hq := qSign_eq_neg_one_or_one_step d
  -- Central commutation of z with anything.
  have hzc : ∀ x : X k 3,
      zEpsPow k 3 (qSign (toSignedAxis d)) * x
        = x * zEpsPow k 3 (qSign (toSignedAxis d)) :=
    fun x => zEpsPow_mul_comm k 3 (qSign (toSignedAxis d)) x
  -- z³ = 1 at n = 3.
  have hz3 : zEpsPow k 3 (qSign (toSignedAxis d))
              * zEpsPow k 3 (qSign (toSignedAxis d))
              * zEpsPow k 3 (qSign (toSignedAxis d)) = (1 : X k 3) :=
    zEpsPow_cube_eq_one_n3 k _ hq
  -- Step (c): D*D*Xc = Xc*D*D*(z*z).
  have hc : evalStep d * evalStep d * evalStep (crossStep d)
            = evalStep (crossStep d) * evalStep d * evalStep d
                * (zEpsPow k 3 (qSign (toSignedAxis d))
                    * zEpsPow k 3 (qSign (toSignedAxis d))) := by
    calc evalStep d * evalStep d * evalStep (crossStep d)
        = evalStep d * (evalStep d * evalStep (crossStep d)) := by
            rw [mul_assoc_X k 3 (evalStep d) (evalStep d) (evalStep (crossStep d))]
      _ = evalStep d
            * (evalStep (crossStep d) * evalStep d
                * zEpsPow k 3 (qSign (toSignedAxis d))) := by rw [hcomm]
      _ = evalStep d
            * (evalStep (crossStep d)
                * (evalStep d * zEpsPow k 3 (qSign (toSignedAxis d)))) := by
            rw [mul_assoc_X k 3 (evalStep (crossStep d)) (evalStep d)
                  (zEpsPow k 3 (qSign (toSignedAxis d)))]
      _ = evalStep d * evalStep (crossStep d)
            * (evalStep d * zEpsPow k 3 (qSign (toSignedAxis d))) := by
            rw [← mul_assoc_X k 3 (evalStep d) (evalStep (crossStep d))
                  (evalStep d * zEpsPow k 3 (qSign (toSignedAxis d)))]
      _ = (evalStep (crossStep d) * evalStep d
            * zEpsPow k 3 (qSign (toSignedAxis d)))
            * (evalStep d * zEpsPow k 3 (qSign (toSignedAxis d))) := by rw [hcomm]
      _ = evalStep (crossStep d) * evalStep d
            * (zEpsPow k 3 (qSign (toSignedAxis d))
                * (evalStep d * zEpsPow k 3 (qSign (toSignedAxis d)))) := by
            rw [mul_assoc_X k 3 (evalStep (crossStep d) * evalStep d)
                  (zEpsPow k 3 (qSign (toSignedAxis d)))
                  (evalStep d * zEpsPow k 3 (qSign (toSignedAxis d)))]
      _ = evalStep (crossStep d) * evalStep d
            * ((zEpsPow k 3 (qSign (toSignedAxis d)) * evalStep d)
                * zEpsPow k 3 (qSign (toSignedAxis d))) := by
            rw [← mul_assoc_X k 3 (zEpsPow k 3 (qSign (toSignedAxis d))) (evalStep d)
                  (zEpsPow k 3 (qSign (toSignedAxis d)))]
      _ = evalStep (crossStep d) * evalStep d
            * ((evalStep d * zEpsPow k 3 (qSign (toSignedAxis d)))
                * zEpsPow k 3 (qSign (toSignedAxis d))) := by rw [hzc (evalStep d)]
      _ = evalStep (crossStep d) * evalStep d
            * (evalStep d * (zEpsPow k 3 (qSign (toSignedAxis d))
                * zEpsPow k 3 (qSign (toSignedAxis d)))) := by
            rw [mul_assoc_X k 3 (evalStep d) (zEpsPow k 3 (qSign (toSignedAxis d)))
                  (zEpsPow k 3 (qSign (toSignedAxis d)))]
      _ = evalStep (crossStep d) * evalStep d * evalStep d
            * (zEpsPow k 3 (qSign (toSignedAxis d))
                * zEpsPow k 3 (qSign (toSignedAxis d))) := by
            rw [← mul_assoc_X k 3 (evalStep (crossStep d) * evalStep d) (evalStep d)
                  (zEpsPow k 3 (qSign (toSignedAxis d))
                    * zEpsPow k 3 (qSign (toSignedAxis d)))]
  -- Step (d): D*D = z * D⁻¹.
  have hcube := evalStep_cube_eq_qSign_step (k := k) d
  -- hcube : D*D*D = z.
  have hDD : evalStep d * evalStep d
            = zEpsPow k 3 (qSign (toSignedAxis d)) * evalStep (invStep d) := by
    -- D*D = (D*D*D)*D⁻¹ = z * D⁻¹.
    calc evalStep d * evalStep d
        = (evalStep d * evalStep d) * (1 : X k 3) := (mul_one_X k 3 _).symm
      _ = (evalStep d * evalStep d) * (evalStep d * evalStep (invStep d)) := by
            rw [evalStep_invStep, mul_invX]
      _ = (evalStep d * evalStep d * evalStep d) * evalStep (invStep d) := by
            rw [← mul_assoc_X k 3 (evalStep d * evalStep d) (evalStep d)
                  (evalStep (invStep d))]
      _ = zEpsPow k 3 (qSign (toSignedAxis d)) * evalStep (invStep d) := by rw [hcube]
  -- Combine: substitute hDD into hc and collapse z³ = 1.
  rw [hc, mul_assoc_X k 3 (evalStep (crossStep d)) (evalStep d) (evalStep d), hDD]
  -- Goal: Xc * (z * D⁻¹) * (z * z) = Xc * D⁻¹.
  calc evalStep (crossStep d)
        * (zEpsPow k 3 (qSign (toSignedAxis d)) * evalStep (invStep d))
        * (zEpsPow k 3 (qSign (toSignedAxis d))
            * zEpsPow k 3 (qSign (toSignedAxis d)))
      = evalStep (crossStep d)
          * (evalStep (invStep d) * zEpsPow k 3 (qSign (toSignedAxis d)))
          * (zEpsPow k 3 (qSign (toSignedAxis d))
              * zEpsPow k 3 (qSign (toSignedAxis d))) := by
          rw [hzc (evalStep (invStep d))]
    _ = evalStep (crossStep d) * evalStep (invStep d)
          * zEpsPow k 3 (qSign (toSignedAxis d))
          * (zEpsPow k 3 (qSign (toSignedAxis d))
              * zEpsPow k 3 (qSign (toSignedAxis d))) := by
          rw [← mul_assoc_X k 3 (evalStep (crossStep d)) (evalStep (invStep d))
                (zEpsPow k 3 (qSign (toSignedAxis d)))]
    _ = evalStep (crossStep d) * evalStep (invStep d)
          * (zEpsPow k 3 (qSign (toSignedAxis d))
              * (zEpsPow k 3 (qSign (toSignedAxis d))
                  * zEpsPow k 3 (qSign (toSignedAxis d)))) := by
          rw [mul_assoc_X k 3 (evalStep (crossStep d) * evalStep (invStep d))
                (zEpsPow k 3 (qSign (toSignedAxis d)))
                (zEpsPow k 3 (qSign (toSignedAxis d))
                  * zEpsPow k 3 (qSign (toSignedAxis d)))]
    _ = evalStep (crossStep d) * evalStep (invStep d)
          * (zEpsPow k 3 (qSign (toSignedAxis d))
              * zEpsPow k 3 (qSign (toSignedAxis d))
              * zEpsPow k 3 (qSign (toSignedAxis d))) := by
          rw [← mul_assoc_X k 3 (zEpsPow k 3 (qSign (toSignedAxis d)))
                (zEpsPow k 3 (qSign (toSignedAxis d)))
                (zEpsPow k 3 (qSign (toSignedAxis d)))]
    _ = evalStep (crossStep d) * evalStep (invStep d) * (1 : X k 3) := by rw [hz3]
    _ = evalStep (crossStep d) * evalStep (invStep d) := mul_one_X k 3 _

/-! ### Section J: WITNESS facts for the in-ball degree-2 of the square (`n = 3`)

For `q = p · evalStep d · evalStep d` we exhibit two *distinct* black neighbours
of `q` that both lie in the radius-2 ball around `p`:

  * `u := p · evalStep d`  — the obvious back-step (`q · D⁻¹ = u`);
  * `v := p · evalStep (crossStep d) · evalStep (invStep d)` — the perpendicular
    detour (`q · Xc = v` by `step_sq_crossStep`).

These four named theorems supply the WITNESS half of H3 (`degInBall2Eq2`); the
coverage clause (that there are no *other* in-ball neighbours) is a later packet. -/

/-- `q · evalStep (invStep d) = p · evalStep d`, the p-shifted form of
`step_sq_invStep`. -/
theorem qInv_eq_u_step_sq {k : Nat} [NeZero k] (p : X k 3) (d : Step k) :
    (p * evalStep d * evalStep d) * evalStep (invStep d) = p * evalStep d := by
  rw [mul_assoc_X k 3 p (evalStep d) (evalStep d),
      mul_assoc_X k 3 p (evalStep d * evalStep d) (evalStep (invStep d)),
      step_sq_invStep]

/-- `q · evalStep (crossStep d) = p · evalStep (crossStep d) · evalStep (invStep
d)`, the p-shifted form of `step_sq_crossStep`. -/
theorem qCross_eq_v_step_sq {k : Nat} [NeZero k] (p : X k 3) (d : Step k) :
    (p * evalStep d * evalStep d) * evalStep (crossStep d)
      = p * evalStep (crossStep d) * evalStep (invStep d) := by
  rw [mul_assoc_X k 3 p (evalStep d) (evalStep d),
      mul_assoc_X k 3 p (evalStep d * evalStep d) (evalStep (crossStep d)),
      step_sq_crossStep,
      ← mul_assoc_X k 3 p (evalStep (crossStep d)) (evalStep (invStep d))]

/-- **Witness 1 — adjacency.**  `u = p · evalStep d` is a black neighbour of
`q = p · evalStep d · evalStep d` (back-step along `invStep d`). -/
theorem blackAdjP_q_u_step_sq {k : Nat} [NeZero k] (p : X k 3) (d : Step k) :
    blackAdjP k 3 (p * evalStep d * evalStep d) (p * evalStep d) :=
  ⟨invStep d, (qInv_eq_u_step_sq p d).symm⟩

/-- **Witness 1 — in ball.**  `u = p · evalStep d` is within distance 2 of `p`
(in fact distance 1, via the word `[d]`). -/
theorem distLe_p_u_step_sq {k : Nat} [NeZero k] (p : X k 3) (d : Step k) :
    distLe k 3 p 2 (p * evalStep d) := by
  refine ⟨[d], ?_, ?_⟩
  · show ([d] : Word k).length ≤ 2
    rw [List.length_cons, List.length_nil]; omega
  · show p * evalStep d = p * evalWord k 3 [d]
    rw [evalWord_cons, evalWord_nil, mul_one_X]

/-- **Witness 2 — adjacency.**  `v = p · evalStep (crossStep d) · evalStep
(invStep d)` is a black neighbour of `q = p · evalStep d · evalStep d` (step
along the perpendicular `crossStep d`). -/
theorem blackAdjP_q_v_step_sq {k : Nat} [NeZero k] (p : X k 3) (d : Step k) :
    blackAdjP k 3 (p * evalStep d * evalStep d)
      (p * evalStep (crossStep d) * evalStep (invStep d)) :=
  ⟨crossStep d, (qCross_eq_v_step_sq p d).symm⟩

/-- **Witness 2 — in ball.**  `v = p · evalStep (crossStep d) · evalStep (invStep
d)` is within distance 2 of `p`, via the length-2 word `[crossStep d, invStep
d]`. -/
theorem distLe_p_v_step_sq {k : Nat} [NeZero k] (p : X k 3) (d : Step k) :
    distLe k 3 p 2 (p * evalStep (crossStep d) * evalStep (invStep d)) := by
  refine ⟨[crossStep d, invStep d], ?_, ?_⟩
  · show ([crossStep d, invStep d] : Word k).length ≤ 2
    rw [List.length_cons, List.length_cons, List.length_nil]; omega
  · show p * evalStep (crossStep d) * evalStep (invStep d)
        = p * evalWord k 3 [crossStep d, invStep d]
    rw [evalWord_cons, evalWord_cons, evalWord_nil, mul_one_X,
        ← mul_assoc_X k 3 p (evalStep (crossStep d)) (evalStep (invStep d))]

/-- **The two witnesses are distinct.**  `u = p · evalStep d` and `v = p ·
evalStep (crossStep d) · evalStep (invStep d)` differ: after left-cancelling `p`
the claim is `evalStep d ≠ evalStep (crossStep d) · evalStep (invStep d)`, which
holds because at the block index the two sides disagree in an axis coordinate
(the perpendicular product carries a nonzero coordinate on the *other* axis). -/
theorem u_ne_v_step_sq {k : Nat} [NeZero k] (p : X k 3) (d : Step k) :
    p * evalStep d ≠ p * evalStep (crossStep d) * evalStep (invStep d) := by
  intro hcontr
  -- Left-cancel p.
  have hcancel : (evalStep d : X k 3)
        = evalStep (crossStep d) * evalStep (invStep d) := by
    apply left_cancel_X k 3 (x := p)
    rw [← mul_assoc_X k 3 p (evalStep (crossStep d)) (evalStep (invStep d))]
    exact hcontr
  -- Case on d; compare one axis coordinate at the block index.
  cases d with
  | Ap i =>
    -- crossStep = Cp i, invStep = Am i.  RHS.a i = 0 + negFin 3 = negFin 3 = 2.
    -- LHS.a i = (Ap i).a i = 1.  1 ≠ 2.
    have hLa : (evalStep (Step.Ap i) : X k 3).a i = (1 : Fin 3) :=
      evalStep_Ap_a_self_eq_one i
    have hRa : (evalStep (crossStep (Step.Ap i)) * evalStep (invStep (Step.Ap i)) : X k 3).a i
              = negFin 3 := by
      show (evalStep (Step.Cp i) : X k 3).a i + (evalStep (Step.Am i) : X k 3).a i = negFin 3
      rw [evalStep_Cp_a, evalStep_Am_a, single_at_self_n3]
      show (0 : Fin 3) + negFin 3 = negFin 3
      rw [Fin.zero_add]
    have : (1 : Fin 3) = negFin 3 := by rw [← hLa, hcancel, hRa]
    rw [negFin_3_eq_two] at this
    exact absurd this (by decide)
  | Am i =>
    -- crossStep = Cp i, invStep = Ap i.  RHS.a i = 0 + 1 = 1.  LHS.a i = negFin 3 = 2.
    have hLa : (evalStep (Step.Am i) : X k 3).a i = negFin 3 :=
      evalStep_Am_a_self_eq_negFin i
    have hRa : (evalStep (crossStep (Step.Am i)) * evalStep (invStep (Step.Am i)) : X k 3).a i
              = (1 : Fin 3) := by
      show (evalStep (Step.Cp i) : X k 3).a i + (evalStep (Step.Ap i) : X k 3).a i = (1 : Fin 3)
      rw [evalStep_Cp_a, evalStep_Ap_a, single_at_self_n3]
      show (0 : Fin 3) + (1 : Fin 3) = (1 : Fin 3)
      rw [Fin.zero_add]
    have : negFin 3 = (1 : Fin 3) := by rw [← hLa, hcancel, hRa]
    rw [negFin_3_eq_two] at this
    exact absurd this (by decide)
  | Cp i =>
    -- crossStep = Ap i, invStep = Cm i.  RHS.c i = 0 + negFin 3 = 2.  LHS.c i = 1.
    have hLc : (evalStep (Step.Cp i) : X k 3).c i = (1 : Fin 3) :=
      evalStep_Cp_c_self_eq_one i
    have hRc : (evalStep (crossStep (Step.Cp i)) * evalStep (invStep (Step.Cp i)) : X k 3).c i
              = negFin 3 := by
      show (evalStep (Step.Ap i) : X k 3).c i + (evalStep (Step.Cm i) : X k 3).c i = negFin 3
      rw [evalStep_Ap_c, evalStep_Cm_c, single_at_self_n3]
      show (0 : Fin 3) + negFin 3 = negFin 3
      rw [Fin.zero_add]
    have : (1 : Fin 3) = negFin 3 := by rw [← hLc, hcancel, hRc]
    rw [negFin_3_eq_two] at this
    exact absurd this (by decide)
  | Cm i =>
    -- crossStep = Ap i, invStep = Cp i.  RHS.c i = 0 + 1 = 1.  LHS.c i = negFin 3 = 2.
    have hLc : (evalStep (Step.Cm i) : X k 3).c i = negFin 3 :=
      evalStep_Cm_c_self_eq_negFin i
    have hRc : (evalStep (crossStep (Step.Cm i)) * evalStep (invStep (Step.Cm i)) : X k 3).c i
              = (1 : Fin 3) := by
      show (evalStep (Step.Ap i) : X k 3).c i + (evalStep (Step.Cp i) : X k 3).c i = (1 : Fin 3)
      rw [evalStep_Ap_c, evalStep_Cp_c, single_at_self_n3]
      show (0 : Fin 3) + (1 : Fin 3) = (1 : Fin 3)
      rw [Fin.zero_add]
    have : negFin 3 = (1 : Fin 3) := by rw [← hLc, hcancel, hRc]
    rw [negFin_3_eq_two] at this
    exact absurd this (by decide)

/-! ### Section K: the CENTRAL-HEIGHT COVERAGE CLASSIFIER for `q = p·D·D` (`n = 3`)

This section establishes the *coverage* half of H3 (`degInBall2Eq2`): every black
neighbour `q · evalStep e` of `q = D·D` (basepoint `1`) that lies within distance
`2` of `1` must be one of the two known witnesses `e = invStep d` (the back-step)
or `e = crossStep d` (the perpendicular detour).

At `n = 3` the torus projection excludes **no** neighbour (because `2·disp(d) ≡
-disp(d)`), so coverage is a *central* (`z`-coordinate) argument resting on the
core identity `D·D = inv(d)·z^q` (`step_sq_eq_invStep_mul_z`).  The final
`degInBall2Eq2` theorem is a separate later packet. -/

/-! #### FEEDER 1 — `D·D = inv(d)·z^q` (the core identity, `z` on the RIGHT) -/

/-- **FEEDER 1.**  `D·D = inv(d)·z^q` where `D = evalStep d`,
`inv(d) = evalStep (invStep d)`, `z^q = zEpsPow k 3 (qSign (toSignedAxis d))`.

Mirror of the `hDD` step inside `step_sq_crossStep` (there `z` sits on the LEFT);
here we commute the central `z` past `inv(d)` to the right.  From the cube
`D·D·D = z^q` we get `D·D = (D·D·D)·D⁻¹ = z^q·D⁻¹ = D⁻¹·z^q`. -/
theorem step_sq_eq_invStep_mul_z {k : Nat} [NeZero k] (d : Step k) :
    (evalStep d : X k 3) * evalStep d
      = evalStep (invStep d) * zEpsPow k 3 (qSign (toSignedAxis d)) := by
  have hcube := evalStep_cube_eq_qSign_step (k := k) d
  -- hcube : D*D*D = z^q.
  -- D*D = (D*D*D)*D⁻¹ = z^q * D⁻¹.
  have hDD : evalStep d * evalStep d
            = zEpsPow k 3 (qSign (toSignedAxis d)) * evalStep (invStep d) := by
    calc evalStep d * evalStep d
        = (evalStep d * evalStep d) * (1 : X k 3) := (mul_one_X k 3 _).symm
      _ = (evalStep d * evalStep d) * (evalStep d * evalStep (invStep d)) := by
            rw [evalStep_invStep, mul_invX]
      _ = (evalStep d * evalStep d * evalStep d) * evalStep (invStep d) := by
            rw [← mul_assoc_X k 3 (evalStep d * evalStep d) (evalStep d)
                  (evalStep (invStep d))]
      _ = zEpsPow k 3 (qSign (toSignedAxis d)) * evalStep (invStep d) := by rw [hcube]
  -- Commute z^q past inv(d): z^q * inv(d) = inv(d) * z^q.
  rw [hDD, zEpsPow_mul_comm k 3 (qSign (toSignedAxis d)) (evalStep (invStep d))]

/-! #### FEEDER 3 — `z^q ≠ 1` -/

/-- **FEEDER 3.**  `z^q = zEpsPow k 3 (qSign (toSignedAxis d)) ≠ 1`, since
`qSign ∈ {±1}` and `Z`, `invX Z` are both `≠ 1`. -/
theorem zEpsPow_qSign_ne_one {k : Nat} [NeZero k] (d : Step k) :
    zEpsPow k 3 (qSign (toSignedAxis d)) ≠ (1 : X k 3) :=
  zEpsPow_ne_one_of_nonzero k _ (qSign_eq_neg_one_or_one_step d)

/-! #### FEEDER 2 — `ε(d,e) = qSign d ↔ e = crossStep d` -/

/-- **FEEDER 2.**  `epsilon (toSignedAxis d) (toSignedAxis e) = qSign (toSignedAxis
d) ↔ e = crossStep d`.

Reverse (`←`) is `epsilon_crossStep`.  Forward (`→`): a finite `4×4` case-split
(with a `by_cases` on the two block indices).  The `ε` value is `0` unless `e` is
the same-block perpendicular axis; `qSign ∈ {±1} ≠ 0` kills the `0` cases, and the
same-block-perpendicular *wrong*-sign axis gives `-qSign d ≠ qSign d`.  Only the
positive perpendicular `e = crossStep d` survives. -/
theorem epsilon_eq_qSign_iff_crossStep {k : Nat} (d e : Step k) :
    epsilon (toSignedAxis d) (toSignedAxis e) = qSign (toSignedAxis d)
      ↔ e = crossStep d := by
  constructor
  · intro h
    cases d <;> cases e <;> rename_i i j <;>
      first
      | (-- Same-block perpendicular, positive: the surviving case.
         by_cases hij : i = j
         · subst hij; rfl
         · exfalso
           simp only [toSignedAxis, epsilon_AAxis_CAxis, epsilon_CAxis_AAxis,
             qSign_pos_AAxis, qSign_neg_AAxis, qSign_pos_CAxis, qSign_neg_CAxis,
             if_neg hij] at h
           exact absurd h (by decide))
      | (-- All non-surviving leaves: `h` is a false numeric equation.
         exfalso
         by_cases hij : i = j <;>
           (simp only [toSignedAxis, epsilon_AAxis_CAxis, epsilon_CAxis_AAxis,
             epsilon_AAxis_AAxis, epsilon_CAxis_CAxis, qSign_pos_AAxis,
             qSign_neg_AAxis, qSign_pos_CAxis, qSign_neg_CAxis,
             signVal_pos, signVal_neg] at h
            first
              | exact absurd h (by decide)
              | (rw [if_pos hij] at h; exact absurd h (by decide))
              | (rw [if_neg hij] at h; exact absurd h (by decide))))
  · intro h
    subst h
    exact epsilon_crossStep d

/-! #### Derived `ε`-bookkeeping facts and central injectivity at `n = 3` -/

/-- `toSignedAxis (invStep d) = opposite (toSignedAxis d)`.  Constructor-wise
`rfl`. -/
theorem toSignedAxis_invStep {k : Nat} (d : Step k) :
    toSignedAxis (invStep d) = opposite (toSignedAxis d) := by
  cases d <;> rfl

/-- `ε(e, inv d) = ε(d, e)`.  Via `epsilon_opposite_right` (`ε(e, opp d) =
-ε(e,d)`) then `epsilon_skew` (`ε(e,d) = -ε(d,e)`), so `ε(e, inv d) =
-(-(ε(d,e))) = ε(d,e)`. -/
theorem epsilon_invStep_right {k : Nat} (d e : Step k) :
    epsilon (toSignedAxis e) (toSignedAxis (invStep d))
      = epsilon (toSignedAxis d) (toSignedAxis e) := by
  rw [toSignedAxis_invStep, epsilon_opposite_right, epsilon_skew]
  rw [Int.neg_neg]

/-- The `.z.val` of `invX k 3 (Z k 3)` is `2`.  Derived from `Z·(invX Z) = 1`:
both factors have zero horizontal coordinates, so the central coordinate of the
product is `(1 + r + 0 + 0 + k·3 − 0) % 3` for `r := (invX Z).z.val`, and this
equals `0`; hence `(1 + r) % 3 = 0`, forcing `r = 2` (since `r < 3`). -/
theorem invX_Z_z_val_n3 (k : Nat) [NeZero k] :
    (invX k 3 (Z k 3)).z.val = 2 := by
  have hmul : Z k 3 * invX k 3 (Z k 3) = (1 : X k 3) := mul_invX k 3 (Z k 3)
  -- `.z.val` of the product, written out.
  have hra : ∀ i, ((Z k 3).a i).val = 0 := fun _ => rfl
  have hrc : ∀ i, ((Z k 3).c i).val = 0 := fun _ => rfl
  have hia : ∀ i, ((invX k 3 (Z k 3)).a i).val = 0 := by
    intro i
    have hp : projT (invX k 3 (Z k 3)) = torusZero k 3 := projT_invX_Z
    have : (invX k 3 (Z k 3)).a = (torusZero k 3).1 := by
      show (projT (invX k 3 (Z k 3))).1 = (torusZero k 3).1; rw [hp]
    rw [congrFun this i]; rfl
  have hic : ∀ i, ((invX k 3 (Z k 3)).c i).val = 0 := by
    intro i
    have hp : projT (invX k 3 (Z k 3)) = torusZero k 3 := projT_invX_Z
    have : (invX k 3 (Z k 3)).c = (torusZero k 3).2 := by
      show (projT (invX k 3 (Z k 3))).2 = (torusZero k 3).2; rw [hp]
    rw [congrFun this i]; rfl
  -- Cross / carry sums vanish.
  have hcross : sumFin k (fun i => ((Z k 3).a i).val * ((invX k 3 (Z k 3)).c i).val) = 0 :=
    sumFin_eq_zero (fun i => by rw [hra i]; exact Nat.zero_mul _)
  have hcA : sumFin k (fun i => (((Z k 3).a i).val + ((invX k 3 (Z k 3)).a i).val) / 3) = 0 :=
    sumFin_eq_zero (fun i => by rw [hra i, hia i])
  have hcC : sumFin k (fun i => (((Z k 3).c i).val + ((invX k 3 (Z k 3)).c i).val) / 3) = 0 :=
    sumFin_eq_zero (fun i => by rw [hrc i, hic i])
  -- The `.z.val` equation from `hmul`.
  have hz : ((Z k 3 * invX k 3 (Z k 3)).z).val = ((1 : X k 3).z).val := by rw [hmul]
  have hL : ((Z k 3 * invX k 3 (Z k 3)).z).val
      = ((Z k 3).z.val + (invX k 3 (Z k 3)).z.val
          + sumFin k (fun i => ((Z k 3).a i).val * ((invX k 3 (Z k 3)).c i).val)
          + sumFin k (fun i => (((Z k 3).a i).val + ((invX k 3 (Z k 3)).a i).val) / 3)
          + k * 3
          - sumFin k (fun i => (((Z k 3).c i).val + ((invX k 3 (Z k 3)).c i).val) / 3)) % 3 := rfl
  rw [hL, hcross, hcA, hcC] at hz
  have hZz : (Z k 3).z.val = 1 := rfl
  have h1z : ((1 : X k 3).z).val = 0 := rfl
  rw [hZz, h1z] at hz
  -- hz : (1 + r + 0 + 0 + k*3 - 0) % 3 = 0, where r = (invX Z).z.val.
  -- Also r < 3.
  have hrlt : (invX k 3 (Z k 3)).z.val < 3 := (invX k 3 (Z k 3)).z.isLt
  omega

/-- `.z.val` of `zEpsPow k 3 e` for `e ∈ {-1, 0, 1}`: `1 ↦ 1`, `-1 ↦ 2`, `0 ↦ 0`.
These three are distinct, giving injectivity of `zEpsPow k 3` on `{-1,0,1}`. -/
theorem zEpsPow_z_val_n3 (k : Nat) [NeZero k] (e : Int)
    (he : e = -1 ∨ e = 0 ∨ e = 1) :
    (zEpsPow k 3 e).z.val = (if e = 1 then 1 else if e = -1 then 2 else 0) := by
  rcases he with h | h | h
  · subst h; rw [zEpsPow_neg_one]
    rw [if_neg (by decide : (-1 : Int) ≠ 1), if_pos rfl]
    exact invX_Z_z_val_n3 k
  · subst h; rw [zEpsPow_zero]
    rw [if_neg (by decide : (0 : Int) ≠ 1), if_neg (by decide : (0 : Int) ≠ -1)]
    rfl
  · subst h; rw [zEpsPow_one]
    rw [if_pos rfl]; rfl

/-- **Central injectivity at `n = 3`.**  For `e₁, e₂ ∈ {-1, 0, 1}`, if
`zEpsPow k 3 e₁ = zEpsPow k 3 e₂` then `e₁ = e₂`.  The three central elements
`Z`, `invX Z`, `1` have distinct `.z.val` (`1`, `2`, `0`). -/
theorem zEpsPow_inj_n3 {k : Nat} [NeZero k] (e₁ e₂ : Int)
    (h1 : e₁ = -1 ∨ e₁ = 0 ∨ e₁ = 1) (h2 : e₂ = -1 ∨ e₂ = 0 ∨ e₂ = 1)
    (h : zEpsPow k 3 e₁ = zEpsPow k 3 e₂) : e₁ = e₂ := by
  have hz : (zEpsPow k 3 e₁).z.val = (zEpsPow k 3 e₂).z.val := by rw [h]
  rw [zEpsPow_z_val_n3 k e₁ h1, zEpsPow_z_val_n3 k e₂ h2] at hz
  rcases h1 with hA | hA | hA <;> rcases h2 with hB | hB | hB <;>
    subst hA <;> subst hB <;> first | rfl | (simp only [] at hz; exact absurd hz (by decide))

/-! #### Torus-projection helpers for the classifier -/

/-- `projT (evalStep s) = torusStep s torusZero`.  Since `evalStep s = 1 ·
evalStep s`, this is `projT_mul_evalStep` at `x = 1` (`projT 1 = torusZero`). -/
theorem projT_evalStep_eq_torusStep_zero {k : Nat} [NeZero k] (s : Step k) :
    projT (evalStep s : X k 3) = torusStep s (torusZero k 3) := by
  have h : projT ((1 : X k 3) * evalStep s) = torusStep s (projT (1 : X k 3)) :=
    projT_mul_evalStep (1 : X k 3) s
  rw [one_mul_X] at h
  rw [h]
  rfl

/-- **Single-step torus injectivity at `n = 3`.**  If `projT (evalStep e) =
projT (evalStep d)` then `e = d`.  At `n = 3` the four-per-block displacements
`±1` on each `a`/`c` coordinate are pairwise distinct (`1 ≠ negFin 3 = 2`), so
the torus already separates single steps.

Mirrors the simp+split technique of `torus_two_step_eq_double`. -/
theorem evalStep_proj_inj_n3 {k : Nat} [NeZero k] (e d : Step k)
    (h : projT (evalStep e : X k 3) = projT (evalStep d)) : e = d := by
  -- Extract the `.a` and `.c` coordinate equalities (functions).
  have ha : ∀ j, (evalStep e : X k 3).a j = (evalStep d : X k 3).a j := by
    have hfa : (evalStep e : X k 3).a = (evalStep d : X k 3).a := by
      have : (projT (evalStep e : X k 3)).1 = (projT (evalStep d : X k 3)).1 := by rw [h]
      exact this
    intro j; exact congrFun hfa j
  have hc : ∀ j, (evalStep e : X k 3).c j = (evalStep d : X k 3).c j := by
    have hfc : (evalStep e : X k 3).c = (evalStep d : X k 3).c := by
      have : (projT (evalStep e : X k 3)).2 = (projT (evalStep d : X k 3)).2 := by rw [h]
      exact this
    intro j; exact congrFun hfc j
  -- Case on both steps; the two active block indices are `i` (for `d`) and `j`
  -- (for `e`).  Discharge each leaf with concrete `Fin 3` arithmetic.
  cases d <;> cases e <;>
    (rename_i i j
     have A1 := ha i; have A2 := ha j
     have C1 := hc i; have C2 := hc j
     clear ha hc h
     simp only [evalStep_Ap_a, evalStep_Am_a, evalStep_Cp_a, evalStep_Cm_a,
       evalStep_Ap_c, evalStep_Am_c, evalStep_Cp_c, evalStep_Cm_c,
       single_at_self_n3, single_eq_ite, negFin_3_eq_two] at A1 A2 C1 C2
     repeat' first
       | split at A1 | split at A2 | split at C1 | split at C2
     all_goals (subst_vars <;>
       first
       | rfl
       | contradiction
       | exact absurd A1 (by decide)
       | exact absurd A2 (by decide)
       | exact absurd C1 (by decide)
       | exact absurd C2 (by decide)))

/-- `projT (x * zEpsPow k 3 e) = projT x`: the central factor `z^e` has zero
horizontal coordinates, so it does not move the torus projection. -/
theorem projT_mul_zEpsPow {k : Nat} [NeZero k] (x : X k 3) (e : Int) :
    projT (x * zEpsPow k 3 e) = projT x := by
  apply Prod.ext
  · funext j
    show x.a j + (zEpsPow k 3 e).a j = x.a j
    rw [zEpsPow_a_zero k 3 e j, Fin.add_zero]
  · funext j
    show x.c j + (zEpsPow k 3 e).c j = x.c j
    rw [zEpsPow_c_zero k 3 e j, Fin.add_zero]

/-- `torusStep (invStep s) (torusStep s x) = x`.  `invStep s = signedAxisStep
(opposite (toSignedAxis s))`, so this is `torusStep_opposite_cancel` at
`toSignedAxis s`. -/
theorem torusStep_invStep_cancel {k n : Nat} [NeZero n] (s : Step k) (x : Torus k n) :
    torusStep (invStep s) (torusStep s x) = x := by
  have h := torusStep_opposite_cancel (toSignedAxis s) x
  rw [signedAxisStep_opposite, signedAxisStep_toSignedAxis] at h
  exact h

/-- `torusStep s (torusStep (invStep s) x) = x`.  The reverse cancellation. -/
theorem torusStep_invStep_cancel_rev {k n : Nat} [NeZero n] (s : Step k) (x : Torus k n) :
    torusStep s (torusStep (invStep s) x) = x := by
  have h := torusStep_opposite_cancel_rev (toSignedAxis s) x
  rw [signedAxisStep_opposite, signedAxisStep_toSignedAxis] at h
  exact h

/-! #### Pure-torus forcing lemmas (`n = 3`)

These isolate the torus (`z`-free) case analyses needed by the classifier; each is
a finite coordinate split mirroring `torus_two_step_eq_double`.  The central
(`z`-coordinate) reasoning is done separately in the classifier. -/

/-- **L3 (one-step cancel forcing).**  If a two-step torus walk `[s, t]` from the
origin returns to the origin, then `t = invStep s` (the displacements cancel). -/
theorem torus_cancel_force_n3 {k : Nat} [NeZero k] (s t : Step k)
    (h : torusStep t (torusStep s (torusZero k 3)) = torusZero k 3) :
    t = invStep s := by
  have ha : ∀ j, ((torusZero k 3).1 j + (evalStep s : X k 3).a j + (evalStep t : X k 3).a j)
      = (torusZero k 3).1 j := fun j => congrFun (congrArg Prod.fst h) j
  have hc : ∀ j, ((torusZero k 3).2 j + (evalStep s : X k 3).c j + (evalStep t : X k 3).c j)
      = (torusZero k 3).2 j := fun j => congrFun (congrArg Prod.snd h) j
  cases s <;> cases t <;>
    (rename_i i j
     have A1 := ha i; have A2 := ha j
     have C1 := hc i; have C2 := hc j
     clear ha hc h
     simp only [torusZero, Fin.zero_add, evalStep_Ap_a, evalStep_Am_a, evalStep_Cp_a,
       evalStep_Cm_a, evalStep_Ap_c, evalStep_Am_c, evalStep_Cp_c, evalStep_Cm_c,
       single_at_self_n3, single_eq_ite, negFin_3_eq_two] at A1 A2 C1 C2
     repeat' first
       | split at A1 | split at A2 | split at C1 | split at C2
     all_goals (subst_vars <;>
       first
       | rfl
       | contradiction
       | exact absurd A1 (by decide)
       | exact absurd A2 (by decide)
       | exact absurd C1 (by decide)
       | exact absurd C2 (by decide)))

/- **L1 (length-1 forcing).**  If `disp(e) = disp(s) + disp(d)` as torus walks
from the origin (`torusStep e 0 = torusStep s (torusStep d 0)`), then `e = invStep
d`.  At `n = 3` the sum is a single `±1` coordinate only when `s` and `d` lie on
the same axis; `s = invStep d` would force `disp(e) = 0` (impossible), so `s = d`
and then `disp(e) = 2·disp(d) = -disp(d) = disp(invStep d)`.

64-leaf (`4×4×4`) coordinate split; heartbeats raised locally (cf.
`torus_two_step_eq_double`). -/
set_option maxHeartbeats 800000 in
theorem torus_len1_force_n3 {k : Nat} [NeZero k] (d s e : Step k)
    (h : torusStep e (torusZero k 3)
          = torusStep s (torusStep d (torusZero k 3))) :
    e = invStep d := by
  have ha : ∀ j, ((torusZero k 3).1 j + (evalStep e : X k 3).a j)
      = (torusZero k 3).1 j + (evalStep d : X k 3).a j + (evalStep s : X k 3).a j :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hc : ∀ j, ((torusZero k 3).2 j + (evalStep e : X k 3).c j)
      = (torusZero k 3).2 j + (evalStep d : X k 3).c j + (evalStep s : X k 3).c j :=
    fun j => congrFun (congrArg Prod.snd h) j
  cases d <;> cases s <;> cases e <;>
    (rename_i i js je
     have A1 := ha i; have A2 := ha js; have A3 := ha je
     have C1 := hc i; have C2 := hc js; have C3 := hc je
     clear ha hc h
     simp only [torusZero, Fin.zero_add, evalStep_Ap_a, evalStep_Am_a, evalStep_Cp_a,
       evalStep_Cm_a, evalStep_Ap_c, evalStep_Am_c, evalStep_Cp_c, evalStep_Cm_c,
       single_at_self_n3, single_eq_ite, negFin_3_eq_two] at A1 A2 A3 C1 C2 C3
     repeat' first
       | split at A1 | split at A2 | split at A3
       | split at C1 | split at C2 | split at C3
     all_goals (subst_vars <;>
       first
       | rfl
       | contradiction
       | exact absurd A1 (by decide)
       | exact absurd A2 (by decide)
       | exact absurd A3 (by decide)
       | exact absurd C1 (by decide)
       | exact absurd C2 (by decide)
       | exact absurd C3 (by decide)))

/- **L2 (length-2 set forcing).**  When `e ∉ {d, invStep d}`, a two-step torus
walk `[s, t]` from the origin that reaches `disp(invStep d) + disp(e)` (two
distinct nonzero coordinates) must use, in some order, exactly the steps `invStep
d` and `e`.  Concretely `(s = invStep d ∧ t = e) ∨ (s = e ∧ t = invStep d)`.

256-leaf (`4×4×4×4`) coordinate split; heartbeats raised locally.  The distinctness
hypotheses `e ≠ d`, `e ≠ invStep d` kill the same-axis collisions. -/
set_option maxHeartbeats 5000000 in
theorem torus_len2_set_force_n3 {k : Nat} [NeZero k] (d e s t : Step k)
    (hne1 : e ≠ d) (hne2 : e ≠ invStep d)
    (h : torusStep e (torusStep (invStep d) (torusZero k 3))
          = torusStep t (torusStep s (torusZero k 3))) :
    (s = invStep d ∧ t = e) ∨ (s = e ∧ t = invStep d) := by
  have ha : ∀ j,
      ((torusZero k 3).1 j + (evalStep (invStep d) : X k 3).a j + (evalStep e : X k 3).a j)
        = (torusZero k 3).1 j + (evalStep s : X k 3).a j + (evalStep t : X k 3).a j :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hc : ∀ j,
      ((torusZero k 3).2 j + (evalStep (invStep d) : X k 3).c j + (evalStep e : X k 3).c j)
        = (torusZero k 3).2 j + (evalStep s : X k 3).c j + (evalStep t : X k 3).c j :=
    fun j => congrFun (congrArg Prod.snd h) j
  cases d <;> cases e <;> cases s <;> cases t <;>
    (rename_i id ie is it
     simp only [invStep] at hne2 ha hc
     have A1 := ha id; have A2 := ha ie; have A3 := ha is; have A4 := ha it
     have C1 := hc id; have C2 := hc ie; have C3 := hc is; have C4 := hc it
     clear ha hc h
     simp only [torusZero, Fin.zero_add, evalStep_Ap_a, evalStep_Am_a, evalStep_Cp_a,
       evalStep_Cm_a, evalStep_Ap_c, evalStep_Am_c, evalStep_Cp_c, evalStep_Cm_c,
       single_at_self_n3, single_eq_ite, negFin_3_eq_two] at A1 A2 A3 A4 C1 C2 C3 C4
     repeat' first
       | split at A1 | split at C1 | split at A2 | split at C2
     all_goals (subst_vars <;>
       first
       | (left; exact ⟨rfl, rfl⟩)
       | (right; exact ⟨rfl, rfl⟩)
       | contradiction
       | exact absurd A1 (by decide)
       | exact absurd A2 (by decide)
       | exact absurd A3 (by decide)
       | exact absurd A4 (by decide)
       | exact absurd C1 (by decide)
       | exact absurd C2 (by decide)
       | exact absurd C3 (by decide)
       | exact absurd C4 (by decide)))

/-! #### THE CLASSIFIER -/

/-- **CENTRAL-HEIGHT COVERAGE CLASSIFIER (`n = 3`).**  If `E = (D·D)·evalStep e`
is within distance `2` of the basepoint `1`, then `e` is one of the two known
witnesses: `e = invStep d` (back-step) or `e = crossStep d` (perpendicular).

The proof rests on the core identity `D·D = inv(d)·z^q`
(`step_sq_eq_invStep_mul_z`), so `E = inv(d)·e·z^q` (`z` central).  Writing the
distance-witness word `w` (`|w| ≤ 2`, basepoint `1`), case on `w`:

* `w = []`: `E = 1` forces (torus) `e = d`, then `E = z^q ≠ 1` (impossible).
* `w = [s]`: torus forces `e = invStep d` (LEFT).
* `w = [s, t]`: subcase on `e`.  `e = invStep d` is LEFT immediately.  `e = d`
  forces (torus + central) `z^q = 1` (impossible).  Otherwise the torus pins the
  *set* `{s, t} = {invStep d, e}`; the ordering `[invStep d, e]` gives `z^q = 1`
  (impossible), and `[e, invStep d]` gives `z^{ε(d,e)} = z^q`, hence (FEEDER 2)
  `e = crossStep d` (RIGHT). -/
theorem step_sq_neighbor_distLe2_classify {k : Nat} [NeZero k] (d e : Step k) :
    distLe k 3 1 2 ((evalStep d * evalStep d) * evalStep e)
      → e = invStep d ∨ e = crossStep d := by
  intro hdist
  obtain ⟨w, hlen, hw⟩ := hdist
  -- Rewrite `hw : E = 1 * evalWord w` to `E = evalWord w`.
  rw [one_mul_X] at hw
  -- Group-algebra facts about the inverse step.
  have hDDinv : (evalStep d : X k 3) * evalStep (invStep d) = 1 := by
    rw [evalStep_invStep, mul_invX]
  have hDinvD : (evalStep (invStep d) : X k 3) * evalStep d = 1 := by
    rw [evalStep_invStep, invX_mul]
  -- The central form of `E`.
  have hE : (evalStep d * evalStep d) * evalStep e
      = evalStep (invStep d) * evalStep e * zEpsPow k 3 (qSign (toSignedAxis d)) := by
    rw [step_sq_eq_invStep_mul_z]
    -- (inv(d) * z) * e = inv(d) * e * z  (z central).
    rw [mul_assoc_X k 3 (evalStep (invStep d)) (zEpsPow k 3 (qSign (toSignedAxis d)))
          (evalStep e),
        zEpsPow_mul_comm k 3 (qSign (toSignedAxis d)) (evalStep e),
        ← mul_assoc_X k 3 (evalStep (invStep d)) (evalStep e)
          (zEpsPow k 3 (qSign (toSignedAxis d)))]
  -- `z^q ≠ 1`.
  have hz_ne : zEpsPow k 3 (qSign (toSignedAxis d)) ≠ (1 : X k 3) :=
    zEpsPow_qSign_ne_one d
  -- Case on the witness word.  (`z` below abbreviates `zEpsPow k 3 (qSign …)`.)
  match w, hlen, hw with
  | [], _, hw =>
    -- E = 1.  Force e = d, then E = z ≠ 1.
    exfalso
    rw [evalWord_nil] at hw
    -- hw : E = 1.  Combine with hE: inv(d)*e*z = 1.
    rw [hE] at hw
    -- Project to force e = d: multiply on the left by D.
    -- D*(inv(d)*e*z) = D*1 = D, and D*(inv(d)*e*z) = e*z.
    have hez : (evalStep e : X k 3) * zEpsPow k 3 (qSign (toSignedAxis d)) = evalStep d := by
      have h1 : (evalStep d : X k 3)
                * (evalStep (invStep d) * evalStep e * zEpsPow k 3 (qSign (toSignedAxis d)))
              = evalStep d * 1 := by rw [hw]
      rw [mul_one_X] at h1
      -- Reassociate `D * ((inv(d)*e)*z)` to `((D*inv(d))*e)*z`, cancel `D*inv(d)=1`.
      rw [← mul_assoc_X k 3 (evalStep d) (evalStep (invStep d) * evalStep e)
            (zEpsPow k 3 (qSign (toSignedAxis d)))] at h1
      rw [← mul_assoc_X k 3 (evalStep d) (evalStep (invStep d)) (evalStep e)] at h1
      rw [hDDinv, one_mul_X] at h1
      exact h1
    -- projT(e*z) = projT(e) = projT(d).
    have hproj : projT (evalStep e : X k 3) = projT (evalStep d) := by
      rw [← projT_mul_zEpsPow (evalStep e) (qSign (toSignedAxis d))]
      rw [hez]
    have hed : e = d := evalStep_proj_inj_n3 e d hproj
    -- Rewrite `e ↦ d` in `hez`; then `D*z = D = D*1`, so `z = 1`.
    rw [hed] at hez
    have : (evalStep d : X k 3) * zEpsPow k 3 (qSign (toSignedAxis d)) = evalStep d * 1 := by
      rw [hez, mul_one_X]
    exact hz_ne (left_cancel_X k 3 this)
  | [s], _, hw =>
    -- E = evalStep s.  Torus forces e = invStep d.  LEFT.
    left
    rw [evalWord_cons, evalWord_nil, mul_one_X] at hw
    -- hw : E = evalStep s.  With hE: inv(d)*e*z = evalStep s.
    rw [hE] at hw
    -- Multiply on left by D: e*z = D*evalStep s.
    have hez : (evalStep e : X k 3) * zEpsPow k 3 (qSign (toSignedAxis d))
        = evalStep d * evalStep s := by
      have h1 : (evalStep d : X k 3)
                * (evalStep (invStep d) * evalStep e * zEpsPow k 3 (qSign (toSignedAxis d)))
              = evalStep d * evalStep s := by rw [hw]
      rw [← mul_assoc_X k 3 (evalStep d) (evalStep (invStep d) * evalStep e)
            (zEpsPow k 3 (qSign (toSignedAxis d)))] at h1
      rw [← mul_assoc_X k 3 (evalStep d) (evalStep (invStep d)) (evalStep e)] at h1
      rw [hDDinv, one_mul_X] at h1
      exact h1
    -- Project: torusStep e 0 = torusStep s (torusStep d 0).
    have hproj : torusStep e (torusZero k 3)
        = torusStep s (torusStep d (torusZero k 3)) := by
      have hL : projT (evalStep e * zEpsPow k 3 (qSign (toSignedAxis d)) : X k 3)
          = torusStep e (torusZero k 3) := by
        rw [projT_mul_zEpsPow, projT_evalStep_eq_torusStep_zero]
      have hR : projT (evalStep d * evalStep s : X k 3)
          = torusStep s (torusStep d (torusZero k 3)) := by
        rw [projT_mul_evalStep, projT_evalStep_eq_torusStep_zero]
      rw [← hL, hez, hR]
    exact torus_len1_force_n3 d s e hproj
  | [s, t], _, hw =>
    -- E = evalStep s * evalStep t.
    rw [evalWord_cons, evalWord_cons, evalWord_nil, mul_one_X] at hw
    -- hw : E = evalStep s * evalStep t.
    -- Subcase on e.
    by_cases hei : e = invStep d
    · left; exact hei
    · by_cases hed : e = d
      · -- e = d: central + torus give z = 1.  Impossible.
        exfalso
        subst hed
        -- hE: E = inv(e)*e*z = (inv(e)*e)*z = z  (hDinvD with d=e).
        -- Here d = e, so inv(d) = inv(e).
        rw [hE] at hw
        -- hw LHS `(inv(e)*e)*z`; cancel `inv(e)*e = 1`.
        rw [hDinvD, one_mul_X] at hw
        -- hw : z = evalStep s * evalStep t.
        -- Project: torusStep t (torusStep s 0) = torusZero (z central, zero proj).
        have hproj : torusStep t (torusStep s (torusZero k 3)) = torusZero k 3 := by
          have hL : projT (zEpsPow k 3 (qSign (toSignedAxis e)) : X k 3) = torusZero k 3 := by
            apply Prod.ext
            · funext j; exact zEpsPow_a_zero k 3 _ j
            · funext j; exact zEpsPow_c_zero k 3 _ j
          have hR : projT (evalStep s * evalStep t : X k 3)
              = torusStep t (torusStep s (torusZero k 3)) := by
            rw [projT_mul_evalStep, projT_evalStep_eq_torusStep_zero]
          rw [← hR, ← hw, hL]
        -- Force t = invStep s, then evalStep s * evalStep t = 1, so z = 1.
        have hts : t = invStep s := torus_cancel_force_n3 s t hproj
        subst hts
        rw [evalStep_invStep, mul_invX] at hw
        exact hz_ne hw
      · -- e ∉ {invStep d, d}: torus forces {s,t} = {invStep d, e}.
        rw [hE] at hw
        -- Project to torus: torusStep e (torusStep (invStep d) 0) = torusStep t (torusStep s 0).
        have hproj : torusStep e (torusStep (invStep d) (torusZero k 3))
            = torusStep t (torusStep s (torusZero k 3)) := by
          have hL : projT (evalStep (invStep d) * evalStep e
                * zEpsPow k 3 (qSign (toSignedAxis d)) : X k 3)
              = torusStep e (torusStep (invStep d) (torusZero k 3)) := by
            rw [projT_mul_zEpsPow, projT_mul_evalStep, projT_evalStep_eq_torusStep_zero]
          have hR : projT (evalStep s * evalStep t : X k 3)
              = torusStep t (torusStep s (torusZero k 3)) := by
            rw [projT_mul_evalStep, projT_evalStep_eq_torusStep_zero]
          rw [← hL, ← hR, hw]
        rcases torus_len2_set_force_n3 d e s t hed hei hproj with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · -- (s,t) = (invStep d, e): E = inv(d)*e, but E = inv(d)*e*z ⇒ z = 1.  Impossible.
          exfalso
          rw [hs, ht] at hw
          -- hw : inv(d)*e*z = inv(d)*e.
          have : (evalStep (invStep d) * evalStep e : X k 3)
                * zEpsPow k 3 (qSign (toSignedAxis d))
              = evalStep (invStep d) * evalStep e * 1 := by rw [hw, mul_one_X]
          exact hz_ne (left_cancel_X k 3 this)
        · -- (s,t) = (e, invStep d): E = e*inv(d) = inv(d)*e*z^{ε(d,e)} ⇒ ε(d,e)=q ⇒ e=crossStep d.
          right
          rw [hs, ht] at hw
          -- hw : inv(d)*e*z = e*inv(d).
          -- commute_epsilon_relation: e*inv(d) = inv(d)*e*z^{ε(e,invStep d)} = inv(d)*e*z^{ε(d,e)}.
          have hcomm := commute_epsilon_relation k 3 (toSignedAxis e) (toSignedAxis (invStep d))
          rw [signedAxisStep_toSignedAxis, signedAxisStep_toSignedAxis] at hcomm
          rw [epsilon_invStep_right] at hcomm
          -- hcomm : e*inv(d) = inv(d)*e*z^{ε(d,e)}.
          -- Combine with hw : inv(d)*e*z = e*inv(d).
          rw [hcomm] at hw
          -- hw : inv(d)*e*z = inv(d)*e*z^{ε(d,e)}.
          have hzeq : zEpsPow k 3 (qSign (toSignedAxis d))
              = zEpsPow k 3 (epsilon (toSignedAxis d) (toSignedAxis e)) :=
            left_cancel_X k 3 (x := evalStep (invStep d) * evalStep e) hw
          -- z = z^q = z^{ε(d,e)}; injectivity at n=3 gives ε(d,e) = q.
          have heps : epsilon (toSignedAxis d) (toSignedAxis e)
              = qSign (toSignedAxis d) := by
            apply zEpsPow_inj_n3 (k := k)
              (epsilon (toSignedAxis d) (toSignedAxis e)) (qSign (toSignedAxis d))
            · -- ε(d,e) ∈ {-1,0,1}.
              rcases epsilon_eq_neg_one_or_zero_or_one (toSignedAxis d) (toSignedAxis e)
                with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            · -- q ∈ {-1, 1} ⊆ {-1,0,1}.
              rcases qSign_eq_neg_one_or_one_step d with h | h
              · exact Or.inr (Or.inr h)
              · exact Or.inl h
            · exact hzeq.symm
          exact (epsilon_eq_qSign_iff_crossStep d e).mp heps

/-! ### Section L: H3 — `degInBall2Eq2` for the square `q = p·D·D` (`n = 3`)

This is the final assembly.  The two witnesses are `u := p · evalStep d` and
`v := p · evalStep (crossStep d) · evalStep (invStep d)` (Section J); distinctness,
adjacency, and in-ball membership of both are already proved there.  The coverage
clause reduces an arbitrary in-ball black neighbour `y = q · evalStep e` to the
basepoint-`1` form `(D·D)·evalStep e` (left-cancelling `p`), then invokes the
central-height classifier `step_sq_neighbor_distLe2_classify` to force `e ∈
{invStep d, crossStep d}`; the two witness identities `qInv_eq_u_step_sq` /
`qCross_eq_v_step_sq` close each branch. -/

/-- **Left-translation of `distLe` to the basepoint `1`.**  If `p · x` lies within
distance `r` of `p`, then `x` lies within distance `r` of `1`.  Left-cancel `p`
from the witnessing word identity. -/
theorem distLe_one_of_distLe_mul_left {k n : Nat} [NeZero n] {p x : X k n} {r : Nat}
    (h : distLe k n p r (p * x)) : distLe k n 1 r x := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨w, hw, by rw [one_mul_X]; exact left_cancel_X k n he⟩

/-- **H3 (in-ball degree-2 of the square, `n = 3`).**  For `q = p · evalStep d ·
evalStep d` exactly two distinct black-neighbours of `q` lie in ball-2 of `p`:
the back-step `u = p · evalStep d` and the perpendicular detour
`v = p · evalStep (crossStep d) · evalStep (invStep d)`.

Witnesses and their distinctness / adjacency / in-ball facts come from Section J;
coverage is the central-height classifier `step_sq_neighbor_distLe2_classify`. -/
theorem degInBall2Eq2_of_step_sq {k : Nat} [NeZero k] (p : X k 3) (d : Step k) :
    degInBall2Eq2 p (p * evalStep d * evalStep d) := by
  refine ⟨p * evalStep d, p * evalStep (crossStep d) * evalStep (invStep d),
    u_ne_v_step_sq p d, blackAdjP_q_u_step_sq p d, distLe_p_u_step_sq p d,
    blackAdjP_q_v_step_sq p d, distLe_p_v_step_sq p d, ?_⟩
  intro y hby hdy
  obtain ⟨e, hye⟩ := hby
  -- hye : y = (p * evalStep d * evalStep d) * evalStep e.
  -- Reassociate to `y = p * ((D·D)·E)`.
  have hreassoc : y = p * ((evalStep d * evalStep d) * evalStep e) := by
    rw [hye, mul_assoc_X k 3 (p * evalStep d) (evalStep d) (evalStep e),
        mul_assoc_X k 3 p (evalStep d) (evalStep d * evalStep e),
        ← mul_assoc_X k 3 (evalStep d) (evalStep d) (evalStep e)]
  -- Pull `hdy` to the basepoint `1` and feed the classifier.
  have hdy1 : distLe k 3 1 2 ((evalStep d * evalStep d) * evalStep e) := by
    apply distLe_one_of_distLe_mul_left (p := p)
    rw [← hreassoc]; exact hdy
  rcases step_sq_neighbor_distLe2_classify d e hdy1 with he | he
  · -- e = invStep d: y = q · evalStep (invStep d) = u.
    left; rw [hye, he]; exact qInv_eq_u_step_sq p d
  · -- e = crossStep d: y = q · evalStep (crossStep d) = v.
    right; rw [hye, he]; exact qCross_eq_v_step_sq p d

/-- **straight2_of_alg** (easy direction, n=3): the algebraic square form implies the
graph-local `straight2`.  Assembles H1 (distEq2), H2 (twoStepUnique), H3 (degInBall2Eq2). -/
theorem straight2_of_alg {k : Nat} [NeZero k] (p q : X k 3) :
    straight2Alg p q → straight2 p q := by
  rintro ⟨d, rfl⟩
  exact ⟨
    evalStep_sq_distEq2 p d,
    twoStepUnique_of_step_sq p d,
    degInBall2Eq2_of_step_sq p d⟩

/-! ### Section M: reverse-direction feeders for `straight2 → straight2Alg` (`n = 3`)

These two lemmas (packet N3-3b-1) feed the HARD reverse direction
`alg_of_straight2` (deferred).  TARGET 1 extracts two concrete steps from a
`distEq … 2` hypothesis; TARGET 2 shows that two *commuting* (`ε = 0`) distinct
steps break the uniqueness of the 2-step middle, ruling out the "bent"
(non-straight) two-step configurations. -/

/-- **TARGET 1 (distEq-2 extraction, `n = 3`).**  A point `q` at exact black
distance `2` from `p` is reached by some explicit two-step product
`p · evalStep s · evalStep t`.  Case on the witnessing word `w` (`|w| ≤ 2`):
length `0`/`1` would put `q` within distance `1` of `p`, contradicting
`distEq`; length `2` gives the desired `s`, `t`. -/
theorem distEq2_exists_two_steps {k : Nat} [NeZero k] (p q : X k 3)
    (h : distEq k 3 p 2 q) : ∃ s t : Step k, q = p * evalStep s * evalStep t := by
  obtain ⟨⟨w, hwlen, hwq⟩, hn1⟩ := h
  -- `hn1 : ¬ distLe k 3 p 1 q`.  Case on `w` (bounded by `hwlen : w.length ≤ 2`).
  match w, hwlen, hwq with
  | [], _, hwq =>
    -- `q = p · evalWord [] = p`, so `distLe p 1 q` holds — contradiction.
    exfalso
    rw [evalWord_nil, mul_one_X] at hwq
    exact hn1 ⟨[], Nat.zero_le 1, by rw [evalWord_nil, mul_one_X]; exact hwq⟩
  | [s], _, hwq =>
    -- `q = p · evalStep s`, witnessed by the length-1 word `[s]` — `distLe p 1 q`,
    -- contradiction.
    exfalso
    rw [evalWord_cons, evalWord_nil, mul_one_X] at hwq
    refine hn1 ⟨[s], ?_, ?_⟩
    · rw [List.length_cons, List.length_nil]; omega
    · rw [evalWord_cons, evalWord_nil, mul_one_X]; exact hwq
  | [s, t], _, hwq =>
    -- `q = p · (evalStep s · (evalStep t · 1)) = p · evalStep s · evalStep t`.
    refine ⟨s, t, ?_⟩
    rw [evalWord_cons, evalWord_cons, evalWord_nil, mul_one_X,
        ← mul_assoc_X k 3 p (evalStep s) (evalStep t)] at hwq
    exact hwq

/-- **TARGET 2 (commuting-bent breaks uniqueness, `n = 3`).**  If `s ≠ t` are two
distinct steps with `ε (toSignedAxis s) (toSignedAxis t) = 0` (they commute), then
the two-step product `q = p · evalStep s · evalStep t` does *not* have a unique
2-step middle: both `p · evalStep s` and `p · evalStep t` are middles
(`p ~ · ~ q`), and they are distinct.

Commutation comes from `commute_epsilon_relation` (the `zEpsPow … 0` factor
collapses by `zEpsPow_zero`).  Distinctness of the two middles reduces, after
left-cancelling `p`, to `evalStep s ≠ evalStep t`, which holds by single-step
torus injectivity `evalStep_proj_inj_n3`. -/
theorem not_twoStepUnique_of_commuting_bent {k : Nat} [NeZero k] (p : X k 3) (s t : Step k)
    (hst : s ≠ t)
    (hε : epsilon (toSignedAxis s) (toSignedAxis t) = 0) :
    ¬ twoStepUnique p (p * evalStep s * evalStep t) := by
  -- Commutation `evalStep s * evalStep t = evalStep t * evalStep s`.
  have hcomm : (evalStep s : X k 3) * evalStep t = evalStep t * evalStep s := by
    have h := commute_epsilon_relation k 3 (toSignedAxis s) (toSignedAxis t)
    rw [signedAxisStep_toSignedAxis, signedAxisStep_toSignedAxis, hε, zEpsPow_zero,
        mul_one_X] at h
    exact h
  -- The two middles of `q = p · evalStep s · evalStep t`.
  -- Middle 1: `x₁ = p · evalStep s`.
  have h1a : blackAdjP k 3 p (p * evalStep s) := ⟨s, rfl⟩
  have h1b : blackAdjP k 3 (p * evalStep s) (p * evalStep s * evalStep t) := ⟨t, rfl⟩
  -- Middle 2: `x₂ = p · evalStep t`.
  have h2a : blackAdjP k 3 p (p * evalStep t) := ⟨t, rfl⟩
  have h2b : blackAdjP k 3 (p * evalStep t) (p * evalStep s * evalStep t) := by
    refine ⟨s, ?_⟩
    -- `q = p·s·t = p·(s·t) = p·(t·s) = p·t·s`.
    rw [mul_assoc_X k 3 p (evalStep s) (evalStep t), hcomm,
        ← mul_assoc_X k 3 p (evalStep t) (evalStep s)]
  -- Distinctness `x₁ ≠ x₂`.
  have hdistinct : (p * evalStep s : X k 3) ≠ p * evalStep t := by
    intro heq
    -- left-cancel `p` ⇒ `evalStep s = evalStep t`.
    have hst_eq : (evalStep s : X k 3) = evalStep t := left_cancel_X k 3 (x := p) heq
    -- `projT (evalStep s) = projT (evalStep t)` ⇒ `s = t` by torus injectivity.
    have hproj : projT (evalStep s : X k 3) = projT (evalStep t) := by rw [hst_eq]
    exact hst (evalStep_proj_inj_n3 s t hproj)
  -- Assume uniqueness; apply to both middles, get `x₁ = x₂`, contradiction.
  intro hunique
  obtain ⟨x, _, _, huniq⟩ := hunique
  have hx1 : (p * evalStep s : X k 3) = x := huniq (p * evalStep s) h1a h1b
  have hx2 : (p * evalStep t : X k 3) = x := huniq (p * evalStep t) h2a h2b
  exact hdistinct (hx1.trans hx2.symm)


/-! ### Section N: reverse-direction NONCOMMUTING ("bent") obstruction (packet N3-3b-2)

The HARD reverse-direction feeder.  For two SAME-BLOCK steps `s`, `t` of OPPOSITE
axis kind (one `a`-axis, one `c`-axis) — exactly the configuration forced by
`ε (toSignedAxis s) (toSignedAxis t) ≠ 0` — the bent two-step word
`q = p · evalStep s · evalStep t` has at least THREE distinct black neighbours
inside ball-2 of `p`, contradicting `degInBall2Eq2` (which allows only two).

The three witnesses are `q · evalStep e` for `e ∈ {invStep t, s, dir}` where the
third direction `dir` is `invStep s` (when `s` is `a`/`c`-POSITIVE) or `t` (when
`s` is NEGATIVE); the surviving in-ball directions and their length-≤2 witnessing
words were found by executable scout at `k = 1` and proved `k`-uniformly here.

The algebra runs through three general re-ordering identities `gen1'`/`gen2'`/`gen3'`
(specializations of `commute_epsilon_relation` + `step_sq_eq_invStep_mul_z`), the
`n = 3` central order-3 facts, and a finite 8-orientation table. -/

/-! ### Central product helpers (n=3) -/

theorem ZZ_eq_invXZ' (k : Nat) [NeZero k] : Z k 3 * Z k 3 = invX k 3 (Z k 3) := by
  have h3 := Z_cube_eq_one_n3 k
  calc Z k 3 * Z k 3
      = (Z k 3 * Z k 3) * (Z k 3 * invX k 3 (Z k 3)) := by rw [mul_invX, mul_one_X]
    _ = (Z k 3 * Z k 3 * Z k 3) * invX k 3 (Z k 3) := by
          rw [← mul_assoc_X k 3 (Z k 3 * Z k 3) (Z k 3) (invX k 3 (Z k 3))]
    _ = invX k 3 (Z k 3) := by rw [h3, one_mul_X]

theorem mul_ZZZ_cancel' (k : Nat) [NeZero k] (x : X k 3) :
    x * Z k 3 * Z k 3 * Z k 3 = x := by
  rw [mul_assoc_X k 3 (x * Z k 3) (Z k 3) (Z k 3),
      mul_assoc_X k 3 x (Z k 3) (Z k 3 * Z k 3),
      ← mul_assoc_X k 3 (Z k 3) (Z k 3) (Z k 3), Z_cube_eq_one_n3, mul_one_X]

theorem mul_invXZZZ_cancel' (k : Nat) [NeZero k] (x : X k 3) :
    x * invX k 3 (Z k 3) * invX k 3 (Z k 3) * invX k 3 (Z k 3) = x := by
  rw [mul_assoc_X k 3 (x * invX k 3 (Z k 3)) (invX k 3 (Z k 3)) (invX k 3 (Z k 3)),
      mul_assoc_X k 3 x (invX k 3 (Z k 3)) (invX k 3 (Z k 3) * invX k 3 (Z k 3)),
      ← mul_assoc_X k 3 (invX k 3 (Z k 3)) (invX k 3 (Z k 3)) (invX k 3 (Z k 3)),
      invX_Z_cube_eq_one_n3, mul_one_X]

/-! ### GEN lemmas -/

theorem gen1' {k : Nat} [NeZero k] (s t : Step k) :
    evalStep s * evalStep t * evalStep s
      = evalStep (invStep s) * evalStep t
          * zEpsPow k 3 (qSign (toSignedAxis s))
          * zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis s)) := by
  have hc := commute_epsilon_relation k 3 (toSignedAxis t) (toSignedAxis s)
  rw [signedAxisStep_toSignedAxis, signedAxisStep_toSignedAxis] at hc
  have hsq := step_sq_eq_invStep_mul_z (k := k) s
  calc evalStep s * evalStep t * evalStep s
      = evalStep s * (evalStep t * evalStep s) := by
          rw [mul_assoc_X k 3 (evalStep s) (evalStep t) (evalStep s)]
    _ = evalStep s * (evalStep s * evalStep t
          * zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis s))) := by rw [hc]
    _ = evalStep s * evalStep s * evalStep t
          * zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis s)) := by
          rw [← mul_assoc_X k 3 (evalStep s) (evalStep s * evalStep t)
                (zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis s))),
              ← mul_assoc_X k 3 (evalStep s) (evalStep s) (evalStep t)]
    _ = (evalStep (invStep s) * zEpsPow k 3 (qSign (toSignedAxis s))) * evalStep t
          * zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis s)) := by rw [hsq]
    _ = evalStep (invStep s) * (zEpsPow k 3 (qSign (toSignedAxis s)) * evalStep t)
          * zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis s)) := by
          rw [mul_assoc_X k 3 (evalStep (invStep s)) (zEpsPow k 3 (qSign (toSignedAxis s)))
                (evalStep t)]
    _ = evalStep (invStep s) * (evalStep t * zEpsPow k 3 (qSign (toSignedAxis s)))
          * zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis s)) := by
          rw [zEpsPow_mul_comm k 3 (qSign (toSignedAxis s)) (evalStep t)]
    _ = evalStep (invStep s) * evalStep t * zEpsPow k 3 (qSign (toSignedAxis s))
          * zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis s)) := by
          rw [← mul_assoc_X k 3 (evalStep (invStep s)) (evalStep t)
                (zEpsPow k 3 (qSign (toSignedAxis s)))]

theorem gen2' {k : Nat} [NeZero k] (s t : Step k) :
    evalStep s * evalStep t * evalStep (invStep s)
      = evalStep t * zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis (invStep s))) := by
  have hc := commute_epsilon_relation k 3 (toSignedAxis t) (toSignedAxis (invStep s))
  rw [signedAxisStep_toSignedAxis, signedAxisStep_toSignedAxis] at hc
  have hcancel : (evalStep s : X k 3) * evalStep (invStep s) = 1 := by
    rw [evalStep_invStep, mul_invX]
  calc evalStep s * evalStep t * evalStep (invStep s)
      = evalStep s * (evalStep t * evalStep (invStep s)) := by
          rw [mul_assoc_X k 3 (evalStep s) (evalStep t) (evalStep (invStep s))]
    _ = evalStep s * (evalStep (invStep s) * evalStep t
          * zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis (invStep s)))) := by rw [hc]
    _ = (evalStep s * evalStep (invStep s)) * evalStep t
          * zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis (invStep s))) := by
          rw [← mul_assoc_X k 3 (evalStep s) (evalStep (invStep s) * evalStep t)
                (zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis (invStep s)))),
              ← mul_assoc_X k 3 (evalStep s) (evalStep (invStep s)) (evalStep t)]
    _ = evalStep t * zEpsPow k 3 (epsilon (toSignedAxis t) (toSignedAxis (invStep s))) := by
          rw [hcancel, one_mul_X]

theorem gen3' {k : Nat} [NeZero k] (s t : Step k) :
    evalStep s * evalStep t * evalStep t
      = evalStep (invStep t) * evalStep s
          * zEpsPow k 3 (epsilon (toSignedAxis s) (toSignedAxis (invStep t)))
          * zEpsPow k 3 (qSign (toSignedAxis t)) := by
  have hsq := step_sq_eq_invStep_mul_z (k := k) t
  have hc := commute_epsilon_relation k 3 (toSignedAxis s) (toSignedAxis (invStep t))
  rw [signedAxisStep_toSignedAxis, signedAxisStep_toSignedAxis] at hc
  calc evalStep s * evalStep t * evalStep t
      = evalStep s * (evalStep t * evalStep t) := by
          rw [mul_assoc_X k 3 (evalStep s) (evalStep t) (evalStep t)]
    _ = evalStep s * (evalStep (invStep t) * zEpsPow k 3 (qSign (toSignedAxis t))) := by rw [hsq]
    _ = (evalStep s * evalStep (invStep t)) * zEpsPow k 3 (qSign (toSignedAxis t)) := by
          rw [← mul_assoc_X k 3 (evalStep s) (evalStep (invStep t))
                (zEpsPow k 3 (qSign (toSignedAxis t)))]
    _ = (evalStep (invStep t) * evalStep s
          * zEpsPow k 3 (epsilon (toSignedAxis s) (toSignedAxis (invStep t))))
          * zEpsPow k 3 (qSign (toSignedAxis t)) := by rw [hc]

/-! ### Back-step (generic) -/

theorem stt_invStept {k : Nat} [NeZero k] (s t : Step k) :
    (evalStep s : X k 3) * evalStep t * evalStep (invStep t) = evalStep s := by
  rw [mul_assoc_X k 3 (evalStep s) (evalStep t) (evalStep (invStep t)),
      evalStep_invStep, mul_invX, mul_one_X]

/-! ### Two-central cancel helpers -/

theorem mul_Z_invXZ_cancel (k : Nat) [NeZero k] (x : X k 3) :
    x * Z k 3 * invX k 3 (Z k 3) = x := by
  rw [mul_assoc_X k 3 x (Z k 3) (invX k 3 (Z k 3)), mul_invX, mul_one_X]

theorem mul_invXZ_Z_cancel (k : Nat) [NeZero k] (x : X k 3) :
    x * invX k 3 (Z k 3) * Z k 3 = x := by
  rw [mul_assoc_X k 3 x (invX k 3 (Z k 3)) (Z k 3), invX_mul, mul_one_X]

/-! ### The 16 per-orientation algebraic identities -/

-- ===== e = s identities (gen1'), 8 orientations =====

-- Ap,Cp (exp0): D(Ap)D(Cp)D(Ap) = D(Am)D(Cp)
theorem id_ApCp_s {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Ap i) : X k 3) * evalStep (Step.Cp i) * evalStep (Step.Ap i)
      = evalStep (Step.Am i) * evalStep (Step.Cp i) := by
  rw [gen1' (Step.Ap i) (Step.Cp i)]
  have he1 : qSign (toSignedAxis (Step.Ap i)) = (1:Int) := rfl
  have he2 : epsilon (toSignedAxis (Step.Cp i)) (toSignedAxis (Step.Ap i)) = (-1:Int) := by
    show epsilon ((Sign.pos, Axis.CAxis i) : SignedAxis k)
          ((Sign.pos, Axis.AAxis i) : SignedAxis k) = -1
    rw [epsilon_CAxis_AAxis, if_pos rfl]; decide
  rw [he1, he2, zEpsPow_one, zEpsPow_neg_one]
  show evalStep (Step.Am i) * evalStep (Step.Cp i) * Z k 3 * invX k 3 (Z k 3)
      = evalStep (Step.Am i) * evalStep (Step.Cp i)
  exact mul_Z_invXZ_cancel k _

-- Am,Cp (exp0): D(Am)D(Cp)D(Am) = D(Ap)D(Cp)
theorem id_AmCp_s {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Am i) : X k 3) * evalStep (Step.Cp i) * evalStep (Step.Am i)
      = evalStep (Step.Ap i) * evalStep (Step.Cp i) := by
  rw [gen1' (Step.Am i) (Step.Cp i)]
  have he1 : qSign (toSignedAxis (Step.Am i)) = (-1:Int) := rfl
  have he2 : epsilon (toSignedAxis (Step.Cp i)) (toSignedAxis (Step.Am i)) = (1:Int) := by
    show epsilon ((Sign.pos, Axis.CAxis i) : SignedAxis k)
          ((Sign.neg, Axis.AAxis i) : SignedAxis k) = 1
    rw [epsilon_CAxis_AAxis, if_pos rfl]; decide
  rw [he1, he2, zEpsPow_one, zEpsPow_neg_one]
  show evalStep (Step.Ap i) * evalStep (Step.Cp i) * invX k 3 (Z k 3) * Z k 3
      = evalStep (Step.Ap i) * evalStep (Step.Cp i)
  exact mul_invXZ_Z_cancel k _

-- Cp,Ap (exp0): D(Cp)D(Ap)D(Cp) = D(Cm)D(Ap)
theorem id_CpAp_s {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Cp i) : X k 3) * evalStep (Step.Ap i) * evalStep (Step.Cp i)
      = evalStep (Step.Cm i) * evalStep (Step.Ap i) := by
  rw [gen1' (Step.Cp i) (Step.Ap i)]
  have he1 : qSign (toSignedAxis (Step.Cp i)) = (-1:Int) := rfl
  have he2 : epsilon (toSignedAxis (Step.Ap i)) (toSignedAxis (Step.Cp i)) = (1:Int) := by
    show epsilon ((Sign.pos, Axis.AAxis i) : SignedAxis k)
          ((Sign.pos, Axis.CAxis i) : SignedAxis k) = 1
    rw [epsilon_AAxis_CAxis, if_pos rfl]; decide
  rw [he1, he2, zEpsPow_one, zEpsPow_neg_one]
  show evalStep (Step.Cm i) * evalStep (Step.Ap i) * invX k 3 (Z k 3) * Z k 3
      = evalStep (Step.Cm i) * evalStep (Step.Ap i)
  exact mul_invXZ_Z_cancel k _

-- Cm,Ap (exp0): D(Cm)D(Ap)D(Cm) = D(Cp)D(Ap)
theorem id_CmAp_s {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Cm i) : X k 3) * evalStep (Step.Ap i) * evalStep (Step.Cm i)
      = evalStep (Step.Cp i) * evalStep (Step.Ap i) := by
  rw [gen1' (Step.Cm i) (Step.Ap i)]
  have he1 : qSign (toSignedAxis (Step.Cm i)) = (1:Int) := rfl
  have he2 : epsilon (toSignedAxis (Step.Ap i)) (toSignedAxis (Step.Cm i)) = (-1:Int) := by
    show epsilon ((Sign.pos, Axis.AAxis i) : SignedAxis k)
          ((Sign.neg, Axis.CAxis i) : SignedAxis k) = -1
    rw [epsilon_AAxis_CAxis, if_pos rfl]; decide
  rw [he1, he2, zEpsPow_one, zEpsPow_neg_one]
  show evalStep (Step.Cp i) * evalStep (Step.Ap i) * Z k 3 * invX k 3 (Z k 3)
      = evalStep (Step.Cp i) * evalStep (Step.Ap i)
  exact mul_Z_invXZ_cancel k _

-- Ap,Cm (exp+2): D(Ap)D(Cm)D(Ap) = D(Cm)D(Am)  [reorder D(Am)D(Cm), Z·Z·Z]
theorem id_ApCm_s {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Ap i) : X k 3) * evalStep (Step.Cm i) * evalStep (Step.Ap i)
      = evalStep (Step.Cm i) * evalStep (Step.Am i) := by
  rw [gen1' (Step.Ap i) (Step.Cm i)]
  have he1 : qSign (toSignedAxis (Step.Ap i)) = (1:Int) := rfl
  have he2 : epsilon (toSignedAxis (Step.Cm i)) (toSignedAxis (Step.Ap i)) = (1:Int) := by
    show epsilon ((Sign.neg, Axis.CAxis i) : SignedAxis k)
          ((Sign.pos, Axis.AAxis i) : SignedAxis k) = 1
    rw [epsilon_CAxis_AAxis, if_pos rfl]; decide
  have hc := commute_epsilon_relation k 3 (toSignedAxis (Step.Am i)) (toSignedAxis (Step.Cm i))
  rw [signedAxisStep_toSignedAxis, signedAxisStep_toSignedAxis] at hc
  have he3 : epsilon (toSignedAxis (Step.Am i)) (toSignedAxis (Step.Cm i)) = (1:Int) := by
    show epsilon ((Sign.neg, Axis.AAxis i) : SignedAxis k)
          ((Sign.neg, Axis.CAxis i) : SignedAxis k) = 1
    rw [epsilon_AAxis_CAxis, if_pos rfl]; decide
  rw [he3] at hc
  rw [he1, he2, show invStep (Step.Ap i) = Step.Am i from rfl, hc, zEpsPow_one]
  exact mul_ZZZ_cancel' k _

-- Cm,Am (exp+2): D(Cm)D(Am)D(Cm) = D(Am)D(Cp)  [Z·Z·Z]
theorem id_CmAm_s {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Cm i) : X k 3) * evalStep (Step.Am i) * evalStep (Step.Cm i)
      = evalStep (Step.Am i) * evalStep (Step.Cp i) := by
  rw [gen1' (Step.Cm i) (Step.Am i)]
  have he1 : qSign (toSignedAxis (Step.Cm i)) = (1:Int) := rfl
  have he2 : epsilon (toSignedAxis (Step.Am i)) (toSignedAxis (Step.Cm i)) = (1:Int) := by
    show epsilon ((Sign.neg, Axis.AAxis i) : SignedAxis k)
          ((Sign.neg, Axis.CAxis i) : SignedAxis k) = 1
    rw [epsilon_AAxis_CAxis, if_pos rfl]; decide
  have hc := commute_epsilon_relation k 3 (toSignedAxis (Step.Cp i)) (toSignedAxis (Step.Am i))
  rw [signedAxisStep_toSignedAxis, signedAxisStep_toSignedAxis] at hc
  have he3 : epsilon (toSignedAxis (Step.Cp i)) (toSignedAxis (Step.Am i)) = (1:Int) := by
    show epsilon ((Sign.pos, Axis.CAxis i) : SignedAxis k)
          ((Sign.neg, Axis.AAxis i) : SignedAxis k) = 1
    rw [epsilon_CAxis_AAxis, if_pos rfl]; decide
  rw [he3] at hc
  rw [he1, he2, show invStep (Step.Cm i) = Step.Cp i from rfl, hc, zEpsPow_one]
  exact mul_ZZZ_cancel' k _

-- Am,Cm (exp-2): D(Am)D(Cm)D(Am) = D(Cm)D(Ap)  [invXZ·invXZ·invXZ]
theorem id_AmCm_s {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Am i) : X k 3) * evalStep (Step.Cm i) * evalStep (Step.Am i)
      = evalStep (Step.Cm i) * evalStep (Step.Ap i) := by
  rw [gen1' (Step.Am i) (Step.Cm i)]
  have he1 : qSign (toSignedAxis (Step.Am i)) = (-1:Int) := rfl
  have he2 : epsilon (toSignedAxis (Step.Cm i)) (toSignedAxis (Step.Am i)) = (-1:Int) := by
    show epsilon ((Sign.neg, Axis.CAxis i) : SignedAxis k)
          ((Sign.neg, Axis.AAxis i) : SignedAxis k) = -1
    rw [epsilon_CAxis_AAxis, if_pos rfl]; decide
  have hc := commute_epsilon_relation k 3 (toSignedAxis (Step.Ap i)) (toSignedAxis (Step.Cm i))
  rw [signedAxisStep_toSignedAxis, signedAxisStep_toSignedAxis] at hc
  have he3 : epsilon (toSignedAxis (Step.Ap i)) (toSignedAxis (Step.Cm i)) = (-1:Int) := by
    show epsilon ((Sign.pos, Axis.AAxis i) : SignedAxis k)
          ((Sign.neg, Axis.CAxis i) : SignedAxis k) = -1
    rw [epsilon_AAxis_CAxis, if_pos rfl]; decide
  rw [he3] at hc
  rw [he1, he2, show invStep (Step.Am i) = Step.Ap i from rfl, hc, zEpsPow_neg_one]
  exact mul_invXZZZ_cancel' k _

-- Cp,Am (exp-2): D(Cp)D(Am)D(Cp) = D(Am)D(Cm)  [invXZ·invXZ·invXZ]
theorem id_CpAm_s {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Cp i) : X k 3) * evalStep (Step.Am i) * evalStep (Step.Cp i)
      = evalStep (Step.Am i) * evalStep (Step.Cm i) := by
  rw [gen1' (Step.Cp i) (Step.Am i)]
  have he1 : qSign (toSignedAxis (Step.Cp i)) = (-1:Int) := rfl
  have he2 : epsilon (toSignedAxis (Step.Am i)) (toSignedAxis (Step.Cp i)) = (-1:Int) := by
    show epsilon ((Sign.neg, Axis.AAxis i) : SignedAxis k)
          ((Sign.pos, Axis.CAxis i) : SignedAxis k) = -1
    rw [epsilon_AAxis_CAxis, if_pos rfl]; decide
  have hc := commute_epsilon_relation k 3 (toSignedAxis (Step.Cm i)) (toSignedAxis (Step.Am i))
  rw [signedAxisStep_toSignedAxis, signedAxisStep_toSignedAxis] at hc
  have he3 : epsilon (toSignedAxis (Step.Cm i)) (toSignedAxis (Step.Am i)) = (-1:Int) := by
    show epsilon ((Sign.neg, Axis.CAxis i) : SignedAxis k)
          ((Sign.neg, Axis.AAxis i) : SignedAxis k) = -1
    rw [epsilon_CAxis_AAxis, if_pos rfl]; decide
  rw [he3] at hc
  rw [he1, he2, show invStep (Step.Cp i) = Step.Cm i from rfl, hc, zEpsPow_neg_one]
  exact mul_invXZZZ_cancel' k _

-- ===== dirB = invStep s identities (gen2'), s positive: Ap/Cp, 4 orientations =====

-- Ap,Cp: D(Ap)D(Cp)D(Am) = D(Cm)D(Cm)
theorem id_ApCp_b {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Ap i) : X k 3) * evalStep (Step.Cp i) * evalStep (Step.Am i)
      = evalStep (Step.Cm i) * evalStep (Step.Cm i) := by
  have h := gen2' (Step.Ap i) (Step.Cp i)
  -- invStep (Ap i) = Am i
  rw [show invStep (Step.Ap i) = Step.Am i from rfl] at h
  rw [h, step_sq_eq_invStep_mul_z (Step.Cm i),
      show invStep (Step.Cm i) = Step.Cp i from rfl]
  -- LHS: D(Cp)·zEpsPow(ε(Cp,Am)); RHS: D(invStep Cm)·zEpsPow(qSign Cm) = D(Cp)·zEpsPow 1
  have he : epsilon (toSignedAxis (Step.Cp i)) (toSignedAxis (Step.Am i)) = (1:Int) := by
    show epsilon ((Sign.pos, Axis.CAxis i) : SignedAxis k)
          ((Sign.neg, Axis.AAxis i) : SignedAxis k) = 1
    rw [epsilon_CAxis_AAxis, if_pos rfl]; decide
  have hq : qSign (toSignedAxis (Step.Cm i)) = (1:Int) := rfl
  rw [he, hq]

-- Ap,Cm: D(Ap)D(Cm)D(Am) = D(Cp)D(Cp)
theorem id_ApCm_b {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Ap i) : X k 3) * evalStep (Step.Cm i) * evalStep (Step.Am i)
      = evalStep (Step.Cp i) * evalStep (Step.Cp i) := by
  have h := gen2' (Step.Ap i) (Step.Cm i)
  rw [show invStep (Step.Ap i) = Step.Am i from rfl] at h
  rw [h, step_sq_eq_invStep_mul_z (Step.Cp i),
      show invStep (Step.Cp i) = Step.Cm i from rfl]
  have he : epsilon (toSignedAxis (Step.Cm i)) (toSignedAxis (Step.Am i)) = (-1:Int) := by
    show epsilon ((Sign.neg, Axis.CAxis i) : SignedAxis k)
          ((Sign.neg, Axis.AAxis i) : SignedAxis k) = -1
    rw [epsilon_CAxis_AAxis, if_pos rfl]; decide
  have hq : qSign (toSignedAxis (Step.Cp i)) = (-1:Int) := rfl
  rw [he, hq]

-- Cp,Ap: D(Cp)D(Ap)D(Cm) = D(Am)D(Am)
theorem id_CpAp_b {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Cp i) : X k 3) * evalStep (Step.Ap i) * evalStep (Step.Cm i)
      = evalStep (Step.Am i) * evalStep (Step.Am i) := by
  have h := gen2' (Step.Cp i) (Step.Ap i)
  rw [show invStep (Step.Cp i) = Step.Cm i from rfl] at h
  rw [h, step_sq_eq_invStep_mul_z (Step.Am i),
      show invStep (Step.Am i) = Step.Ap i from rfl]
  have he : epsilon (toSignedAxis (Step.Ap i)) (toSignedAxis (Step.Cm i)) = (-1:Int) := by
    show epsilon ((Sign.pos, Axis.AAxis i) : SignedAxis k)
          ((Sign.neg, Axis.CAxis i) : SignedAxis k) = -1
    rw [epsilon_AAxis_CAxis, if_pos rfl]; decide
  have hq : qSign (toSignedAxis (Step.Am i)) = (-1:Int) := rfl
  rw [he, hq]

-- Cp,Am: D(Cp)D(Am)D(Cm) = D(Ap)D(Ap)
theorem id_CpAm_b {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Cp i) : X k 3) * evalStep (Step.Am i) * evalStep (Step.Cm i)
      = evalStep (Step.Ap i) * evalStep (Step.Ap i) := by
  have h := gen2' (Step.Cp i) (Step.Am i)
  rw [show invStep (Step.Cp i) = Step.Cm i from rfl] at h
  rw [h, step_sq_eq_invStep_mul_z (Step.Ap i),
      show invStep (Step.Ap i) = Step.Am i from rfl]
  have he : epsilon (toSignedAxis (Step.Am i)) (toSignedAxis (Step.Cm i)) = (1:Int) := by
    show epsilon ((Sign.neg, Axis.AAxis i) : SignedAxis k)
          ((Sign.neg, Axis.CAxis i) : SignedAxis k) = 1
    rw [epsilon_AAxis_CAxis, if_pos rfl]; decide
  have hq : qSign (toSignedAxis (Step.Ap i)) = (1:Int) := rfl
  rw [he, hq]

-- ===== dirB = t identities (gen3'), s negative: Am/Cm, 4 orientations =====

-- Am,Cp: D(Am)D(Cp)D(Cp) = D(Cm)D(Am)
theorem id_AmCp_b {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Am i) : X k 3) * evalStep (Step.Cp i) * evalStep (Step.Cp i)
      = evalStep (Step.Cm i) * evalStep (Step.Am i) := by
  rw [gen3' (Step.Am i) (Step.Cp i)]
  have he : epsilon (toSignedAxis (Step.Am i)) (toSignedAxis (Step.Cm i)) = (1:Int) := by
    show epsilon ((Sign.neg, Axis.AAxis i) : SignedAxis k)
          ((Sign.neg, Axis.CAxis i) : SignedAxis k) = 1
    rw [epsilon_AAxis_CAxis, if_pos rfl]; decide
  have hq : qSign (toSignedAxis (Step.Cp i)) = (-1:Int) := rfl
  -- invStep (Cp i) = Cm i
  show evalStep (Step.Cm i) * evalStep (Step.Am i)
        * zEpsPow k 3 (epsilon (toSignedAxis (Step.Am i)) (toSignedAxis (invStep (Step.Cp i))))
        * zEpsPow k 3 (qSign (toSignedAxis (Step.Cp i)))
      = evalStep (Step.Cm i) * evalStep (Step.Am i)
  rw [show invStep (Step.Cp i) = Step.Cm i from rfl, he, hq, zEpsPow_one, zEpsPow_neg_one]
  exact mul_Z_invXZ_cancel k _

-- Am,Cm: D(Am)D(Cm)D(Cm) = D(Cp)D(Am)
theorem id_AmCm_b {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Am i) : X k 3) * evalStep (Step.Cm i) * evalStep (Step.Cm i)
      = evalStep (Step.Cp i) * evalStep (Step.Am i) := by
  rw [gen3' (Step.Am i) (Step.Cm i)]
  have he : epsilon (toSignedAxis (Step.Am i)) (toSignedAxis (Step.Cp i)) = (-1:Int) := by
    show epsilon ((Sign.neg, Axis.AAxis i) : SignedAxis k)
          ((Sign.pos, Axis.CAxis i) : SignedAxis k) = -1
    rw [epsilon_AAxis_CAxis, if_pos rfl]; decide
  have hq : qSign (toSignedAxis (Step.Cm i)) = (1:Int) := rfl
  show evalStep (Step.Cp i) * evalStep (Step.Am i)
        * zEpsPow k 3 (epsilon (toSignedAxis (Step.Am i)) (toSignedAxis (invStep (Step.Cm i))))
        * zEpsPow k 3 (qSign (toSignedAxis (Step.Cm i)))
      = evalStep (Step.Cp i) * evalStep (Step.Am i)
  rw [show invStep (Step.Cm i) = Step.Cp i from rfl, he, hq, zEpsPow_one, zEpsPow_neg_one]
  exact mul_invXZ_Z_cancel k _

-- Cm,Ap: D(Cm)D(Ap)D(Ap) = D(Am)D(Cm)
theorem id_CmAp_b {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Cm i) : X k 3) * evalStep (Step.Ap i) * evalStep (Step.Ap i)
      = evalStep (Step.Am i) * evalStep (Step.Cm i) := by
  rw [gen3' (Step.Cm i) (Step.Ap i)]
  have he : epsilon (toSignedAxis (Step.Cm i)) (toSignedAxis (Step.Am i)) = (-1:Int) := by
    show epsilon ((Sign.neg, Axis.CAxis i) : SignedAxis k)
          ((Sign.neg, Axis.AAxis i) : SignedAxis k) = -1
    rw [epsilon_CAxis_AAxis, if_pos rfl]; decide
  have hq : qSign (toSignedAxis (Step.Ap i)) = (1:Int) := rfl
  show evalStep (Step.Am i) * evalStep (Step.Cm i)
        * zEpsPow k 3 (epsilon (toSignedAxis (Step.Cm i)) (toSignedAxis (invStep (Step.Ap i))))
        * zEpsPow k 3 (qSign (toSignedAxis (Step.Ap i)))
      = evalStep (Step.Am i) * evalStep (Step.Cm i)
  rw [show invStep (Step.Ap i) = Step.Am i from rfl, he, hq, zEpsPow_one, zEpsPow_neg_one]
  exact mul_invXZ_Z_cancel k _

-- Cm,Am: D(Cm)D(Am)D(Am) = D(Ap)D(Cm)
theorem id_CmAm_b {k : Nat} [NeZero k] (i : Fin k) :
    (evalStep (Step.Cm i) : X k 3) * evalStep (Step.Am i) * evalStep (Step.Am i)
      = evalStep (Step.Ap i) * evalStep (Step.Cm i) := by
  rw [gen3' (Step.Cm i) (Step.Am i)]
  have he : epsilon (toSignedAxis (Step.Cm i)) (toSignedAxis (Step.Ap i)) = (1:Int) := by
    show epsilon ((Sign.neg, Axis.CAxis i) : SignedAxis k)
          ((Sign.pos, Axis.AAxis i) : SignedAxis k) = 1
    rw [epsilon_CAxis_AAxis, if_pos rfl]; decide
  have hq : qSign (toSignedAxis (Step.Am i)) = (-1:Int) := rfl
  show evalStep (Step.Ap i) * evalStep (Step.Cm i)
        * zEpsPow k 3 (epsilon (toSignedAxis (Step.Cm i)) (toSignedAxis (invStep (Step.Am i))))
        * zEpsPow k 3 (qSign (toSignedAxis (Step.Am i)))
      = evalStep (Step.Ap i) * evalStep (Step.Cm i)
  rw [show invStep (Step.Am i) = Step.Ap i from rfl, he, hq, zEpsPow_one, zEpsPow_neg_one]
  exact mul_Z_invXZ_cancel k _


/-! ### Wrapper helpers -/

-- inBall2Nbr def
def inBall2Nbr {k} [NeZero k] (p q y : X k 3) : Prop := blackAdjP k 3 q y ∧ distLe k 3 p 2 y

-- distinctness of q*evalStep for distinct directions
theorem q_evalStep_ne {k : Nat} [NeZero k] (q : X k 3) {e1 e2 : Step k}
    (h : e1 ≠ e2) : q * evalStep e1 ≠ q * evalStep e2 := by
  intro heq
  have hst : (evalStep e1 : X k 3) = evalStep e2 := left_cancel_X k 3 (x := q) heq
  have hproj : projT (evalStep e1 : X k 3) = projT (evalStep e2) := by rw [hst]
  exact h (evalStep_proj_inj_n3 e1 e2 hproj)

-- distLe of q*evalStep e via a length-2 word identity (p-free)
theorem distLe_qstep2 {k : Nat} [NeZero k] (p : X k 3) (s t e w0 w1 : Step k)
    (hid : (evalStep s : X k 3) * evalStep t * evalStep e = evalStep w0 * evalStep w1) :
    distLe k 3 p 2 (p * evalStep s * evalStep t * evalStep e) := by
  refine ⟨[w0, w1], by rw [List.length_cons, List.length_cons, List.length_nil]; omega, ?_⟩
  rw [mul_assoc_X k 3 (p * evalStep s) (evalStep t) (evalStep e),
      mul_assoc_X k 3 p (evalStep s) (evalStep t * evalStep e),
      ← mul_assoc_X k 3 (evalStep s) (evalStep t) (evalStep e), hid]
  show p * (evalStep w0 * evalStep w1) = p * evalWord k 3 [w0, w1]
  rw [evalWord_cons, evalWord_cons, evalWord_nil, mul_one_X]

-- distLe of q*evalStep e via a length-1 word identity (p-free) [back-step]
theorem distLe_qstep1 {k : Nat} [NeZero k] (p : X k 3) (s t e w0 : Step k)
    (hid : (evalStep s : X k 3) * evalStep t * evalStep e = evalStep w0) :
    distLe k 3 p 2 (p * evalStep s * evalStep t * evalStep e) := by
  refine ⟨[w0], by rw [List.length_cons, List.length_nil]; omega, ?_⟩
  rw [mul_assoc_X k 3 (p * evalStep s) (evalStep t) (evalStep e),
      mul_assoc_X k 3 p (evalStep s) (evalStep t * evalStep e),
      ← mul_assoc_X k 3 (evalStep s) (evalStep t) (evalStep e), hid]
  show p * evalStep w0 = p * evalWord k 3 [w0]
  rw [evalWord_cons, evalWord_nil, mul_one_X]



/-! ### Per-orientation three-neighbour lemma: Ap,Cp -/

theorem three_ApCp {k : Nat} [NeZero k] (p : X k 3) (i : Fin k) :
    ∃ y₁ y₂ y₃ : X k 3, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      inBall2Nbr p (p * evalStep (Step.Ap i) * evalStep (Step.Cp i)) y₁ ∧
      inBall2Nbr p (p * evalStep (Step.Ap i) * evalStep (Step.Cp i)) y₂ ∧
      inBall2Nbr p (p * evalStep (Step.Ap i) * evalStep (Step.Cp i)) y₃ := by
  -- q = p·D(Ap)·D(Cp). directions: invStep t = Cm, s = Ap, dirB = invStep s = Am.
  refine ⟨(p * evalStep (Step.Ap i) * evalStep (Step.Cp i)) * evalStep (invStep (Step.Cp i)),
          (p * evalStep (Step.Ap i) * evalStep (Step.Cp i)) * evalStep (Step.Ap i),
          (p * evalStep (Step.Ap i) * evalStep (Step.Cp i)) * evalStep (Step.Am i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- y1 ≠ y2: directions invStep (Cp) = Cm vs Ap
    exact q_evalStep_ne (p * evalStep (Step.Ap i) * evalStep (Step.Cp i))
      (e1 := invStep (Step.Cp i)) (e2 := Step.Ap i) (by simp [invStep])
  · -- y1 ≠ y3: Cm vs Am
    exact q_evalStep_ne (p * evalStep (Step.Ap i) * evalStep (Step.Cp i))
      (e1 := invStep (Step.Cp i)) (e2 := Step.Am i) (by simp [invStep])
  · -- y2 ≠ y3: Ap vs Am
    exact q_evalStep_ne (p * evalStep (Step.Ap i) * evalStep (Step.Cp i))
      (e1 := Step.Ap i) (e2 := Step.Am i) (by simp)
  · -- y1 inBall2Nbr: back-step
    exact ⟨⟨invStep (Step.Cp i), rfl⟩,
      distLe_qstep1 p (Step.Ap i) (Step.Cp i) (invStep (Step.Cp i)) (Step.Ap i)
        (stt_invStept (Step.Ap i) (Step.Cp i))⟩
  · -- y2 inBall2Nbr: e = s, word [Am, Cp]
    exact ⟨⟨Step.Ap i, rfl⟩,
      distLe_qstep2 p (Step.Ap i) (Step.Cp i) (Step.Ap i) (Step.Am i) (Step.Cp i)
        (id_ApCp_s i)⟩
  · -- y3 inBall2Nbr: e = Am, word [Cm, Cm]
    exact ⟨⟨Step.Am i, rfl⟩,
      distLe_qstep2 p (Step.Ap i) (Step.Cp i) (Step.Am i) (Step.Cm i) (Step.Cm i)
        (id_ApCp_b i)⟩



/-! ### Per-orientation: Ap,Cm -/
theorem three_ApCm {k : Nat} [NeZero k] (p : X k 3) (i : Fin k) :
    ∃ y₁ y₂ y₃ : X k 3, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      inBall2Nbr p (p * evalStep (Step.Ap i) * evalStep (Step.Cm i)) y₁ ∧
      inBall2Nbr p (p * evalStep (Step.Ap i) * evalStep (Step.Cm i)) y₂ ∧
      inBall2Nbr p (p * evalStep (Step.Ap i) * evalStep (Step.Cm i)) y₃ := by
  refine ⟨(p * evalStep (Step.Ap i) * evalStep (Step.Cm i)) * evalStep (invStep (Step.Cm i)),
          (p * evalStep (Step.Ap i) * evalStep (Step.Cm i)) * evalStep (Step.Ap i),
          (p * evalStep (Step.Ap i) * evalStep (Step.Cm i)) * evalStep (Step.Am i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact q_evalStep_ne (p * evalStep (Step.Ap i) * evalStep (Step.Cm i))
      (e1 := invStep (Step.Cm i)) (e2 := Step.Ap i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Ap i) * evalStep (Step.Cm i))
      (e1 := invStep (Step.Cm i)) (e2 := Step.Am i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Ap i) * evalStep (Step.Cm i))
      (e1 := Step.Ap i) (e2 := Step.Am i) (by simp)
  · exact ⟨⟨invStep (Step.Cm i), rfl⟩,
      distLe_qstep1 p (Step.Ap i) (Step.Cm i) (invStep (Step.Cm i)) (Step.Ap i)
        (stt_invStept (Step.Ap i) (Step.Cm i))⟩
  · exact ⟨⟨Step.Ap i, rfl⟩,
      distLe_qstep2 p (Step.Ap i) (Step.Cm i) (Step.Ap i) (Step.Cm i) (Step.Am i)
        (id_ApCm_s i)⟩
  · exact ⟨⟨Step.Am i, rfl⟩,
      distLe_qstep2 p (Step.Ap i) (Step.Cm i) (Step.Am i) (Step.Cp i) (Step.Cp i)
        (id_ApCm_b i)⟩

/-! ### Per-orientation: Am,Cp -/
theorem three_AmCp {k : Nat} [NeZero k] (p : X k 3) (i : Fin k) :
    ∃ y₁ y₂ y₃ : X k 3, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      inBall2Nbr p (p * evalStep (Step.Am i) * evalStep (Step.Cp i)) y₁ ∧
      inBall2Nbr p (p * evalStep (Step.Am i) * evalStep (Step.Cp i)) y₂ ∧
      inBall2Nbr p (p * evalStep (Step.Am i) * evalStep (Step.Cp i)) y₃ := by
  refine ⟨(p * evalStep (Step.Am i) * evalStep (Step.Cp i)) * evalStep (invStep (Step.Cp i)),
          (p * evalStep (Step.Am i) * evalStep (Step.Cp i)) * evalStep (Step.Am i),
          (p * evalStep (Step.Am i) * evalStep (Step.Cp i)) * evalStep (Step.Cp i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact q_evalStep_ne (p * evalStep (Step.Am i) * evalStep (Step.Cp i))
      (e1 := invStep (Step.Cp i)) (e2 := Step.Am i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Am i) * evalStep (Step.Cp i))
      (e1 := invStep (Step.Cp i)) (e2 := Step.Cp i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Am i) * evalStep (Step.Cp i))
      (e1 := Step.Am i) (e2 := Step.Cp i) (by simp)
  · exact ⟨⟨invStep (Step.Cp i), rfl⟩,
      distLe_qstep1 p (Step.Am i) (Step.Cp i) (invStep (Step.Cp i)) (Step.Am i)
        (stt_invStept (Step.Am i) (Step.Cp i))⟩
  · exact ⟨⟨Step.Am i, rfl⟩,
      distLe_qstep2 p (Step.Am i) (Step.Cp i) (Step.Am i) (Step.Ap i) (Step.Cp i)
        (id_AmCp_s i)⟩
  · exact ⟨⟨Step.Cp i, rfl⟩,
      distLe_qstep2 p (Step.Am i) (Step.Cp i) (Step.Cp i) (Step.Cm i) (Step.Am i)
        (id_AmCp_b i)⟩

/-! ### Per-orientation: Am,Cm -/
theorem three_AmCm {k : Nat} [NeZero k] (p : X k 3) (i : Fin k) :
    ∃ y₁ y₂ y₃ : X k 3, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      inBall2Nbr p (p * evalStep (Step.Am i) * evalStep (Step.Cm i)) y₁ ∧
      inBall2Nbr p (p * evalStep (Step.Am i) * evalStep (Step.Cm i)) y₂ ∧
      inBall2Nbr p (p * evalStep (Step.Am i) * evalStep (Step.Cm i)) y₃ := by
  refine ⟨(p * evalStep (Step.Am i) * evalStep (Step.Cm i)) * evalStep (invStep (Step.Cm i)),
          (p * evalStep (Step.Am i) * evalStep (Step.Cm i)) * evalStep (Step.Am i),
          (p * evalStep (Step.Am i) * evalStep (Step.Cm i)) * evalStep (Step.Cm i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact q_evalStep_ne (p * evalStep (Step.Am i) * evalStep (Step.Cm i))
      (e1 := invStep (Step.Cm i)) (e2 := Step.Am i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Am i) * evalStep (Step.Cm i))
      (e1 := invStep (Step.Cm i)) (e2 := Step.Cm i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Am i) * evalStep (Step.Cm i))
      (e1 := Step.Am i) (e2 := Step.Cm i) (by simp)
  · exact ⟨⟨invStep (Step.Cm i), rfl⟩,
      distLe_qstep1 p (Step.Am i) (Step.Cm i) (invStep (Step.Cm i)) (Step.Am i)
        (stt_invStept (Step.Am i) (Step.Cm i))⟩
  · exact ⟨⟨Step.Am i, rfl⟩,
      distLe_qstep2 p (Step.Am i) (Step.Cm i) (Step.Am i) (Step.Cm i) (Step.Ap i)
        (id_AmCm_s i)⟩
  · exact ⟨⟨Step.Cm i, rfl⟩,
      distLe_qstep2 p (Step.Am i) (Step.Cm i) (Step.Cm i) (Step.Cp i) (Step.Am i)
        (id_AmCm_b i)⟩

/-! ### Per-orientation: Cp,Ap -/
theorem three_CpAp {k : Nat} [NeZero k] (p : X k 3) (i : Fin k) :
    ∃ y₁ y₂ y₃ : X k 3, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      inBall2Nbr p (p * evalStep (Step.Cp i) * evalStep (Step.Ap i)) y₁ ∧
      inBall2Nbr p (p * evalStep (Step.Cp i) * evalStep (Step.Ap i)) y₂ ∧
      inBall2Nbr p (p * evalStep (Step.Cp i) * evalStep (Step.Ap i)) y₃ := by
  refine ⟨(p * evalStep (Step.Cp i) * evalStep (Step.Ap i)) * evalStep (invStep (Step.Ap i)),
          (p * evalStep (Step.Cp i) * evalStep (Step.Ap i)) * evalStep (Step.Cp i),
          (p * evalStep (Step.Cp i) * evalStep (Step.Ap i)) * evalStep (Step.Cm i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact q_evalStep_ne (p * evalStep (Step.Cp i) * evalStep (Step.Ap i))
      (e1 := invStep (Step.Ap i)) (e2 := Step.Cp i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Cp i) * evalStep (Step.Ap i))
      (e1 := invStep (Step.Ap i)) (e2 := Step.Cm i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Cp i) * evalStep (Step.Ap i))
      (e1 := Step.Cp i) (e2 := Step.Cm i) (by simp)
  · exact ⟨⟨invStep (Step.Ap i), rfl⟩,
      distLe_qstep1 p (Step.Cp i) (Step.Ap i) (invStep (Step.Ap i)) (Step.Cp i)
        (stt_invStept (Step.Cp i) (Step.Ap i))⟩
  · exact ⟨⟨Step.Cp i, rfl⟩,
      distLe_qstep2 p (Step.Cp i) (Step.Ap i) (Step.Cp i) (Step.Cm i) (Step.Ap i)
        (id_CpAp_s i)⟩
  · exact ⟨⟨Step.Cm i, rfl⟩,
      distLe_qstep2 p (Step.Cp i) (Step.Ap i) (Step.Cm i) (Step.Am i) (Step.Am i)
        (id_CpAp_b i)⟩

/-! ### Per-orientation: Cp,Am -/
theorem three_CpAm {k : Nat} [NeZero k] (p : X k 3) (i : Fin k) :
    ∃ y₁ y₂ y₃ : X k 3, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      inBall2Nbr p (p * evalStep (Step.Cp i) * evalStep (Step.Am i)) y₁ ∧
      inBall2Nbr p (p * evalStep (Step.Cp i) * evalStep (Step.Am i)) y₂ ∧
      inBall2Nbr p (p * evalStep (Step.Cp i) * evalStep (Step.Am i)) y₃ := by
  refine ⟨(p * evalStep (Step.Cp i) * evalStep (Step.Am i)) * evalStep (invStep (Step.Am i)),
          (p * evalStep (Step.Cp i) * evalStep (Step.Am i)) * evalStep (Step.Cp i),
          (p * evalStep (Step.Cp i) * evalStep (Step.Am i)) * evalStep (Step.Cm i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact q_evalStep_ne (p * evalStep (Step.Cp i) * evalStep (Step.Am i))
      (e1 := invStep (Step.Am i)) (e2 := Step.Cp i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Cp i) * evalStep (Step.Am i))
      (e1 := invStep (Step.Am i)) (e2 := Step.Cm i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Cp i) * evalStep (Step.Am i))
      (e1 := Step.Cp i) (e2 := Step.Cm i) (by simp)
  · exact ⟨⟨invStep (Step.Am i), rfl⟩,
      distLe_qstep1 p (Step.Cp i) (Step.Am i) (invStep (Step.Am i)) (Step.Cp i)
        (stt_invStept (Step.Cp i) (Step.Am i))⟩
  · exact ⟨⟨Step.Cp i, rfl⟩,
      distLe_qstep2 p (Step.Cp i) (Step.Am i) (Step.Cp i) (Step.Am i) (Step.Cm i)
        (id_CpAm_s i)⟩
  · exact ⟨⟨Step.Cm i, rfl⟩,
      distLe_qstep2 p (Step.Cp i) (Step.Am i) (Step.Cm i) (Step.Ap i) (Step.Ap i)
        (id_CpAm_b i)⟩

/-! ### Per-orientation: Cm,Ap -/
theorem three_CmAp {k : Nat} [NeZero k] (p : X k 3) (i : Fin k) :
    ∃ y₁ y₂ y₃ : X k 3, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      inBall2Nbr p (p * evalStep (Step.Cm i) * evalStep (Step.Ap i)) y₁ ∧
      inBall2Nbr p (p * evalStep (Step.Cm i) * evalStep (Step.Ap i)) y₂ ∧
      inBall2Nbr p (p * evalStep (Step.Cm i) * evalStep (Step.Ap i)) y₃ := by
  refine ⟨(p * evalStep (Step.Cm i) * evalStep (Step.Ap i)) * evalStep (invStep (Step.Ap i)),
          (p * evalStep (Step.Cm i) * evalStep (Step.Ap i)) * evalStep (Step.Cm i),
          (p * evalStep (Step.Cm i) * evalStep (Step.Ap i)) * evalStep (Step.Ap i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact q_evalStep_ne (p * evalStep (Step.Cm i) * evalStep (Step.Ap i))
      (e1 := invStep (Step.Ap i)) (e2 := Step.Cm i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Cm i) * evalStep (Step.Ap i))
      (e1 := invStep (Step.Ap i)) (e2 := Step.Ap i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Cm i) * evalStep (Step.Ap i))
      (e1 := Step.Cm i) (e2 := Step.Ap i) (by simp)
  · exact ⟨⟨invStep (Step.Ap i), rfl⟩,
      distLe_qstep1 p (Step.Cm i) (Step.Ap i) (invStep (Step.Ap i)) (Step.Cm i)
        (stt_invStept (Step.Cm i) (Step.Ap i))⟩
  · exact ⟨⟨Step.Cm i, rfl⟩,
      distLe_qstep2 p (Step.Cm i) (Step.Ap i) (Step.Cm i) (Step.Cp i) (Step.Ap i)
        (id_CmAp_s i)⟩
  · exact ⟨⟨Step.Ap i, rfl⟩,
      distLe_qstep2 p (Step.Cm i) (Step.Ap i) (Step.Ap i) (Step.Am i) (Step.Cm i)
        (id_CmAp_b i)⟩

/-! ### Per-orientation: Cm,Am -/
theorem three_CmAm {k : Nat} [NeZero k] (p : X k 3) (i : Fin k) :
    ∃ y₁ y₂ y₃ : X k 3, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      inBall2Nbr p (p * evalStep (Step.Cm i) * evalStep (Step.Am i)) y₁ ∧
      inBall2Nbr p (p * evalStep (Step.Cm i) * evalStep (Step.Am i)) y₂ ∧
      inBall2Nbr p (p * evalStep (Step.Cm i) * evalStep (Step.Am i)) y₃ := by
  refine ⟨(p * evalStep (Step.Cm i) * evalStep (Step.Am i)) * evalStep (invStep (Step.Am i)),
          (p * evalStep (Step.Cm i) * evalStep (Step.Am i)) * evalStep (Step.Cm i),
          (p * evalStep (Step.Cm i) * evalStep (Step.Am i)) * evalStep (Step.Am i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact q_evalStep_ne (p * evalStep (Step.Cm i) * evalStep (Step.Am i))
      (e1 := invStep (Step.Am i)) (e2 := Step.Cm i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Cm i) * evalStep (Step.Am i))
      (e1 := invStep (Step.Am i)) (e2 := Step.Am i) (by simp [invStep])
  · exact q_evalStep_ne (p * evalStep (Step.Cm i) * evalStep (Step.Am i))
      (e1 := Step.Cm i) (e2 := Step.Am i) (by simp)
  · exact ⟨⟨invStep (Step.Am i), rfl⟩,
      distLe_qstep1 p (Step.Cm i) (Step.Am i) (invStep (Step.Am i)) (Step.Cm i)
        (stt_invStept (Step.Cm i) (Step.Am i))⟩
  · exact ⟨⟨Step.Cm i, rfl⟩,
      distLe_qstep2 p (Step.Cm i) (Step.Am i) (Step.Cm i) (Step.Am i) (Step.Cp i)
        (id_CmAm_s i)⟩
  · exact ⟨⟨Step.Am i, rfl⟩,
      distLe_qstep2 p (Step.Cm i) (Step.Am i) (Step.Am i) (Step.Ap i) (Step.Cm i)
        (id_CmAm_b i)⟩



/-! ### MAIN THEOREM 1: three in-ball-2 neighbours -/

theorem three_inBall2Nbrs_of_noncommuting_bent {k : Nat} [NeZero k] (p : X k 3) (s t : Step k)
    (hε : epsilon (toSignedAxis s) (toSignedAxis t) ≠ 0) :
    ∃ y₁ y₂ y₃ : X k 3, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      inBall2Nbr p (p * evalStep s * evalStep t) y₁ ∧
      inBall2Nbr p (p * evalStep s * evalStep t) y₂ ∧
      inBall2Nbr p (p * evalStep s * evalStep t) y₃ := by
  cases s <;> cases t <;> rename_i is it
  -- AA (4): ε = 0
  case Ap.Ap => exact absurd (epsilon_AAxis_AAxis Sign.pos Sign.pos is it) hε
  case Ap.Am => exact absurd (epsilon_AAxis_AAxis Sign.pos Sign.neg is it) hε
  case Am.Ap => exact absurd (epsilon_AAxis_AAxis Sign.neg Sign.pos is it) hε
  case Am.Am => exact absurd (epsilon_AAxis_AAxis Sign.neg Sign.neg is it) hε
  -- CC (4): ε = 0
  case Cp.Cp => exact absurd (epsilon_CAxis_CAxis Sign.pos Sign.pos is it) hε
  case Cp.Cm => exact absurd (epsilon_CAxis_CAxis Sign.pos Sign.neg is it) hε
  case Cm.Cp => exact absurd (epsilon_CAxis_CAxis Sign.neg Sign.pos is it) hε
  case Cm.Cm => exact absurd (epsilon_CAxis_CAxis Sign.neg Sign.neg is it) hε
  -- AC (4): need is = it
  case Ap.Cp =>
    by_cases h : is = it
    · subst h; exact three_ApCp p is
    · exact absurd (by simp only [toSignedAxis, epsilon_AAxis_CAxis, if_neg h] :
        epsilon (toSignedAxis (Step.Ap is)) (toSignedAxis (Step.Cp it)) = 0) hε
  case Ap.Cm =>
    by_cases h : is = it
    · subst h; exact three_ApCm p is
    · exact absurd (by simp only [toSignedAxis, epsilon_AAxis_CAxis, if_neg h] :
        epsilon (toSignedAxis (Step.Ap is)) (toSignedAxis (Step.Cm it)) = 0) hε
  case Am.Cp =>
    by_cases h : is = it
    · subst h; exact three_AmCp p is
    · exact absurd (by simp only [toSignedAxis, epsilon_AAxis_CAxis, if_neg h] :
        epsilon (toSignedAxis (Step.Am is)) (toSignedAxis (Step.Cp it)) = 0) hε
  case Am.Cm =>
    by_cases h : is = it
    · subst h; exact three_AmCm p is
    · exact absurd (by simp only [toSignedAxis, epsilon_AAxis_CAxis, if_neg h] :
        epsilon (toSignedAxis (Step.Am is)) (toSignedAxis (Step.Cm it)) = 0) hε
  -- CA (4): need is = it
  case Cp.Ap =>
    by_cases h : is = it
    · subst h; exact three_CpAp p is
    · exact absurd (by simp only [toSignedAxis, epsilon_CAxis_AAxis, if_neg h] :
        epsilon (toSignedAxis (Step.Cp is)) (toSignedAxis (Step.Ap it)) = 0) hε
  case Cp.Am =>
    by_cases h : is = it
    · subst h; exact three_CpAm p is
    · exact absurd (by simp only [toSignedAxis, epsilon_CAxis_AAxis, if_neg h] :
        epsilon (toSignedAxis (Step.Cp is)) (toSignedAxis (Step.Am it)) = 0) hε
  case Cm.Ap =>
    by_cases h : is = it
    · subst h; exact three_CmAp p is
    · exact absurd (by simp only [toSignedAxis, epsilon_CAxis_AAxis, if_neg h] :
        epsilon (toSignedAxis (Step.Cm is)) (toSignedAxis (Step.Ap it)) = 0) hε
  case Cm.Am =>
    by_cases h : is = it
    · subst h; exact three_CmAm p is
    · exact absurd (by simp only [toSignedAxis, epsilon_CAxis_AAxis, if_neg h] :
        epsilon (toSignedAxis (Step.Cm is)) (toSignedAxis (Step.Am it)) = 0) hε



/-! ### MAIN THEOREM 2: not degInBall2Eq2 -/

theorem not_degInBall2Eq2_of_noncommuting_bent {k : Nat} [NeZero k] (p : X k 3) (s t : Step k)
    (hε : epsilon (toSignedAxis s) (toSignedAxis t) ≠ 0) :
    ¬ degInBall2Eq2 p (p * evalStep s * evalStep t) := by
  intro hdeg
  obtain ⟨u, v, _huv, _, _, _, _, hcov⟩ := hdeg
  obtain ⟨y₁, y₂, y₃, h12, h13, h23, hy1, hy2, hy3⟩ :=
    three_inBall2Nbrs_of_noncommuting_bent p s t hε
  have c1 := hcov y₁ hy1.1 hy1.2
  have c2 := hcov y₂ hy2.1 hy2.2
  have c3 := hcov y₃ hy3.1 hy3.2
  rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rcases c3 with h3 | h3
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)

/-! ### Section N: the HARD reverse direction and the iff (`n = 3`)

This packet (N3-3b-3) assembles the reverse direction
`straight2 → straight2Alg` from the feeders above, and packages it with the
easy direction `straight2_of_alg` into the algebraic / graph-local equivalence
`straight2_iff_alg`.

The reverse-direction case split (on the two extracted steps `s`, `t`):
* `s = t`: the product is already a square, witness `d := s`;
* `t = invStep s`: then `q = p`, contradicting `¬ distLe … 1 q` from `distEq … 2`;
* `s ≠ t` and `t ≠ invStep s`: a genuinely "bent" two-step product, ruled out
  by the `ε`-dichotomy — commuting (`ε = 0`) breaks `twoStepUnique`
  (`not_twoStepUnique_of_commuting_bent`), non-commuting (`ε ≠ 0`) breaks
  `degInBall2Eq2` (`not_degInBall2Eq2_of_noncommuting_bent`). -/

/-- **TARGET 1 (`alg_of_straight2`, `n = 3`).**  The HARD reverse direction:
the graph-local `straight2 p q` forces the algebraic square form
`q = p · evalStep d · evalStep d`. -/
theorem alg_of_straight2 {k : Nat} [NeZero k] (p q : X k 3) :
    straight2 p q → straight2Alg p q := by
  rintro ⟨hdistEq2, htwoStep, hdeg⟩
  obtain ⟨s, t, hq⟩ := distEq2_exists_two_steps p q hdistEq2
  by_cases hst : s = t
  · -- straight: witness `d := s`.
    exact ⟨s, by rw [hq, hst]⟩
  · by_cases hti : t = invStep s
    · -- `q = p`, contradicting `¬ distLe … 1 q` from `distEq … 2`.
      exfalso
      have hqp : q = p := by
        rw [hq, hti, mul_assoc_X k 3 p (evalStep s) (evalStep (invStep s)),
            evalStep_invStep, mul_invX, mul_one_X]
      exact hdistEq2.2 (by rw [hqp]; exact distLe_refl k 3 p 1)
    · -- `s ≠ t` and `t ≠ invStep s`: bent.  Split on `ε`.
      by_cases hep : epsilon (toSignedAxis s) (toSignedAxis t) = 0
      · -- commuting bent: contradicts `twoStepUnique`.
        exfalso
        exact not_twoStepUnique_of_commuting_bent p s t hst hep
          (by rw [← hq]; exact htwoStep)
      · -- non-commuting bent: contradicts `degInBall2Eq2`.
        exfalso
        exact not_degInBall2Eq2_of_noncommuting_bent p s t hep
          (by rw [← hq]; exact hdeg)

/-- **TARGET 2 (`straight2_iff_alg`, `n = 3`).**  The algebraic / graph-local
equivalence: `straight2 p q ↔ q = p · evalStep d · evalStep d` for some `d`.
Forward is the HARD direction `alg_of_straight2`; reverse is the easy
`straight2_of_alg`. -/
theorem straight2_iff_alg {k : Nat} [NeZero k] (p q : X k 3) :
    straight2 p q ↔ straight2Alg p q :=
  ⟨alg_of_straight2 p q, straight2_of_alg p q⟩

/-! ### Section O: reverse construction for `red3_iff_z` (`n = 3`)

These two lemmas (packet N3-3c-1) exhibit an explicit straight 3-step path
`p ~ x ~ y ~ q` witnessing `red3 p q` for the two central red endpoints
`q = p · Z` and `q = p · Z⁻¹`.  The path is the "all-`d`" path with
`x := p · D`, `y := p · D · D`, where `D = evalStep d` for `d := Ap 0`
(resp. `Cp 0`); the third leg lands on `q` because `D³ = Z^{qSign d}` collapses
to `Z` (resp. `Z⁻¹`) at `n = 3` (`evalStep_cube_eq_qSign_step` +
`qSign_pos_AAxis = 1` / `qSign_pos_CAxis = -1`).  Both `straight2 p y` (forward
square) and `straight2 q x` (backward square, `x = q · D⁻¹ · D⁻¹` after
substituting the cube) feed from the easy direction `straight2_of_alg`. -/

/-- **Reverse construction, generic step form.**  Given a directed generator `d`
whose cube collapses to a central endpoint `z` (`p · z = p · D · D · D`), the
central endpoint `p · z` satisfies `red3 p (p · z)` via the explicit straight
3-step path `p ~ p·D ~ p·D·D ~ p·z`.  Both `straight2` clauses feed from the easy
direction `straight2_of_alg`. -/
theorem red3_of_cube {k : Nat} [NeZero k] (p : X k 3) (d : Step k) (z : X k 3)
    (hcube : p * z = p * evalStep d * evalStep d * evalStep d) :
    red3 p (p * z) := by
  -- Backward square cancellation: `D · D⁻¹ = 1`.
  have hcancel : evalStep d * evalStep (invStep d) = (1 : X k 3) := by
    rw [evalStep_invStep, mul_invX]
  refine ⟨p * evalStep d, p * evalStep d * evalStep d,
    ⟨d, rfl⟩, ⟨d, rfl⟩, ⟨d, hcube⟩,
    straight2_of_alg p (p * evalStep d * evalStep d) ⟨d, rfl⟩,
    straight2_of_alg (p * z) (p * evalStep d) ⟨invStep d, ?_⟩⟩
  -- Goal: `p · D = (p · z) · D⁻¹ · D⁻¹`.  Substitute the cube, then cancel twice.
  rw [hcube,
      mul_assoc_X k 3 (p * evalStep d * evalStep d) (evalStep d) (evalStep (invStep d)),
      hcancel, mul_one_X,
      mul_assoc_X k 3 (p * evalStep d) (evalStep d) (evalStep (invStep d)),
      hcancel, mul_one_X]

/-- **Reverse construction for `Z`.**  The central red endpoint `p · Z` satisfies
`red3 p (p · Z)` via the explicit straight 3-step path `p ~ p·D ~ p·D·D ~ p·Z`
with `D = evalStep (Ap 0)`; the cube collapses to `Z` because
`qSign (toSignedAxis (Ap 0)) = 1`. -/
theorem red3_of_Z {k : Nat} [NeZero k] (p : X k 3) : red3 p (p * Z k 3) := by
  refine red3_of_cube p (Step.Ap (0 : Fin k)) (Z k 3) ?_
  rw [mul_assoc_X k 3 p (evalStep (Step.Ap (0 : Fin k))) (evalStep (Step.Ap (0 : Fin k))),
      mul_assoc_X k 3 p (evalStep (Step.Ap (0 : Fin k)) * evalStep (Step.Ap (0 : Fin k)))
        (evalStep (Step.Ap (0 : Fin k))),
      evalStep_cube_eq_qSign_step (Step.Ap (0 : Fin k))]
  show p * Z k 3 = p * zEpsPow k 3 (qSign ((Sign.pos, Axis.AAxis (0 : Fin k))))
  rw [qSign_pos_AAxis, zEpsPow_one]

/-- **Reverse construction for `Z⁻¹`.**  The central red endpoint `p · Z⁻¹`
satisfies `red3 p (p · Z⁻¹)` via the explicit straight 3-step path
`p ~ p·D ~ p·D·D ~ p·Z⁻¹` with `D = evalStep (Cp 0)`; the cube collapses to `Z⁻¹`
because `qSign (toSignedAxis (Cp 0)) = -1`. -/
theorem red3_of_invX_Z {k : Nat} [NeZero k] (p : X k 3) :
    red3 p (p * invX k 3 (Z k 3)) := by
  refine red3_of_cube p (Step.Cp (0 : Fin k)) (invX k 3 (Z k 3)) ?_
  rw [mul_assoc_X k 3 p (evalStep (Step.Cp (0 : Fin k))) (evalStep (Step.Cp (0 : Fin k))),
      mul_assoc_X k 3 p (evalStep (Step.Cp (0 : Fin k)) * evalStep (Step.Cp (0 : Fin k)))
        (evalStep (Step.Cp (0 : Fin k))),
      evalStep_cube_eq_qSign_step (Step.Cp (0 : Fin k))]
  show p * invX k 3 (Z k 3)
      = p * zEpsPow k 3 (qSign ((Sign.pos, Axis.CAxis (0 : Fin k))))
  rw [qSign_pos_CAxis, zEpsPow_neg_one]

/-! ### Section P: FORWARD extraction for `red3_iff_z` (`n = 3`)

The HARD half of `red3_iff_z`: a `red3 p q` configuration forces `q` to be one of
the two central red endpoints `p · Z` or `p · Z⁻¹`.

Route (architect's 8 steps).  Unfold `red3 p q` to `p ~ x ~ y ~ q` with
`straight2 p y`, `straight2 q x`.  From `straight2 p y` the algebraic form gives
`y = p · D · D` (`D = evalStep d`); uniqueness of the 2-step middle of `p ~ _ ~ y`
identifies `x = p · D`.  Reversing the path (`q ~ y ~ x`) and applying the same
uniqueness to `straight2 q x` (`x = q · E · E`, `E = evalStep e`) identifies
`y = q · E`.  Forcing the two descriptions of `x`/`y` to agree pins `e = invStep d`,
whence `q = p · D · D · D`.  At `n = 3` the cube collapses to `Z^{qSign d}`, which
is `Z` or `Z⁻¹` by `qSign ∈ {±1}`. -/

/-- **FORWARD extraction (`red3 → central`, `n = 3`).**  A `red3 p q` pair forces
the central red endpoints: `q = p · Z` or `q = p · Z⁻¹`. -/
theorem red3_forward {k : Nat} [NeZero k] {p q : X k 3} :
    red3 p q → q = p * Z k 3 ∨ q = p * invX k 3 (Z k 3) := by
  intro hred
  -- Step 1: unfold the red3 configuration.
  obtain ⟨x, y, hpx, hxy, hyq, hpy, hqx⟩ := hred
  -- Step 2: algebraic form of `straight2 p y`.
  obtain ⟨d, hyd⟩ := (straight2_iff_alg p y).mp hpy
  -- hyd : y = p * evalStep d * evalStep d
  -- Step 3: identify x = p * evalStep d via uniqueness of the middle of p ~ _ ~ y.
  have htu : twoStepUnique p y := by rw [hyd]; exact twoStepUnique_of_step_sq p d
  obtain ⟨m, _, _, huniq⟩ := htu
  have hxm : x = m := huniq x hpx hxy
  have hpdm : p * evalStep d = m :=
    huniq (p * evalStep d) ⟨d, rfl⟩ ⟨d, hyd⟩
  have hxd : x = p * evalStep d := hxm.trans hpdm.symm
  -- Step 4: reverse the path to q ~ y ~ x.
  obtain ⟨c, hc⟩ := hyq    -- hc : q = y * evalStep c
  obtain ⟨b, hb⟩ := hxy    -- hb : y = x * evalStep b
  -- blackAdjP q y : y = q * evalStep (invStep c).
  have hqy : blackAdjP k 3 q y := by
    refine ⟨invStep c, ?_⟩
    rw [hc, evalStep_invStep,
        mul_assoc_X k 3 y (evalStep c) (invX k 3 (evalStep c)), mul_invX, mul_one_X]
  -- blackAdjP y x : x = y * evalStep (invStep b).
  have hyx : blackAdjP k 3 y x := by
    refine ⟨invStep b, ?_⟩
    rw [hb, evalStep_invStep,
        mul_assoc_X k 3 x (evalStep b) (invX k 3 (evalStep b)), mul_invX, mul_one_X]
  -- Step 5: algebraic form of `straight2 q x`; identify y = q * evalStep e.
  obtain ⟨e, hxe⟩ := (straight2_iff_alg q x).mp hqx
  -- hxe : x = q * evalStep e * evalStep e
  have htu2 : twoStepUnique q x := by rw [hxe]; exact twoStepUnique_of_step_sq q e
  obtain ⟨m2, _, _, huniq2⟩ := htu2
  have hym2 : y = m2 := huniq2 y hqy hyx
  have hqem2 : q * evalStep e = m2 :=
    huniq2 (q * evalStep e) ⟨e, rfl⟩ ⟨e, hxe⟩
  have hye : y = q * evalStep e := hym2.trans hqem2.symm
  -- Step 6: force e = invStep d.
  -- x = y * evalStep e   (from hxe + hye).
  have hxye : x = y * evalStep e := by
    rw [hxe, hye]
  -- x = y * evalStep (invStep d)   (from hxd + hyd via qInv_eq_u_step_sq).
  have hxyinvd : x = y * evalStep (invStep d) := by
    rw [hxd, hyd]; exact (qInv_eq_u_step_sq p d).symm
  -- evalStep e = evalStep (invStep d) by left-cancelling y.
  have hee : (evalStep e : X k 3) = evalStep (invStep d) :=
    left_cancel_X k 3 (x := y) (hxye.symm.trans hxyinvd)
  -- project + single-step torus injectivity.
  have hed : e = invStep d :=
    evalStep_proj_inj_n3 e (invStep d) (congrArg projT hee)
  -- Step 7: q = p * evalStep d * evalStep d * evalStep d.
  -- From hye + hed: y = q * evalStep (invStep d); combine with hyd.
  have hqinvd : q * evalStep (invStep d) = p * evalStep d * evalStep d := by
    rw [← hyd, hye, hed]
  have hq3 : q = p * evalStep d * evalStep d * evalStep d := by
    have hcancel : evalStep (invStep d) * evalStep d = (1 : X k 3) := by
      rw [evalStep_invStep, invX_mul]
    calc q
        = q * (1 : X k 3) := (mul_one_X k 3 q).symm
      _ = q * (evalStep (invStep d) * evalStep d) := by rw [hcancel]
      _ = (q * evalStep (invStep d)) * evalStep d := by
            rw [← mul_assoc_X k 3 q (evalStep (invStep d)) (evalStep d)]
      _ = (p * evalStep d * evalStep d) * evalStep d := by rw [hqinvd]
  -- Step 8: cube collapse.
  have hcube : p * evalStep d * evalStep d * evalStep d
      = p * zEpsPow k 3 (qSign (toSignedAxis d)) := by
    rw [mul_assoc_X k 3 p (evalStep d) (evalStep d),
        mul_assoc_X k 3 p (evalStep d * evalStep d) (evalStep d),
        evalStep_cube_eq_qSign_step d]
  rcases qSign_eq_neg_one_or_one_step d with hq | hq
  · left; rw [hq3, hcube, hq, zEpsPow_one]
  · right; rw [hq3, hcube, hq, zEpsPow_neg_one]

/-- **red3_iff_z** (n=3): the graph-local red3 predicate characterises the two central red
endpoints `p · Z` and `p · Z⁻¹`.  Forward is `red3_forward`; reverse dispatches to the explicit
constructions `red3_of_Z` / `red3_of_invX_Z`. -/
theorem red3_iff_z {k : Nat} [NeZero k] (p q : X k 3) :
    red3 p q ↔ q = p * Z k 3 ∨ q = p * invX k 3 (Z k 3) := by
  constructor
  · exact red3_forward
  · intro h
    rcases h with h | h
    · rw [h]
      exact red3_of_Z p
    · rw [h]
      exact red3_of_invX_Z p

end Extraspecial
