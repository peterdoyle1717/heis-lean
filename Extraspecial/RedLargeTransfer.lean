import Extraspecial.RedShapeCert

/-!
# Extraspecial.RedLargeTransfer — the `n ≥ 8` short-kernel transfer

Self-contained.  No Mathlib.  Core Lean 4 only.  STRUCTURAL in `n` and `k`
(no kernel enumeration; no compiled-evaluation tactic).

This packet replaces the infeasible length-8 enumeration certificate (the
`TODO(7c2b)` in `RedShapeCert.lean`) for the LARGE-`n` regime by a structural
"short word kernel transfer":

> if a black word `w` of length `≤ 8` evaluates in the integer cover `H k` to an
> element that reduces (mod `n`, `n` large) to the identity of `X k n`, then it
> already evaluates to the identity of `H k`.

The argument is a three-step potential bound:

* **Step 1** (`H.evalWord_a_natAbs_le`, `H.evalWord_c_natAbs_le`): each horizontal
  coordinate of `H.evalWord w` has absolute value `≤ w.length` (induction on `w`;
  every directed generator moves one horizontal coordinate by `±1`).
* **Step 2** (`horiz_zero_of_reduce_one`): if `reduce (H.evalWord w) = 1` and
  `n ≥ 9` (so `> 8 ≥ |coord|`), the divisibility `n ∣ coord` forces every
  horizontal coordinate of `H.evalWord w` to vanish.
* **Step 3** (`H.evalWord_z_natAbs_le`, then `short_kernel9_large`): the central
  coordinate is bounded by `w.length * w.length` (a non-sharp but unconditional
  potential bound); with the horizontal coordinates zero and `n` larger than that
  bound, `n ∣ z` forces `z = 0`, hence `H.evalWord w = 1`.

A sharper unconditional central bound (`H.evalWord_z_natAbs_le_16`) lowers the
threshold from `n ≥ 65` to `n ≥ 17`: tracking the per-word `a`-step and `c`-step
counts, the central coordinate satisfies `|z(w)| ≤ aCount w · cCount w`, and with
`aCount w + cCount w = w.length ≤ 8` the AM–GM-style bound `a · c ≤ 16` gives
`|z| ≤ 16`.  This yields `short_kernel17_large` (`n ≥ 17`).  The conditional
interface `short_kernel_large_of_central_bound` takes the central bound `|z| < n`
as a hypothesis, so any future sharper bound closes a smaller threshold with no
further work on Steps 1–2.
-/

namespace Extraspecial

/-! ## Step 1 — per-coordinate horizontal `L¹` bounds (induction on the word) -/

/-- The `a`-coordinate moved by a single directed generator is `0` or `±1`, so its
absolute value is `≤ 1`.  (`Ap i`/`Am i` move `a_i` by `±1`; `Cp i`/`Cm i` leave
`a` fixed at `0`.) -/
theorem H.evalStep_a_natAbs_le {k} (s : Step k) (j : Fin k) :
    ((H.evalStep s).a j).natAbs ≤ 1 := by
  cases s with
  | Ap i =>
    show (singleI i 1 j).natAbs ≤ 1
    unfold singleI; by_cases h : j = i <;> simp [h]
  | Am i =>
    show ((H.inv (H.A i)).a j).natAbs ≤ 1
    rw [H.inv_A]
    show (- singleI i 1 j).natAbs ≤ 1
    rw [Int.natAbs_neg]
    unfold singleI; by_cases h : j = i <;> simp [h]
  | Cp i =>
    show ((0 : Int)).natAbs ≤ 1; simp
  | Cm i =>
    show ((H.inv (H.C i)).a j).natAbs ≤ 1
    rw [H.inv_C]; show ((0 : Int)).natAbs ≤ 1; simp

/-- The `c`-coordinate moved by a single directed generator is `0` or `±1`. -/
theorem H.evalStep_c_natAbs_le {k} (s : Step k) (j : Fin k) :
    ((H.evalStep s).c j).natAbs ≤ 1 := by
  cases s with
  | Ap i => show ((0 : Int)).natAbs ≤ 1; simp
  | Am i =>
    show ((H.inv (H.A i)).c j).natAbs ≤ 1
    rw [H.inv_A]; show ((0 : Int)).natAbs ≤ 1; simp
  | Cp i =>
    show (singleI i 1 j).natAbs ≤ 1
    unfold singleI; by_cases h : j = i <;> simp [h]
  | Cm i =>
    show ((H.inv (H.C i)).c j).natAbs ≤ 1
    rw [H.inv_C]
    show (- singleI i 1 j).natAbs ≤ 1
    rw [Int.natAbs_neg]
    unfold singleI; by_cases h : j = i <;> simp [h]

/-- **Step 1 (a).**  Each `a`-coordinate of `H.evalWord w` has absolute value
`≤ w.length`.  Induction on `w`: at `s :: ss`, `(H.evalStep s * g).a j =
(H.evalStep s).a j + g.a j` with `|(H.evalStep s).a j| ≤ 1`
(`H.evalStep_a_natAbs_le`) and `|g.a j| ≤ ss.length` (IH); the triangle inequality
`Int.natAbs_add_le` closes it. -/
theorem H.evalWord_a_natAbs_le {k} (w : Word k) (j : Fin k) :
    ((H.evalWord w).a j).natAbs ≤ w.length := by
  induction w with
  | nil => show ((0 : Int)).natAbs ≤ 0; simp
  | cons s ss ih =>
    show ((H.evalStep s * H.evalWord ss).a j).natAbs ≤ (s :: ss).length
    have hstep : (H.evalStep s * H.evalWord ss).a j
        = (H.evalStep s).a j + (H.evalWord ss).a j := rfl
    rw [hstep, List.length_cons]
    calc ((H.evalStep s).a j + (H.evalWord ss).a j).natAbs
        ≤ ((H.evalStep s).a j).natAbs + ((H.evalWord ss).a j).natAbs :=
          Int.natAbs_add_le _ _
      _ ≤ 1 + ss.length := Nat.add_le_add (H.evalStep_a_natAbs_le s j) ih
      _ = ss.length + 1 := by omega

/-- **Step 1 (c).**  Each `c`-coordinate of `H.evalWord w` has absolute value
`≤ w.length`. -/
theorem H.evalWord_c_natAbs_le {k} (w : Word k) (j : Fin k) :
    ((H.evalWord w).c j).natAbs ≤ w.length := by
  induction w with
  | nil => show ((0 : Int)).natAbs ≤ 0; simp
  | cons s ss ih =>
    show ((H.evalStep s * H.evalWord ss).c j).natAbs ≤ (s :: ss).length
    have hstep : (H.evalStep s * H.evalWord ss).c j
        = (H.evalStep s).c j + (H.evalWord ss).c j := rfl
    rw [hstep, List.length_cons]
    calc ((H.evalStep s).c j + (H.evalWord ss).c j).natAbs
        ≤ ((H.evalStep s).c j).natAbs + ((H.evalWord ss).c j).natAbs :=
          Int.natAbs_add_le _ _
      _ ≤ 1 + ss.length := Nat.add_le_add (H.evalStep_c_natAbs_le s j) ih
      _ = ss.length + 1 := by omega

/-! ## Step 2 — `reduce = 1` forces the horizontal coordinates to vanish (`n ≥ 9`)

The key arithmetic facts:

* `intToFin_eq_zero_dvd`: `intToFin n m = 0` means `(m.emod n).toNat = 0`, i.e.
  `m.emod n = 0` (it is nonnegative), i.e. `n ∣ m` (`Int.dvd_of_emod_eq_zero`).
* core `Int.eq_zero_of_dvd_of_natAbs_lt_natAbs : d ∣ m → m.natAbs < d.natAbs →
  m = 0`; with `d = (n : Int)`, `(n:Int).natAbs = n` (`Int.natAbs_natCast`), so
  `n ∣ m` together with `m.natAbs < n` forces `m = 0`.

For `n ≥ 9` and `w.length ≤ 8`, Step 1 gives `m.natAbs ≤ 8 < 9 ≤ n`, closing it. -/

/-- `intToFin n m = 0 ⟹ (n : Int) ∣ m`.  `intToFin n m = 0` unfolds to
`(m.emod n).toNat = 0`; `m.emod n ≥ 0` (for `n ≠ 0`), so `m.emod n = 0`, hence
`n ∣ m` by `Int.dvd_of_emod_eq_zero`. -/
theorem intToFin_eq_zero_dvd (n : Nat) [NeZero n] {m : Int}
    (h : intToFin n m = (0 : Fin n)) : (n : Int) ∣ m := by
  have hv : (intToFin n m).val = (0 : Fin n).val := by rw [h]
  rw [intToFin_val] at hv
  have h0 : (0 : Fin n).val = 0 := rfl
  rw [h0] at hv
  have hne : (n : Int) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hnn : 0 ≤ m.emod n := Int.emod_nonneg m hne
  have hmod : m.emod n = 0 := by
    have := Int.toNat_of_nonneg hnn
    rw [hv] at this; simpa using this.symm
  exact Int.dvd_of_emod_eq_zero hmod

/-- `(n : Int) ∣ m` with `m.natAbs ≤ 8` and `9 ≤ n` forces `m = 0`
(`Int.eq_zero_of_dvd_of_natAbs_lt_natAbs`, since `8 < 9 ≤ n = (n:Int).natAbs`). -/
theorem eq_zero_of_dvd_of_natAbs_le8 {n : Nat} {m : Int}
    (hn : 9 ≤ n) (hd : (n : Int) ∣ m) (hb : m.natAbs ≤ 8) : m = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]; omega

/-- **Step 2.**  If `reduce (H.evalWord w) = 1`, `9 ≤ n`, and `w.length ≤ 8`, then
every horizontal coordinate of `H.evalWord w` vanishes.  From `h`, the `i`-th
`a`/`c` coordinate of `reduce` is `intToFin n ((H.evalWord w).a i) = 0`, so `n`
divides that coordinate (`intToFin_eq_zero_dvd`); Step 1 bounds it by
`w.length ≤ 8 < 9 ≤ n`, forcing it to `0` (`eq_zero_of_dvd_of_natAbs_le8`). -/
theorem horiz_zero_of_reduce_one (k n : Nat) [NeZero n] (hn : 9 ≤ n) {w : Word k}
    (hw : w.length ≤ 8) (h : reduce k n (H.evalWord w) = 1) (i : Fin k) :
    (H.evalWord w).a i = 0 ∧ (H.evalWord w).c i = 0 := by
  -- Project the hypothesis `reduce … = 1` coordinatewise.
  have ha0 : intToFin n ((H.evalWord w).a i) = (0 : Fin n) := by
    have := congrArg (fun x : X k n => x.a i) h
    simpa using this
  have hc0 : intToFin n ((H.evalWord w).c i) = (0 : Fin n) := by
    have := congrArg (fun x : X k n => x.c i) h
    simpa using this
  refine ⟨?_, ?_⟩
  · exact eq_zero_of_dvd_of_natAbs_le8 hn (intToFin_eq_zero_dvd n ha0)
      (Nat.le_trans (H.evalWord_a_natAbs_le w i) hw)
  · exact eq_zero_of_dvd_of_natAbs_le8 hn (intToFin_eq_zero_dvd n hc0)
      (Nat.le_trans (H.evalWord_c_natAbs_le w i) hw)

/-! ## Step 3 — central potential bound and the large-`n` assembly

The central coordinate of `H.evalWord (s :: ss)` is
`(H.evalStep s).z + (H.evalWord ss).z + Σ_i (H.evalStep s).a i · (H.evalWord ss).c i`.
Every generator has `(H.evalStep s).z = 0`, and its cross term `Σ_i …` is either
`0` (a `c`-generator: `(H.evalStep s).a = 0`) or `± (H.evalWord ss).c i` (an
`a`-generator in block `i`).  So per step the central coordinate moves by at most
the suffix `c`-coordinate bound `≤ ss.length` (Step 1).  Summing the geometric-like
recursion `|z(s::ss)| ≤ |z(ss)| + ss.length` gives the (non-sharp) quadratic bound
`|z(w)| ≤ w.length · w.length`. -/

/-- `Σ_j singleI i v j · f j = v · f i` (a single-supported left factor collapses
the sum to its one nonzero index).  Via `updateFin`/`sumFinInt_updateFin`. -/
theorem sumFinInt_singleI_mul {k} (i : Fin k) (v : Int) (f : Fin k → Int) :
    sumFinInt k (fun j => singleI i v j * f j) = v * f i := by
  have hupd : (fun j => singleI i v j * f j)
      = updateFin (fun _ => (0:Int)) i (v * f i) := by
    funext j
    show (if j = i then v else 0) * f j
        = (if j = i then v * f i else (fun _ => (0:Int)) j)
    by_cases h : j = i
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h, Int.zero_mul]
  rw [hupd, sumFinInt_updateFin, sumFinInt_zero]
  show (0:Int) - 0 + v * f i = v * f i
  rw [Int.sub_zero, Int.zero_add]

/-- The central cross-term contributed by one generator against a suffix value `g`
is bounded in absolute value by every per-coordinate bound on `g.c`: it is `0` (for
a `c`-generator) or `± g.c i` (for the `a`-generator in block `i`).  Stated with the
suffix as a length-`L` word so the bound is `L`. -/
theorem H.evalStep_cross_natAbs_le {k} (s : Step k) (ss : Word k) :
    (sumFinInt k (fun i => (H.evalStep s).a i * (H.evalWord ss).c i)).natAbs
      ≤ ss.length := by
  cases s with
  | Ap i =>
    -- (Ap i).a = singleI i 1, so the cross term is `1 * (g.c i) = g.c i`.
    have he : (sumFinInt k (fun j => (H.evalStep (Step.Ap i)).a j * (H.evalWord ss).c j))
        = (H.evalWord ss).c i := by
      show sumFinInt k (fun j => singleI i 1 j * (H.evalWord ss).c j) = (H.evalWord ss).c i
      rw [sumFinInt_singleI_mul]; rw [Int.one_mul]
    rw [he]; exact H.evalWord_c_natAbs_le ss i
  | Am i =>
    -- (Am i).a = - singleI i 1, so the cross term is `(-1) * (g.c i) = - g.c i`.
    have he : (sumFinInt k (fun j => (H.evalStep (Step.Am i)).a j * (H.evalWord ss).c j))
        = - (H.evalWord ss).c i := by
      show sumFinInt k (fun j => (H.inv (H.A i)).a j * (H.evalWord ss).c j) = - (H.evalWord ss).c i
      have haeq : (fun j => (H.inv (H.A i)).a j * (H.evalWord ss).c j)
          = (fun j => singleI i (-1) j * (H.evalWord ss).c j) := by
        funext j; rw [H.inv_A]
        show (- singleI i 1 j) * (H.evalWord ss).c j = singleI i (-1) j * (H.evalWord ss).c j
        unfold singleI; by_cases h : j = i
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, Int.neg_zero]
      rw [haeq, sumFinInt_singleI_mul]
      show (-1 : Int) * (H.evalWord ss).c i = - (H.evalWord ss).c i
      rw [Int.neg_one_mul]
    rw [he, Int.natAbs_neg]; exact H.evalWord_c_natAbs_le ss i
  | Cp i =>
    -- (Cp i).a = 0, so the cross term is 0.
    have he : (sumFinInt k (fun j => (H.evalStep (Step.Cp i)).a j * (H.evalWord ss).c j)) = 0 := by
      apply sumFinInt_eq_zero; intro j
      show (0 : Int) * (H.evalWord ss).c j = 0; rw [Int.zero_mul]
    rw [he]; exact Nat.zero_le _
  | Cm i =>
    have he : (sumFinInt k (fun j => (H.evalStep (Step.Cm i)).a j * (H.evalWord ss).c j)) = 0 := by
      apply sumFinInt_eq_zero; intro j
      show (H.inv (H.C i)).a j * (H.evalWord ss).c j = 0
      rw [H.inv_C]; show (0 : Int) * (H.evalWord ss).c j = 0; rw [Int.zero_mul]
    rw [he]; exact Nat.zero_le _

/-- **Step 3 (central bound).**  The central coordinate of `H.evalWord w` has
absolute value `≤ w.length · w.length`.  Induction on `w`: at `s :: ss`,
`z(s::ss) = 0 + z(ss) + cross`, with `|cross| ≤ ss.length`
(`H.evalStep_cross_natAbs_le`) and `|z(ss)| ≤ ss.length²` (IH), so
`|z(s::ss)| ≤ ss.length² + ss.length ≤ (ss.length+1)²`.

This bound is NOT sharp (the sharp discrete-Heisenberg isoperimetric bound for a
horizontally-closed length-`8` word is `|z| ≤ 4`); it is the unconditional bound
that this packet proves, and it yields the kernel transfer for `n ≥ 65`. -/
theorem H.evalWord_z_natAbs_le {k} (w : Word k) :
    ((H.evalWord w).z).natAbs ≤ w.length * w.length := by
  induction w with
  | nil => show ((0 : Int)).natAbs ≤ 0 * 0; simp
  | cons s ss ih =>
    show ((H.evalStep s * H.evalWord ss).z).natAbs ≤ (s :: ss).length * (s :: ss).length
    have hz : (H.evalStep s * H.evalWord ss).z
        = (H.evalStep s).z + (H.evalWord ss).z
          + sumFinInt k (fun i => (H.evalStep s).a i * (H.evalWord ss).c i) := rfl
    have hsz : (H.evalStep s).z = 0 := by
      cases s with
      | Ap i => rfl
      | Am i => show (H.inv (H.A i)).z = 0; rw [H.inv_A]
      | Cp i => rfl
      | Cm i => show (H.inv (H.C i)).z = 0; rw [H.inv_C]
    rw [hz, hsz, Int.zero_add, List.length_cons]
    -- `|z(ss) + cross| ≤ |z(ss)| + |cross| ≤ ss.length² + ss.length ≤ (ss.length+1)²`.
    have htri : ((H.evalWord ss).z
          + sumFinInt k (fun i => (H.evalStep s).a i * (H.evalWord ss).c i)).natAbs
        ≤ ((H.evalWord ss).z).natAbs
          + (sumFinInt k (fun i => (H.evalStep s).a i * (H.evalWord ss).c i)).natAbs :=
      Int.natAbs_add_le _ _
    have hcross := H.evalStep_cross_natAbs_le s ss
    have hbound : ((H.evalWord ss).z).natAbs
          + (sumFinInt k (fun i => (H.evalStep s).a i * (H.evalWord ss).c i)).natAbs
        ≤ ss.length * ss.length + ss.length := Nat.add_le_add ih hcross
    have hfin : ss.length * ss.length + ss.length ≤ (ss.length + 1) * (ss.length + 1) := by
      have hexp : (ss.length + 1) * (ss.length + 1)
          = ss.length * ss.length + 2 * ss.length + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    exact Nat.le_trans htri (Nat.le_trans hbound hfin)

/-! ### Step 3′ — the sharper central bound `|z| ≤ 16`

The non-sharp `|z| ≤ length²` bound above pays `length` per step regardless of the
step type.  The cross term is only nonzero for an `a`-step (`Ap/Am`), and even then
it is bounded by the suffix `c`-coordinate, whose absolute value never exceeds the
number of `c`-steps.  Tracking the two counts separately gives the area bound
`|z(w)| ≤ aCount w · cCount w`; with `aCount w + cCount w = w.length ≤ 8`, the
elementary inequality `a · c ≤ 16` (from `4·a·c ≤ (a+c)² ≤ 64`, here proved by a
bounded case split) yields `|z| ≤ 16`. -/

/-- Number of `a`-steps (`Ap`/`Am`) in a word. -/
def aCount {k} : Word k → Nat
  | [] => 0
  | (Step.Ap _) :: ss => aCount ss + 1
  | (Step.Am _) :: ss => aCount ss + 1
  | (Step.Cp _) :: ss => aCount ss
  | (Step.Cm _) :: ss => aCount ss

/-- Number of `c`-steps (`Cp`/`Cm`) in a word. -/
def cCount {k} : Word k → Nat
  | [] => 0
  | (Step.Ap _) :: ss => cCount ss
  | (Step.Am _) :: ss => cCount ss
  | (Step.Cp _) :: ss => cCount ss + 1
  | (Step.Cm _) :: ss => cCount ss + 1

/-- Each step is exactly one of the four constructors, so `aCount + cCount` counts
every step: `aCount w + cCount w = w.length`. -/
theorem aCount_add_cCount {k} (w : Word k) : aCount w + cCount w = w.length := by
  induction w with
  | nil => rfl
  | cons s ss ih =>
    rw [List.length_cons]
    cases s with
    | Ap i => show (aCount ss + 1) + cCount ss = ss.length + 1; omega
    | Am i => show (aCount ss + 1) + cCount ss = ss.length + 1; omega
    | Cp i => show aCount ss + (cCount ss + 1) = ss.length + 1; omega
    | Cm i => show aCount ss + (cCount ss + 1) = ss.length + 1; omega

/-- **Sharpened Step 1 (c).**  Each `c`-coordinate of `H.evalWord w` is bounded in
absolute value by the number of `c`-steps, `cCount w` (not just `w.length`).  An
`a`-step contributes `0` to `c` and does not increment `cCount`; a `c`-step
contributes `±1` and increments `cCount`. -/
theorem H.evalWord_c_natAbs_le_cCount {k} (w : Word k) (j : Fin k) :
    ((H.evalWord w).c j).natAbs ≤ cCount w := by
  induction w with
  | nil => show ((0 : Int)).natAbs ≤ 0; simp
  | cons s ss ih =>
    show ((H.evalStep s * H.evalWord ss).c j).natAbs ≤ cCount (s :: ss)
    have hstep : (H.evalStep s * H.evalWord ss).c j
        = (H.evalStep s).c j + (H.evalWord ss).c j := rfl
    rw [hstep]
    cases s with
    | Ap i =>
      -- (Ap i).c = 0, cCount unchanged.
      have h0 : (H.evalStep (Step.Ap i)).c j = 0 := rfl
      rw [h0, Int.zero_add]
      exact ih
    | Am i =>
      have h0 : (H.evalStep (Step.Am i)).c j = 0 := by
        show (H.inv (H.A i)).c j = 0; rw [H.inv_A]
      rw [h0, Int.zero_add]
      exact ih
    | Cp i =>
      -- (Cp i).c = singleI i 1, cCount increments.
      show ((H.evalStep (Step.Cp i)).c j + (H.evalWord ss).c j).natAbs ≤ cCount ss + 1
      calc ((H.evalStep (Step.Cp i)).c j + (H.evalWord ss).c j).natAbs
          ≤ ((H.evalStep (Step.Cp i)).c j).natAbs + ((H.evalWord ss).c j).natAbs :=
            Int.natAbs_add_le _ _
        _ ≤ 1 + cCount ss := Nat.add_le_add (H.evalStep_c_natAbs_le (Step.Cp i) j) ih
        _ = cCount ss + 1 := by omega
    | Cm i =>
      show ((H.evalStep (Step.Cm i)).c j + (H.evalWord ss).c j).natAbs ≤ cCount ss + 1
      calc ((H.evalStep (Step.Cm i)).c j + (H.evalWord ss).c j).natAbs
          ≤ ((H.evalStep (Step.Cm i)).c j).natAbs + ((H.evalWord ss).c j).natAbs :=
            Int.natAbs_add_le _ _
        _ ≤ 1 + cCount ss := Nat.add_le_add (H.evalStep_c_natAbs_le (Step.Cm i) j) ih
        _ = cCount ss + 1 := by omega

/-- **Sharpened cross-term bound.**  The central cross-term of one step `s` against a
suffix `ss` is bounded by `cCount ss`: it is `0` for a `c`-step (`(H.evalStep s).a =
0`) and `± (H.evalWord ss).c i` for the `a`-step in block `i`, bounded by
`H.evalWord_c_natAbs_le_cCount`. -/
theorem H.evalStep_cross_natAbs_le_cCount {k} (s : Step k) (ss : Word k) :
    (sumFinInt k (fun i => (H.evalStep s).a i * (H.evalWord ss).c i)).natAbs
      ≤ cCount ss := by
  cases s with
  | Ap i =>
    have he : (sumFinInt k (fun j => (H.evalStep (Step.Ap i)).a j * (H.evalWord ss).c j))
        = (H.evalWord ss).c i := by
      show sumFinInt k (fun j => singleI i 1 j * (H.evalWord ss).c j) = (H.evalWord ss).c i
      rw [sumFinInt_singleI_mul]; rw [Int.one_mul]
    rw [he]; exact H.evalWord_c_natAbs_le_cCount ss i
  | Am i =>
    have he : (sumFinInt k (fun j => (H.evalStep (Step.Am i)).a j * (H.evalWord ss).c j))
        = - (H.evalWord ss).c i := by
      show sumFinInt k (fun j => (H.inv (H.A i)).a j * (H.evalWord ss).c j) = - (H.evalWord ss).c i
      have haeq : (fun j => (H.inv (H.A i)).a j * (H.evalWord ss).c j)
          = (fun j => singleI i (-1) j * (H.evalWord ss).c j) := by
        funext j; rw [H.inv_A]
        show (- singleI i 1 j) * (H.evalWord ss).c j = singleI i (-1) j * (H.evalWord ss).c j
        unfold singleI; by_cases h : j = i
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, Int.neg_zero]
      rw [haeq, sumFinInt_singleI_mul]
      show (-1 : Int) * (H.evalWord ss).c i = - (H.evalWord ss).c i
      rw [Int.neg_one_mul]
    rw [he, Int.natAbs_neg]; exact H.evalWord_c_natAbs_le_cCount ss i
  | Cp i =>
    have he : (sumFinInt k (fun j => (H.evalStep (Step.Cp i)).a j * (H.evalWord ss).c j)) = 0 := by
      apply sumFinInt_eq_zero; intro j
      show (0 : Int) * (H.evalWord ss).c j = 0; rw [Int.zero_mul]
    rw [he]; exact Nat.zero_le _
  | Cm i =>
    have he : (sumFinInt k (fun j => (H.evalStep (Step.Cm i)).a j * (H.evalWord ss).c j)) = 0 := by
      apply sumFinInt_eq_zero; intro j
      show (H.inv (H.C i)).a j * (H.evalWord ss).c j = 0
      rw [H.inv_C]; show (0 : Int) * (H.evalWord ss).c j = 0; rw [Int.zero_mul]
    rw [he]; exact Nat.zero_le _

/-- **The area bound.**  The central coordinate of `H.evalWord w` has absolute value
`≤ aCount w · cCount w`.  Induction on `w`: at `s :: ss`,
`z(s::ss) = z(ss) + cross`.

* For a `c`-step (`Cp/Cm`): `cross = 0`, `aCount(s::ss) = aCount ss`, `cCount(s::ss)
  = cCount ss + 1`, so `|z(s::ss)| = |z(ss)| ≤ aCount ss · cCount ss ≤ aCount ss ·
  (cCount ss + 1)`.
* For an `a`-step (`Ap/Am`): `|cross| ≤ cCount ss`, `aCount(s::ss) = aCount ss + 1`,
  `cCount(s::ss) = cCount ss`, so `|z(s::ss)| ≤ aCount ss · cCount ss + cCount ss =
  (aCount ss + 1) · cCount ss` (exact). -/
theorem H.evalWord_z_natAbs_le_aCount_mul_cCount {k} (w : Word k) :
    ((H.evalWord w).z).natAbs ≤ aCount w * cCount w := by
  induction w with
  | nil => show ((0 : Int)).natAbs ≤ 0 * 0; simp
  | cons s ss ih =>
    show ((H.evalStep s * H.evalWord ss).z).natAbs ≤ aCount (s :: ss) * cCount (s :: ss)
    have hz : (H.evalStep s * H.evalWord ss).z
        = (H.evalStep s).z + (H.evalWord ss).z
          + sumFinInt k (fun i => (H.evalStep s).a i * (H.evalWord ss).c i) := rfl
    have hsz : (H.evalStep s).z = 0 := by
      cases s with
      | Ap i => rfl
      | Am i => show (H.inv (H.A i)).z = 0; rw [H.inv_A]
      | Cp i => rfl
      | Cm i => show (H.inv (H.C i)).z = 0; rw [H.inv_C]
    rw [hz, hsz, Int.zero_add]
    -- Triangle inequality and the sharpened cross bound, stated generically in `s`.
    have htri : ((H.evalWord ss).z
          + sumFinInt k (fun i => (H.evalStep s).a i * (H.evalWord ss).c i)).natAbs
        ≤ ((H.evalWord ss).z).natAbs
          + (sumFinInt k (fun i => (H.evalStep s).a i * (H.evalWord ss).c i)).natAbs :=
      Int.natAbs_add_le _ _
    have hcross := H.evalStep_cross_natAbs_le_cCount s ss
    -- |z(s::ss)| ≤ |z(ss)| + |cross| ≤ aCount ss · cCount ss + cCount ss.
    have hbound : ((H.evalWord ss).z
          + sumFinInt k (fun i => (H.evalStep s).a i * (H.evalWord ss).c i)).natAbs
        ≤ aCount ss * cCount ss + cCount ss :=
      Nat.le_trans htri (Nat.add_le_add ih hcross)
    cases s with
    | Ap i =>
      -- aCount increments, cCount unchanged; bound is exact.
      show _ ≤ (aCount ss + 1) * cCount ss
      have hfin : aCount ss * cCount ss + cCount ss = (aCount ss + 1) * cCount ss := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← hfin]; exact hbound
    | Am i =>
      show _ ≤ (aCount ss + 1) * cCount ss
      have hfin : aCount ss * cCount ss + cCount ss = (aCount ss + 1) * cCount ss := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← hfin]; exact hbound
    | Cp i =>
      -- cCount increments; the spurious `+ cCount ss` is absorbed: `aCount·cCount +
      -- cCount = aCount·cCount + cCount ≤ aCount·(cCount+1) + cCount`? No — instead use
      -- that the cross term is 0 here (sumFinInt = 0), so `|z(s::ss)| = |z(ss)|`.
      show _ ≤ aCount ss * (cCount ss + 1)
      have he : (sumFinInt k (fun j => (H.evalStep (Step.Cp i)).a j * (H.evalWord ss).c j)) = 0 := by
        apply sumFinInt_eq_zero; intro j
        show (0 : Int) * (H.evalWord ss).c j = 0; rw [Int.zero_mul]
      rw [he, Int.add_zero]
      have hle : aCount ss * cCount ss ≤ aCount ss * (cCount ss + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact Nat.le_trans ih hle
    | Cm i =>
      show _ ≤ aCount ss * (cCount ss + 1)
      have he : (sumFinInt k (fun j => (H.evalStep (Step.Cm i)).a j * (H.evalWord ss).c j)) = 0 := by
        apply sumFinInt_eq_zero; intro j
        show (H.inv (H.C i)).a j * (H.evalWord ss).c j = 0
        rw [H.inv_C]; show (0 : Int) * (H.evalWord ss).c j = 0; rw [Int.zero_mul]
      rw [he, Int.add_zero]
      have hle : aCount ss * cCount ss ≤ aCount ss * (cCount ss + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact Nat.le_trans ih hle

/-- Elementary AM–GM-style Nat bound: `a + c ≤ 8 ⟹ a · c ≤ 16`.  Proved by a bounded
case split on `a ∈ {0,…,8}`: once `a` is a literal, `a · c ≤ 16` (with `c ≤ 8 - a`)
is linear and closes by `omega`. -/
theorem mul_le_16_of_add_le_8 (a c : Nat) (h : a + c ≤ 8) : a * c ≤ 16 := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | a
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · -- a ≥ 9 contradicts a + c ≤ 8.
    omega

/-- **The sharper central bound `|z| ≤ 16`.**  Unconditional (no closedness needed):
combining the area bound `|z(w)| ≤ aCount w · cCount w`
(`H.evalWord_z_natAbs_le_aCount_mul_cCount`) with `aCount w + cCount w = w.length ≤ 8`
(`aCount_add_cCount`) and the elementary `a · c ≤ 16` (`mul_le_16_of_add_le_8`). -/
theorem H.evalWord_z_natAbs_le_16 {k : Nat} (w : Word k) (hw : w.length ≤ 8) :
    (H.evalWord w).z.natAbs ≤ 16 := by
  have harea := H.evalWord_z_natAbs_le_aCount_mul_cCount w
  have hsum : aCount w + cCount w ≤ 8 := by
    rw [aCount_add_cCount]; exact hw
  exact Nat.le_trans harea (mul_le_16_of_add_le_8 (aCount w) (cCount w) hsum)

/-! ### Assembly: the kernel transfer for `n ≥ 65` (and the conditional `n ≥ 8`) -/

/-- If every horizontal coordinate of an `H k` element vanishes and its central
coordinate vanishes, the element is the identity (`H.ext` against `H.one`). -/
theorem H.eq_one_of_coords_zero {k} {x : H k}
    (ha : ∀ i, x.a i = 0) (hc : ∀ i, x.c i = 0) (hz : x.z = 0) : x = 1 := by
  apply H.ext
  · funext i; rw [ha i]; rfl
  · funext i; rw [hc i]; rfl
  · rw [hz]; rfl

/-- The central coordinate of `reduce (H.evalWord w)`, once all horizontal
coordinates of `H.evalWord w` vanish, is `intToFin n ((H.evalWord w).z)`: the carry
sums `Σ (a_i).ediv n` and `Σ (c_i).ediv n` both vanish (each summand is `0.ediv n =
0`). -/
theorem reduce_z_of_horiz_zero (k n : Nat) [NeZero n] {w : Word k}
    (hzero : ∀ i, (H.evalWord w).a i = 0 ∧ (H.evalWord w).c i = 0) :
    (reduce k n (H.evalWord w)).z = intToFin n ((H.evalWord w).z) := by
  show intToFin n ((H.evalWord w).z
      + sumFinInt k (fun i => ((H.evalWord w).a i).ediv n)
      - sumFinInt k (fun i => ((H.evalWord w).c i).ediv n))
    = intToFin n ((H.evalWord w).z)
  have hA : sumFinInt k (fun i => ((H.evalWord w).a i).ediv (n : Int)) = 0 := by
    apply sumFinInt_eq_zero; intro i; rw [(hzero i).1]; exact Int.zero_ediv _
  have hC : sumFinInt k (fun i => ((H.evalWord w).c i).ediv (n : Int)) = 0 := by
    apply sumFinInt_eq_zero; intro i; rw [(hzero i).2]; exact Int.zero_ediv _
  rw [hA, hC]
  congr 1; omega

/-- **The kernel transfer (large `n`).**  If `w.length ≤ 8`, `n ≥ 65`, and
`reduce (H.evalWord w) = 1`, then `H.evalWord w = 1`.

`n ≥ 65` so that the unconditional central bound `|z| ≤ w.length² ≤ 64 < 65 ≤ n`
(`H.evalWord_z_natAbs_le`) lets `n ∣ z` force `z = 0`.  Step 2
(`horiz_zero_of_reduce_one`, which needs only `n ≥ 9`) kills the horizontal
coordinates, then `reduce_z_of_horiz_zero` + `intToFin_eq_zero_dvd` give `n ∣ z`. -/
theorem short_kernel65_large (k n : Nat) [NeZero n] (hn : 65 ≤ n) {w : Word k}
    (hw : w.length ≤ 8) (h : reduce k n (H.evalWord w) = 1) : H.evalWord w = 1 := by
  have hn9 : 9 ≤ n := by omega
  have hzero := fun i => horiz_zero_of_reduce_one k n hn9 hw h i
  -- central: reduce's z-coordinate is `intToFin n (z)`, and `= 0` from `h`.
  have hzc : intToFin n ((H.evalWord w).z) = (0 : Fin n) := by
    rw [← reduce_z_of_horiz_zero k n hzero]
    have := congrArg (fun x : X k n => x.z) h
    simpa using this
  have hdvd : (n : Int) ∣ (H.evalWord w).z := intToFin_eq_zero_dvd n hzc
  -- `|z| ≤ w.length² ≤ 64 < 65 ≤ n` ⟹ `z = 0`.
  have hzbound : ((H.evalWord w).z).natAbs ≤ 64 := by
    have h1 := H.evalWord_z_natAbs_le w
    have h2 : w.length * w.length ≤ 64 := Nat.mul_le_mul hw hw
    exact Nat.le_trans h1 h2
  have hz0 : (H.evalWord w).z = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    rw [Int.natAbs_natCast]; omega
  exact H.eq_one_of_coords_zero (fun i => (hzero i).1) (fun i => (hzero i).2) hz0

/-- **Conditional kernel transfer.**  Same as `short_kernel65_large` but with the
central bound supplied as a hypothesis `hzb : |z| ≤ n - 1` (equivalently `< n`),
so it applies for any `n ≥ 9` once the central coordinate is known small.  This is
the clean interface for the sharp isoperimetric bound: prove
`((H.evalWord w).z).natAbs ≤ n - 1` for `w.length ≤ 8` (e.g. via `|z| ≤ 4 ≤ n - 1`
when `n ≥ 8`) and the kernel transfer follows. -/
theorem short_kernel_large_of_central_bound (k n : Nat) [NeZero n] (hn : 9 ≤ n)
    {w : Word k} (hw : w.length ≤ 8) (h : reduce k n (H.evalWord w) = 1)
    (hzb : ((H.evalWord w).z).natAbs < n) : H.evalWord w = 1 := by
  have hzero := fun i => horiz_zero_of_reduce_one k n hn hw h i
  have hzc : intToFin n ((H.evalWord w).z) = (0 : Fin n) := by
    rw [← reduce_z_of_horiz_zero k n hzero]
    have := congrArg (fun x : X k n => x.z) h
    simpa using this
  have hdvd : (n : Int) ∣ (H.evalWord w).z := intToFin_eq_zero_dvd n hzc
  have hz0 : (H.evalWord w).z = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    rw [Int.natAbs_natCast]; exact hzb
  exact H.eq_one_of_coords_zero (fun i => (hzero i).1) (fun i => (hzero i).2) hz0

/-- **The kernel transfer (`n ≥ 17`).**  If `w.length ≤ 8`, `n ≥ 17`, and
`reduce (H.evalWord w) = 1`, then `H.evalWord w = 1`.  Sharper than
`short_kernel65_large`: the area bound `|z| ≤ 16 < 17 ≤ n`
(`H.evalWord_z_natAbs_le_16`) feeds the conditional transfer
`short_kernel_large_of_central_bound` (which also kills the horizontal coordinates,
needing only `9 ≤ n ≤ 17`). -/
theorem short_kernel17_large (k n : Nat) [NeZero n] (hn : 17 ≤ n) {w : Word k}
    (hw : w.length ≤ 8) (h : reduce k n (H.evalWord w) = 1) : H.evalWord w = 1 := by
  have hzb : ((H.evalWord w).z).natAbs < n := by
    have := H.evalWord_z_natAbs_le_16 w hw
    omega
  exact short_kernel_large_of_central_bound k n (by omega : 9 ≤ n) hw h hzb

/-! ## Inverse-word machinery and the large-cover equality lift

For the half-transitivity argument we want to read the kernel lemma in its
equality form: under the large-`n` regime, two short black words whose finite
evaluations in `X k n` agree already agree in the cover `H k`.  The standard
trick is to apply the kernel statement (`short_kernel17_large`) to the
*combined* word `u ++ invWord v`, where `invWord` is the formal inverse word
obtained by reversing and pointwise inverting `u`'s steps.

What this needs from the cover (in addition to the lemmas already in scope):
the double-inverse identity `H.inv (H.inv x) = x` and the anti-multiplicative
law `H.inv (a * b) = H.inv b * H.inv a` (both by `H.ext` and direct `Int`
arithmetic on the central coordinate, mirroring the existing
`H.inv_mul_self`/`H.mul_inv_self` proofs).  Together with the cover-side
inverse `reduce_inv` (already in `CoverWords.lean`) and the finite-side
inverse `invX`, the combined word's reduction is `1` exactly when `evalWord u
= evalWord v` in `X k n`.  The final cancellation `a * H.inv b = 1 ⇒ a = b`
is one application of `H.mul_assoc` + `H.inv_mul_self` + `H.mul_one`. -/

/-! ### Cover-side inverse helpers (`H.inv_inv`, `H.inv_mul`) -/

/-- The cover inverse is involutive: `H.inv (H.inv x) = x`.  Horizontal
coordinates negate twice (`- (- v) = v`); the central coordinate of the inner
inverse is `- x.z + Σ x.aᵢ · x.cᵢ`, so the outer inverse's central coordinate
is `- (- x.z + Σ x.aᵢ · x.cᵢ) + Σ (- x.aᵢ) · (- x.cᵢ) = x.z - Σ + Σ = x.z`. -/
theorem H.inv_inv {k : Nat} (x : H k) : H.inv (H.inv x) = x := by
  apply H.ext
  · funext i
    show - (- x.a i) = x.a i
    omega
  · funext i
    show - (- x.c i) = x.c i
    omega
  · -- z-coordinate: `- (- x.z + S) + Σ (- x.aᵢ) · (- x.cᵢ) = x.z`, where
    -- `S = Σ x.aᵢ · x.cᵢ`.  The new sum equals `S` (each `(-a)·(-c) = a·c`).
    show - (- x.z + sumFinInt k (fun i => x.a i * x.c i))
          + sumFinInt k (fun i => (- x.a i) * (- x.c i)) = x.z
    have hpos : sumFinInt k (fun i => (- x.a i) * (- x.c i))
        = sumFinInt k (fun i => x.a i * x.c i) := by
      apply sumFinInt_congr; intro i; rw [Int.neg_mul_neg]
    rw [hpos]
    generalize sumFinInt k (fun i => x.a i * x.c i) = S
    omega

/-- Anti-multiplicativity of the cover inverse: `H.inv (a * b) = H.inv b *
H.inv a`.  Horizontal coordinates use `- (a.x + b.x) = - b.x + - a.x`.  The
central coordinate computation:
LHS = `- (a.z + b.z + Σ a.aᵢ · b.cᵢ) + Σ (a.aᵢ + b.aᵢ) · (a.cᵢ + b.cᵢ)`;
RHS = `(- b.z + Σ b.aᵢ · b.cᵢ) + (- a.z + Σ a.aᵢ · a.cᵢ) + Σ (- b.aᵢ) · (- a.cᵢ)`.
Expanding `(a.aᵢ + b.aᵢ) · (a.cᵢ + b.cᵢ)` gives four sums; matching with the
RHS shows both sides equal `- a.z - b.z + Σ a.aᵢ · a.cᵢ + Σ b.aᵢ · a.cᵢ + Σ
b.aᵢ · b.cᵢ`, by `Int` arithmetic (`omega`) once the bilinear sum has been
expanded with `sumFinInt_add`/`sumFinInt_congr`. -/
theorem H.inv_mul {k : Nat} (a b : H k) :
    H.inv (a * b) = H.inv b * H.inv a := by
  apply H.ext
  · funext i
    show - (a.a i + b.a i) = (- b.a i) + (- a.a i)
    omega
  · funext i
    show - (a.c i + b.c i) = (- b.c i) + (- a.c i)
    omega
  · -- z-coordinate: expand the bilinear sum on the LHS, then identify with
    -- the four-summand RHS.
    show - (a.z + b.z + sumFinInt k (fun i => a.a i * b.c i))
          + sumFinInt k (fun i => (a.a i + b.a i) * (a.c i + b.c i))
        = (- b.z + sumFinInt k (fun i => b.a i * b.c i))
          + (- a.z + sumFinInt k (fun i => a.a i * a.c i))
          + sumFinInt k (fun i => (- b.a i) * (- a.c i))
    -- LHS bilinear expansion: `(aᵢ + bᵢ)·(cᵢ + dᵢ) = aᵢcᵢ + aᵢdᵢ + bᵢcᵢ + bᵢdᵢ`.
    have hLHS : sumFinInt k (fun i => (a.a i + b.a i) * (a.c i + b.c i))
        = sumFinInt k (fun i => a.a i * a.c i)
          + sumFinInt k (fun i => a.a i * b.c i)
          + sumFinInt k (fun i => b.a i * a.c i)
          + sumFinInt k (fun i => b.a i * b.c i) := by
      -- (aᵢ + bᵢ)·(aᵢ.c + bᵢ.c) = aᵢ.a·aᵢ.c + aᵢ.a·bᵢ.c + bᵢ.a·aᵢ.c + bᵢ.a·bᵢ.c.
      rw [show (fun i => (a.a i + b.a i) * (a.c i + b.c i))
            = (fun i => ((a.a i * a.c i + a.a i * b.c i)
              + b.a i * a.c i) + b.a i * b.c i) from by
            funext i
            have h1 := Int.add_mul (a.a i) (b.a i) (a.c i + b.c i)
            have h2 := Int.mul_add (a.a i) (a.c i) (b.c i)
            have h3 := Int.mul_add (b.a i) (a.c i) (b.c i)
            omega]
      rw [sumFinInt_add k (fun i => (a.a i * a.c i + a.a i * b.c i) + b.a i * a.c i)
                          (fun i => b.a i * b.c i)]
      rw [sumFinInt_add k (fun i => a.a i * a.c i + a.a i * b.c i)
                          (fun i => b.a i * a.c i)]
      rw [sumFinInt_add k (fun i => a.a i * a.c i) (fun i => a.a i * b.c i)]
    -- RHS: the cross-term sum equals `Σ b.aᵢ · a.cᵢ` (since `(-b)·(-a) = b·a`).
    have hRHS : sumFinInt k (fun i => (- b.a i) * (- a.c i))
        = sumFinInt k (fun i => b.a i * a.c i) := by
      apply sumFinInt_congr; intro i; rw [Int.neg_mul_neg]
    rw [hLHS, hRHS]
    generalize sumFinInt k (fun i => a.a i * a.c i) = S1
    generalize sumFinInt k (fun i => a.a i * b.c i) = S2
    generalize sumFinInt k (fun i => b.a i * a.c i) = S3
    generalize sumFinInt k (fun i => b.a i * b.c i) = S4
    omega

/-! ### Step/word inverses -/

/-- Formal inverse of a single directed black generator: swap `Ap ↔ Am` and
`Cp ↔ Cm` while preserving the block index. -/
def invStep {k : Nat} : Step k → Step k
  | Step.Ap i => Step.Am i
  | Step.Am i => Step.Ap i
  | Step.Cp i => Step.Cm i
  | Step.Cm i => Step.Cp i

/-- Formal inverse of a black word: reverse the list and pointwise invert each
step.  This is the unique left-inverse of `w` in the free black word monoid
(post-evaluation); the lemma `H.evalWord_invWord` below confirms that it
evaluates in the cover to `H.inv (H.evalWord w)`. -/
def invWord {k : Nat} (w : Word k) : Word k := (w.map invStep).reverse

/-- The inverted word has the same length as the original. -/
theorem invWord_length {k : Nat} (v : Word k) : (invWord v).length = v.length := by
  unfold invWord
  rw [List.length_reverse, List.length_map]

/-- Evaluation of the inverse of a single step: `evalStep (invStep s) = H.inv
(evalStep s)`.  For an `Am i` step, `evalStep (Ap i) = H.A i` and we need `H.A
i = H.inv (H.inv (H.A i))`, which is `H.inv_inv` applied to `H.A i`. -/
theorem H.evalStep_inv {k : Nat} (s : Step k) :
    H.evalStep (invStep s) = H.inv (H.evalStep s) := by
  cases s with
  | Ap i =>
    -- evalStep (invStep (Ap i)) = evalStep (Am i) = H.inv (H.A i) = H.inv (evalStep (Ap i)).
    show H.inv (H.A i) = H.inv (H.evalStep (Step.Ap i))
    rfl
  | Am i =>
    -- evalStep (invStep (Am i)) = evalStep (Ap i) = H.A i; want H.A i = H.inv (H.inv (H.A i)).
    show H.A i = H.inv (H.inv (H.A i))
    exact (H.inv_inv (H.A i)).symm
  | Cp i =>
    show H.inv (H.C i) = H.inv (H.evalStep (Step.Cp i))
    rfl
  | Cm i =>
    show H.C i = H.inv (H.inv (H.C i))
    exact (H.inv_inv (H.C i)).symm

/-- Evaluation of the inverse word: `evalWord (invWord w) = H.inv (evalWord
w)`.  Induction on `w`.  At `s :: ss`,
`invWord (s :: ss) = invWord ss ++ [invStep s]`,
so `evalWord (invWord (s :: ss)) = evalWord (invWord ss) * evalStep (invStep s)`
`= H.inv (evalWord ss) * H.inv (evalStep s) = H.inv (evalStep s * evalWord ss)
= H.inv (evalWord (s :: ss))` (using IH, `H.evalStep_inv`, and `H.inv_mul`). -/
theorem H.evalWord_invWord {k : Nat} (w : Word k) :
    H.evalWord (invWord w) = H.inv (H.evalWord w) := by
  induction w with
  | nil =>
    -- invWord [] = [], evalWord [] = 1, H.inv 1 = 1.
    show H.evalWord ([] : Word k) = H.inv 1
    rw [H.evalWord_nil]
    -- H.inv 1 = 1: by H.ext (each coord: -(0) = 0, and the central sum is empty).
    symm
    apply H.ext
    · funext i; show - (0 : Int) = 0; omega
    · funext i; show - (0 : Int) = 0; omega
    · show - (0 : Int) + sumFinInt k (fun i => (0 : Int) * (0 : Int)) = 0
      rw [sumFinInt_eq_zero (fun _ => Int.zero_mul _)]; omega
  | cons s ss ih =>
    -- invWord (s :: ss) = (map invStep (s :: ss)).reverse
    --                  = ((invStep s) :: map invStep ss).reverse
    --                  = (map invStep ss).reverse ++ [invStep s]
    --                  = invWord ss ++ [invStep s].
    have hdecomp : invWord (s :: ss) = invWord ss ++ [invStep s] := by
      show ((s :: ss).map invStep).reverse = (ss.map invStep).reverse ++ [invStep s]
      rw [List.map_cons, List.reverse_cons]
    rw [hdecomp, H.evalWord_append]
    show H.evalWord (invWord ss) * H.evalWord [invStep s]
        = H.inv (H.evalStep s * H.evalWord ss)
    -- evalWord [invStep s] = evalStep (invStep s) * evalWord [] = evalStep (invStep s) * 1.
    have hsingle : H.evalWord ([invStep s] : Word k) = H.evalStep (invStep s) := by
      show H.evalStep (invStep s) * H.evalWord ([] : Word k) = H.evalStep (invStep s)
      rw [H.evalWord_nil, H.mul_one]
    rw [hsingle, ih, H.evalStep_inv, ← H.inv_mul]

/-- Combined append/inverse lemma: `evalWord (u ++ invWord v) = evalWord u *
H.inv (evalWord v)`.  One rewrite each by `H.evalWord_append` and
`H.evalWord_invWord`. -/
theorem H.evalWord_append_invWord {k : Nat} (u v : Word k) :
    H.evalWord (u ++ invWord v) = H.evalWord u * H.inv (H.evalWord v) := by
  rw [H.evalWord_append, H.evalWord_invWord]

/-! ### The headline equality-lift theorem -/

/-- Right cancellation by an inverse in the cover: if `a * H.inv b = 1`, then
`a = b`.  Right-multiply by `b`; then `a * (H.inv b * b) = 1 * b`, so `a * 1 =
b` by `H.inv_mul_self` and `H.one_mul`, hence `a = b` by `H.mul_one`. -/
theorem H.eq_of_mul_inv_eq_one {k : Nat} {a b : H k}
    (h : a * H.inv b = 1) : a = b := by
  have hrm : (a * H.inv b) * b = (1 : H k) * b := by rw [h]
  rw [H.mul_assoc, H.inv_mul_self, H.mul_one, H.one_mul] at hrm
  exact hrm

/-- **Equality lift for short words at large `n`.**  If `n ≥ 17`, two black
words `u, v` of combined length `≤ 8` whose finite evaluations agree
(`evalWord k n u = evalWord k n v`) already agree in the cover (`H.evalWord u
= H.evalWord v`).

Proof sketch.  Reduce both sides of the finite equality through the bridge
`reduce_evalWord`: `reduce (H.evalWord u) = reduce (H.evalWord v)`.  This
rephrases as a kernel statement `reduce (H.evalWord u * H.inv (H.evalWord v))
= 1` via `reduce_mul` + `reduce_inv` + the finite-side cancellation `c * invX
c = 1`.  Combining with `H.evalWord_append_invWord` (and the combined-length
bound), `short_kernel17_large` gives `H.evalWord u * H.inv (H.evalWord v) =
1`, and `H.eq_of_mul_inv_eq_one` finishes. -/
theorem H.evalWord_eq_of_reduce_evalWord_eq_large
    {k n : Nat} [NeZero n] (hn : 17 ≤ n) {u v : Word k}
    (hlen : u.length + v.length ≤ 8)
    (h : Extraspecial.evalWord k n u = Extraspecial.evalWord k n v) :
    H.evalWord u = H.evalWord v := by
  -- Step 1: lift the finite equality to a `reduce`-equality on the cover side.
  rw [← reduce_evalWord, ← reduce_evalWord] at h
  -- Step 2: rephrase as a kernel statement using `reduce_mul` + `reduce_inv`.
  --   reduce (H.evalWord u * H.inv (H.evalWord v))
  --   = reduce (H.evalWord u) * reduce (H.inv (H.evalWord v))
  --   = reduce (H.evalWord u) * invX (reduce (H.evalWord v))
  --   = reduce (H.evalWord v) * invX (reduce (H.evalWord v)) [by h]
  --   = 1.
  have hker : reduce k n (H.evalWord u * H.inv (H.evalWord v)) = 1 := by
    rw [reduce_mul, reduce_inv, h, mul_invX]
  -- Step 3: identify the LHS with the combined-word evaluation.
  rw [← H.evalWord_append_invWord] at hker
  -- Step 4: bound the combined length and apply `short_kernel17_large`.
  have hlencomb : (u ++ invWord v).length ≤ 8 := by
    rw [List.length_append, invWord_length]; exact hlen
  have hone : H.evalWord (u ++ invWord v) = 1 :=
    short_kernel17_large k n hn hlencomb hker
  -- Step 5: unfold to `H.evalWord u * H.inv (H.evalWord v) = 1` and cancel.
  rw [H.evalWord_append_invWord] at hone
  exact H.eq_of_mul_inv_eq_one hone

end Extraspecial
