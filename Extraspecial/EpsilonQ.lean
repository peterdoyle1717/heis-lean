/-
# Extraspecial.EpsilonQ — `ε` (commutator-sign) and `q` (cyclic-period sign) invariants

Self-contained.  No Mathlib.  Core Lean 4 only.

This packet introduces the two algebraic *axis invariants* used throughout the
torus rigidity argument, **without any automorphism reasoning** (automorphism
invariance is packet 9c/9d):

  * `signVal : Sign → Int` and `axisKindVal : Axis k → Int` (the numerical
    `±1` versions of the sign and axis-kind tags);
  * `epsilon : SignedAxis k → SignedAxis k → Int` — the commutator sign
    `[d, e] = z^{ε d e}` (only nonzero across one `a`-axis and one `c`-axis with
    the same block index);
  * `qSign : SignedAxis k → Int` — the cyclic-period sign, defined so that
    `(evalStep (signedAxisStep d))^n = Z^{qSign d}` (i.e. `Z` if `qSign d = 1`,
    `Z⁻¹` if `qSign d = -1`).

Both invariants are *evaluated on the algebra side* via:

  * `epsilon_skew` — antisymmetry `ε e d = -(ε d e)`;
  * `epsilon_opposite_left` / `epsilon_opposite_right` — sign-flip swallowed
    by `opposite`;
  * `qSign_opposite` — sign-flip flips `qSign`;
  * `zEpsPow` — the value `Z^{ε}` (`1`, `Z`, or `invX Z`) as a single function.

The **group endpoint lemmas**:

  * `evalWord_axis_n` — `(evalStep s_d)^n = Z^{qSign d}` for each of the four
    signed-axis kinds.  This is the rank-`k` analogue of the rank-1 cyclic
    relator `a^n = z`, `c^n = z⁻¹`; we prove it via the integer-cover
    `reduce`-bridge (no carry arithmetic on the finite side).
  * `commute_epsilon_relation` — `evalStep d * evalStep e = evalStep e * evalStep
    d * zEpsPow (ε d e)`, the universal commutator form.

All proofs are case-splits on the four signed-axis kinds; the `n`-th-power
lemmas are inductions on `n` against the cover representatives `H.A i`,
`H.C i`, `H.inv (H.A i)`, `H.inv (H.C i)`.
-/

import Extraspecial.TorusRigidity

namespace Extraspecial

/-! ### Numerical sign and axis-kind values -/

/-- The `Int` value of a `Sign`: `pos ↦ 1`, `neg ↦ -1`. -/
def signVal : Sign → Int
  | .pos =>  1
  | .neg => -1

/-- The `Int` value of an `Axis k`: `AAxis _ ↦ 1`, `CAxis _ ↦ -1`. -/
def axisKindVal {k : Nat} : Axis k → Int
  | .AAxis _ =>  1
  | .CAxis _ => -1

@[simp] theorem signVal_pos : signVal Sign.pos = 1 := rfl
@[simp] theorem signVal_neg : signVal Sign.neg = -1 := rfl

@[simp] theorem axisKindVal_AAxis {k} (i : Fin k) : axisKindVal (Axis.AAxis i) = 1 := rfl
@[simp] theorem axisKindVal_CAxis {k} (i : Fin k) : axisKindVal (Axis.CAxis i) = -1 := rfl

/-! ### The commutator-sign `ε` -/

/-- The commutator sign `ε d e ∈ {-1, 0, 1}`: nonzero only when one of `d`, `e`
is an `a`-axis and the other is a `c`-axis with the *same* block index.

Convention: `evalStep d * evalStep e = evalStep e * evalStep d * Z^{ε d e}`
(packaged as `commute_epsilon_relation`).  Concretely
`a_i · c_i = c_i · a_i · z` (so `ε ((pos, AAxis i)) ((pos, CAxis i)) = +1`).  -/
def epsilon {k : Nat} (d e : SignedAxis k) : Int :=
  match d, e with
  | (sd, .AAxis i), (se, .CAxis j) =>
      if i = j then signVal sd * signVal se else 0
  | (sd, .CAxis i), (se, .AAxis j) =>
      if i = j then -(signVal sd * signVal se) else 0
  | _, _ => 0

/-! ### The cyclic-period sign `qSign` -/

/-- The cyclic-period sign `qSign d ∈ {-1, +1}`, defined so that
`(evalStep (signedAxisStep d))^n` reduces to `Z^{qSign d}` (i.e. `Z` if
`qSign d = 1`, `Z⁻¹` otherwise).  Convention is fixed by `a_i^n = z`,
`c_i^n = z⁻¹` (the per-axis `Basic.lean` carry convention). -/
def qSign {k : Nat} (d : SignedAxis k) : Int :=
  match d with
  | (.pos, .AAxis _) =>  1
  | (.neg, .AAxis _) => -1
  | (.pos, .CAxis _) => -1
  | (.neg, .CAxis _) =>  1

/-! ### Simp tables for `epsilon` -/

@[simp] theorem epsilon_AAxis_CAxis {k} (sd se : Sign) (i j : Fin k) :
    epsilon ((sd, Axis.AAxis i) : SignedAxis k) ((se, Axis.CAxis j) : SignedAxis k)
      = if i = j then signVal sd * signVal se else 0 := rfl

@[simp] theorem epsilon_CAxis_AAxis {k} (sd se : Sign) (i j : Fin k) :
    epsilon ((sd, Axis.CAxis i) : SignedAxis k) ((se, Axis.AAxis j) : SignedAxis k)
      = if i = j then -(signVal sd * signVal se) else 0 := rfl

@[simp] theorem epsilon_AAxis_AAxis {k} (sd se : Sign) (i j : Fin k) :
    epsilon ((sd, Axis.AAxis i) : SignedAxis k) ((se, Axis.AAxis j) : SignedAxis k) = 0 := rfl

@[simp] theorem epsilon_CAxis_CAxis {k} (sd se : Sign) (i j : Fin k) :
    epsilon ((sd, Axis.CAxis i) : SignedAxis k) ((se, Axis.CAxis j) : SignedAxis k) = 0 := rfl

/-! ### Simp tables for `qSign` -/

@[simp] theorem qSign_pos_AAxis {k} (i : Fin k) :
    qSign ((Sign.pos, Axis.AAxis i) : SignedAxis k) = 1 := rfl

@[simp] theorem qSign_neg_AAxis {k} (i : Fin k) :
    qSign ((Sign.neg, Axis.AAxis i) : SignedAxis k) = -1 := rfl

@[simp] theorem qSign_pos_CAxis {k} (i : Fin k) :
    qSign ((Sign.pos, Axis.CAxis i) : SignedAxis k) = -1 := rfl

@[simp] theorem qSign_neg_CAxis {k} (i : Fin k) :
    qSign ((Sign.neg, Axis.CAxis i) : SignedAxis k) = 1 := rfl

/-! ### Core algebra: skew-symmetry and `opposite`-flips -/

/-- `ε` is skew-symmetric in its two arguments. -/
theorem epsilon_skew {k : Nat} (d e : SignedAxis k) : epsilon e d = -(epsilon d e) := by
  rcases d with ⟨sd, axd⟩
  rcases e with ⟨se, axe⟩
  cases axd with
  | AAxis i =>
    cases axe with
    | AAxis j => simp
    | CAxis j =>
      show (if j = i then -(signVal se * signVal sd) else 0)
        = -(if i = j then signVal sd * signVal se else 0)
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, Int.mul_comm (signVal se) (signVal sd)]
      · have hji : ¬ j = i := fun h => hij h.symm
        rw [if_neg hji, if_neg hij]; rfl
  | CAxis i =>
    cases axe with
    | AAxis j =>
      show (if j = i then signVal se * signVal sd else 0)
        = -(if i = j then -(signVal sd * signVal se) else 0)
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, Int.mul_comm (signVal se) (signVal sd)]
        omega
      · have hji : ¬ j = i := fun h => hij h.symm
        rw [if_neg hji, if_neg hij]; rfl
    | CAxis j => simp

/-- Sign-flip on the first argument flips `ε`. -/
theorem epsilon_opposite_left {k : Nat} (d e : SignedAxis k) :
    epsilon (opposite d) e = -(epsilon d e) := by
  rcases d with ⟨sd, axd⟩
  rcases e with ⟨se, axe⟩
  cases sd with
  | pos =>
    cases axd with
    | AAxis i =>
      cases axe with
      | AAxis j =>
        show epsilon ((Sign.neg, Axis.AAxis i) : SignedAxis k) ((se, Axis.AAxis j) : SignedAxis k)
            = -(epsilon ((Sign.pos, Axis.AAxis i) : SignedAxis k) ((se, Axis.AAxis j) : SignedAxis k))
        rw [epsilon_AAxis_AAxis, epsilon_AAxis_AAxis]; rfl
      | CAxis j =>
        show epsilon ((Sign.neg, Axis.AAxis i) : SignedAxis k) ((se, Axis.CAxis j) : SignedAxis k)
            = -(epsilon ((Sign.pos, Axis.AAxis i) : SignedAxis k) ((se, Axis.CAxis j) : SignedAxis k))
        rw [epsilon_AAxis_CAxis, epsilon_AAxis_CAxis]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
          show -1 * signVal se = -(1 * signVal se); omega
        · rw [if_neg hij, if_neg hij]; rfl
    | CAxis i =>
      cases axe with
      | AAxis j =>
        show epsilon ((Sign.neg, Axis.CAxis i) : SignedAxis k) ((se, Axis.AAxis j) : SignedAxis k)
            = -(epsilon ((Sign.pos, Axis.CAxis i) : SignedAxis k) ((se, Axis.AAxis j) : SignedAxis k))
        rw [epsilon_CAxis_AAxis, epsilon_CAxis_AAxis]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
          show -(-1 * signVal se) = -(-(1 * signVal se)); omega
        · rw [if_neg hij, if_neg hij]; rfl
      | CAxis j =>
        show epsilon ((Sign.neg, Axis.CAxis i) : SignedAxis k) ((se, Axis.CAxis j) : SignedAxis k)
            = -(epsilon ((Sign.pos, Axis.CAxis i) : SignedAxis k) ((se, Axis.CAxis j) : SignedAxis k))
        rw [epsilon_CAxis_CAxis, epsilon_CAxis_CAxis]; rfl
  | neg =>
    cases axd with
    | AAxis i =>
      cases axe with
      | AAxis j =>
        show epsilon ((Sign.pos, Axis.AAxis i) : SignedAxis k) ((se, Axis.AAxis j) : SignedAxis k)
            = -(epsilon ((Sign.neg, Axis.AAxis i) : SignedAxis k) ((se, Axis.AAxis j) : SignedAxis k))
        rw [epsilon_AAxis_AAxis, epsilon_AAxis_AAxis]; rfl
      | CAxis j =>
        show epsilon ((Sign.pos, Axis.AAxis i) : SignedAxis k) ((se, Axis.CAxis j) : SignedAxis k)
            = -(epsilon ((Sign.neg, Axis.AAxis i) : SignedAxis k) ((se, Axis.CAxis j) : SignedAxis k))
        rw [epsilon_AAxis_CAxis, epsilon_AAxis_CAxis]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
          show 1 * signVal se = -(-1 * signVal se); omega
        · rw [if_neg hij, if_neg hij]; rfl
    | CAxis i =>
      cases axe with
      | AAxis j =>
        show epsilon ((Sign.pos, Axis.CAxis i) : SignedAxis k) ((se, Axis.AAxis j) : SignedAxis k)
            = -(epsilon ((Sign.neg, Axis.CAxis i) : SignedAxis k) ((se, Axis.AAxis j) : SignedAxis k))
        rw [epsilon_CAxis_AAxis, epsilon_CAxis_AAxis]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
          show -(1 * signVal se) = -(-(-1 * signVal se)); omega
        · rw [if_neg hij, if_neg hij]; rfl
      | CAxis j =>
        show epsilon ((Sign.pos, Axis.CAxis i) : SignedAxis k) ((se, Axis.CAxis j) : SignedAxis k)
            = -(epsilon ((Sign.neg, Axis.CAxis i) : SignedAxis k) ((se, Axis.CAxis j) : SignedAxis k))
        rw [epsilon_CAxis_CAxis, epsilon_CAxis_CAxis]; rfl

/-- Sign-flip on the second argument flips `ε`. -/
theorem epsilon_opposite_right {k : Nat} (d e : SignedAxis k) :
    epsilon d (opposite e) = -(epsilon d e) := by
  rcases d with ⟨sd, axd⟩
  rcases e with ⟨se, axe⟩
  cases se with
  | pos =>
    cases axd with
    | AAxis i =>
      cases axe with
      | AAxis j =>
        show epsilon ((sd, Axis.AAxis i) : SignedAxis k) ((Sign.neg, Axis.AAxis j) : SignedAxis k)
            = -(epsilon ((sd, Axis.AAxis i) : SignedAxis k) ((Sign.pos, Axis.AAxis j) : SignedAxis k))
        rw [epsilon_AAxis_AAxis, epsilon_AAxis_AAxis]; rfl
      | CAxis j =>
        show epsilon ((sd, Axis.AAxis i) : SignedAxis k) ((Sign.neg, Axis.CAxis j) : SignedAxis k)
            = -(epsilon ((sd, Axis.AAxis i) : SignedAxis k) ((Sign.pos, Axis.CAxis j) : SignedAxis k))
        rw [epsilon_AAxis_CAxis, epsilon_AAxis_CAxis]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
          show signVal sd * -1 = -(signVal sd * 1); omega
        · rw [if_neg hij, if_neg hij]; rfl
    | CAxis i =>
      cases axe with
      | AAxis j =>
        show epsilon ((sd, Axis.CAxis i) : SignedAxis k) ((Sign.neg, Axis.AAxis j) : SignedAxis k)
            = -(epsilon ((sd, Axis.CAxis i) : SignedAxis k) ((Sign.pos, Axis.AAxis j) : SignedAxis k))
        rw [epsilon_CAxis_AAxis, epsilon_CAxis_AAxis]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
          show -(signVal sd * -1) = -(-(signVal sd * 1)); omega
        · rw [if_neg hij, if_neg hij]; rfl
      | CAxis j =>
        show epsilon ((sd, Axis.CAxis i) : SignedAxis k) ((Sign.neg, Axis.CAxis j) : SignedAxis k)
            = -(epsilon ((sd, Axis.CAxis i) : SignedAxis k) ((Sign.pos, Axis.CAxis j) : SignedAxis k))
        rw [epsilon_CAxis_CAxis, epsilon_CAxis_CAxis]; rfl
  | neg =>
    cases axd with
    | AAxis i =>
      cases axe with
      | AAxis j =>
        show epsilon ((sd, Axis.AAxis i) : SignedAxis k) ((Sign.pos, Axis.AAxis j) : SignedAxis k)
            = -(epsilon ((sd, Axis.AAxis i) : SignedAxis k) ((Sign.neg, Axis.AAxis j) : SignedAxis k))
        rw [epsilon_AAxis_AAxis, epsilon_AAxis_AAxis]; rfl
      | CAxis j =>
        show epsilon ((sd, Axis.AAxis i) : SignedAxis k) ((Sign.pos, Axis.CAxis j) : SignedAxis k)
            = -(epsilon ((sd, Axis.AAxis i) : SignedAxis k) ((Sign.neg, Axis.CAxis j) : SignedAxis k))
        rw [epsilon_AAxis_CAxis, epsilon_AAxis_CAxis]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
          show signVal sd * 1 = -(signVal sd * -1); omega
        · rw [if_neg hij, if_neg hij]; rfl
    | CAxis i =>
      cases axe with
      | AAxis j =>
        show epsilon ((sd, Axis.CAxis i) : SignedAxis k) ((Sign.pos, Axis.AAxis j) : SignedAxis k)
            = -(epsilon ((sd, Axis.CAxis i) : SignedAxis k) ((Sign.neg, Axis.AAxis j) : SignedAxis k))
        rw [epsilon_CAxis_AAxis, epsilon_CAxis_AAxis]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
          show -(signVal sd * 1) = -(-(signVal sd * -1)); omega
        · rw [if_neg hij, if_neg hij]; rfl
      | CAxis j =>
        show epsilon ((sd, Axis.CAxis i) : SignedAxis k) ((Sign.pos, Axis.CAxis j) : SignedAxis k)
            = -(epsilon ((sd, Axis.CAxis i) : SignedAxis k) ((Sign.neg, Axis.CAxis j) : SignedAxis k))
        rw [epsilon_CAxis_CAxis, epsilon_CAxis_CAxis]; rfl

/-- Sign-flip flips `qSign`. -/
theorem qSign_opposite {k : Nat} (d : SignedAxis k) : qSign (opposite d) = -(qSign d) := by
  rcases d with ⟨sd, axd⟩
  cases sd with
  | pos =>
    cases axd with
    | AAxis i => rfl
    | CAxis i => rfl
  | neg =>
    cases axd with
    | AAxis i => rfl
    | CAxis i => rfl

/-! ### The `Z^{ε}` value: `1`, `Z`, or `invX Z` -/

/-- The value `Z^e` for `e ∈ {-1, 0, 1}` (the only values `epsilon` takes):
`0 ↦ 1`, `1 ↦ Z k n`, `-1 ↦ invX k n (Z k n)`.  Used as the "central
sign-power" on the right of `commute_epsilon_relation`. -/
def zEpsPow (k n : Nat) [NeZero n] (e : Int) : X k n :=
  if e = 1 then Z k n
  else if e = -1 then invX k n (Z k n)
  else (1 : X k n)

@[simp] theorem zEpsPow_zero (k n : Nat) [NeZero n] : zEpsPow k n 0 = (1 : X k n) := by
  unfold zEpsPow
  rw [if_neg (by decide : (0 : Int) ≠ 1), if_neg (by decide : (0 : Int) ≠ -1)]

@[simp] theorem zEpsPow_one (k n : Nat) [NeZero n] : zEpsPow k n 1 = Z k n := by
  unfold zEpsPow; rw [if_pos rfl]

@[simp] theorem zEpsPow_neg_one (k n : Nat) [NeZero n] : zEpsPow k n (-1) = invX k n (Z k n) := by
  unfold zEpsPow
  rw [if_neg (by decide : (-1 : Int) ≠ 1), if_pos rfl]

/-! ### Cover-side power computations -/

/-- `H.evalWord` of `n` copies of `Step.Ap i` equals the cover element
`⟨singleI i n, 0, 0⟩`. -/
private theorem H.evalWord_replicate_Ap {k : Nat} (i : Fin k) (m : Nat) :
    H.evalWord (List.replicate m (Step.Ap i))
      = (⟨singleI i ((m : Nat) : Int), fun _ => 0, 0⟩ : H k) := by
  induction m with
  | zero =>
    show (1 : H k) = ⟨singleI i ((0 : Nat) : Int), fun _ => 0, 0⟩
    apply H.ext
    · funext j
      show (0 : Int) = if j = i then ((0 : Nat) : Int) else 0
      by_cases hj : j = i
      · rw [if_pos hj]; rfl
      · rw [if_neg hj]
    · rfl
    · rfl
  | succ m ih =>
    show H.evalStep (Step.Ap i) * H.evalWord (List.replicate m (Step.Ap i))
        = ⟨singleI i ((m+1 : Nat) : Int), fun _ => 0, 0⟩
    rw [ih]
    show (H.A i) * (⟨singleI i ((m : Nat) : Int), fun _ => 0, 0⟩ : H k)
        = ⟨singleI i ((m+1 : Nat) : Int), fun _ => 0, 0⟩
    apply H.ext
    · funext j
      show singleI i (1 : Int) j + singleI i ((m : Nat) : Int) j
          = singleI i ((m+1 : Nat) : Int) j
      show (if j = i then (1 : Int) else 0) + (if j = i then ((m : Nat) : Int) else 0)
          = (if j = i then ((m+1 : Nat) : Int) else 0)
      by_cases hj : j = i
      · rw [if_pos hj, if_pos hj, if_pos hj]; push_cast; omega
      · rw [if_neg hj, if_neg hj, if_neg hj]; rfl
    · funext j; show (0 : Int) + 0 = 0; omega
    · show (0 : Int) + 0 + sumFinInt k (fun j => singleI i (1 : Int) j * (0 : Int)) = 0
      rw [sumFinInt_eq_zero (fun j => Int.mul_zero _)]; omega

/-- `H.evalWord` of `m` copies of `Step.Cp i` equals `⟨0, singleI i m, 0⟩`. -/
private theorem H.evalWord_replicate_Cp {k : Nat} (i : Fin k) (m : Nat) :
    H.evalWord (List.replicate m (Step.Cp i))
      = (⟨fun _ => 0, singleI i ((m : Nat) : Int), 0⟩ : H k) := by
  induction m with
  | zero =>
    show (1 : H k) = ⟨fun _ => 0, singleI i ((0 : Nat) : Int), 0⟩
    apply H.ext
    · rfl
    · funext j
      show (0 : Int) = if j = i then ((0 : Nat) : Int) else 0
      by_cases hj : j = i
      · rw [if_pos hj]; rfl
      · rw [if_neg hj]
    · rfl
  | succ m ih =>
    show H.evalStep (Step.Cp i) * H.evalWord (List.replicate m (Step.Cp i))
        = ⟨fun _ => 0, singleI i ((m+1 : Nat) : Int), 0⟩
    rw [ih]
    show (H.C i) * (⟨fun _ => 0, singleI i ((m : Nat) : Int), 0⟩ : H k)
        = ⟨fun _ => 0, singleI i ((m+1 : Nat) : Int), 0⟩
    apply H.ext
    · funext j; show (0 : Int) + 0 = 0; omega
    · funext j
      show singleI i (1 : Int) j + singleI i ((m : Nat) : Int) j
          = singleI i ((m+1 : Nat) : Int) j
      show (if j = i then (1 : Int) else 0) + (if j = i then ((m : Nat) : Int) else 0)
          = (if j = i then ((m+1 : Nat) : Int) else 0)
      by_cases hj : j = i
      · rw [if_pos hj, if_pos hj, if_pos hj]; push_cast; omega
      · rw [if_neg hj, if_neg hj, if_neg hj]; rfl
    · show (0 : Int) + 0 + sumFinInt k (fun j => (0 : Int) * singleI i ((m : Nat) : Int) j) = 0
      rw [sumFinInt_eq_zero (fun j => Int.zero_mul _)]; omega

/-- `H.evalWord` of `m` copies of `Step.Am i` equals `⟨singleI i (-m), 0, 0⟩`. -/
private theorem H.evalWord_replicate_Am {k : Nat} (i : Fin k) (m : Nat) :
    H.evalWord (List.replicate m (Step.Am i))
      = (⟨singleI i (-((m : Nat) : Int)), fun _ => 0, 0⟩ : H k) := by
  induction m with
  | zero =>
    show (1 : H k) = ⟨singleI i (-((0 : Nat) : Int)), fun _ => 0, 0⟩
    apply H.ext
    · funext j
      show (0 : Int) = if j = i then -((0 : Nat) : Int) else 0
      by_cases hj : j = i
      · rw [if_pos hj]; rfl
      · rw [if_neg hj]
    · rfl
    · rfl
  | succ m ih =>
    show H.evalStep (Step.Am i) * H.evalWord (List.replicate m (Step.Am i))
        = ⟨singleI i (-(((m+1 : Nat)) : Int)), fun _ => 0, 0⟩
    rw [ih]
    show H.inv (H.A i) * (⟨singleI i (-((m : Nat) : Int)), fun _ => 0, 0⟩ : H k)
        = ⟨singleI i (-(((m+1 : Nat)) : Int)), fun _ => 0, 0⟩
    rw [H.inv_A]
    apply H.ext
    · funext j
      show -singleI i 1 j + singleI i (-((m : Nat) : Int)) j
          = singleI i (-(((m+1 : Nat)) : Int)) j
      show -(if j = i then (1 : Int) else 0) + (if j = i then -((m : Nat) : Int) else 0)
          = (if j = i then -(((m+1 : Nat)) : Int) else 0)
      by_cases hj : j = i
      · rw [if_pos hj, if_pos hj, if_pos hj]; push_cast; omega
      · rw [if_neg hj, if_neg hj, if_neg hj]; rfl
    · funext j; show (0 : Int) + 0 = 0; omega
    · show (0 : Int) + 0 + sumFinInt k (fun j => -singleI i (1 : Int) j * (0 : Int)) = 0
      rw [sumFinInt_eq_zero (fun j => Int.mul_zero _)]; omega

/-- `H.evalWord` of `m` copies of `Step.Cm i` equals `⟨0, singleI i (-m), 0⟩`. -/
private theorem H.evalWord_replicate_Cm {k : Nat} (i : Fin k) (m : Nat) :
    H.evalWord (List.replicate m (Step.Cm i))
      = (⟨fun _ => 0, singleI i (-((m : Nat) : Int)), 0⟩ : H k) := by
  induction m with
  | zero =>
    show (1 : H k) = ⟨fun _ => 0, singleI i (-((0 : Nat) : Int)), 0⟩
    apply H.ext
    · rfl
    · funext j
      show (0 : Int) = if j = i then -((0 : Nat) : Int) else 0
      by_cases hj : j = i
      · rw [if_pos hj]; rfl
      · rw [if_neg hj]
    · rfl
  | succ m ih =>
    show H.evalStep (Step.Cm i) * H.evalWord (List.replicate m (Step.Cm i))
        = ⟨fun _ => 0, singleI i (-(((m+1 : Nat)) : Int)), 0⟩
    rw [ih]
    show H.inv (H.C i) * (⟨fun _ => 0, singleI i (-((m : Nat) : Int)), 0⟩ : H k)
        = ⟨fun _ => 0, singleI i (-(((m+1 : Nat)) : Int)), 0⟩
    rw [H.inv_C]
    apply H.ext
    · funext j; show (0 : Int) + 0 = 0; omega
    · funext j
      show -singleI i 1 j + singleI i (-((m : Nat) : Int)) j
          = singleI i (-(((m+1 : Nat)) : Int)) j
      show -(if j = i then (1 : Int) else 0) + (if j = i then -((m : Nat) : Int) else 0)
          = (if j = i then -(((m+1 : Nat)) : Int) else 0)
      by_cases hj : j = i
      · rw [if_pos hj, if_pos hj, if_pos hj]; push_cast; omega
      · rw [if_neg hj, if_neg hj, if_neg hj]; rfl
    · show (0 : Int) + 0 + sumFinInt k (fun j => (0 : Int) * singleI i (-((m : Nat) : Int)) j) = 0
      rw [sumFinInt_eq_zero (fun j => Int.zero_mul _)]; omega

/-! ### Reduction of axis-`±n` cover elements

We show four reductions:
  * `reduce ⟨singleI i n, 0, 0⟩ = Z k n` (the `a^n` clause);
  * `reduce ⟨singleI i (-n), 0, 0⟩ = invX k n (Z k n)` (the `a^{-n}` clause);
  * `reduce ⟨0, singleI i n, 0⟩ = invX k n (Z k n)` (the `c^n` clause);
  * `reduce ⟨0, singleI i (-n), 0⟩ = Z k n` (the `c^{-n}` clause).

For the `Z`/`invX Z` matches we route through `reduce_Z` and `reduce_inv`
(rather than computing `lift Z`, which is `⟨0, 0, 1⟩` only when `n ≥ 2`). -/

private theorem sumFinInt_singleI_n_ediv (k n : Nat) [NeZero n] (i : Fin k) :
    sumFinInt k (fun j => (singleI i ((n : Nat) : Int) j).ediv n) = 1 := by
  have hupd : (fun j => (singleI i ((n : Nat) : Int) j).ediv (n : Int))
      = singleI i (1 : Int) := by
    funext j
    show (if j = i then ((n : Nat) : Int) else 0).ediv (n : Int)
        = (if j = i then (1 : Int) else 0)
    by_cases hj : j = i
    · rw [if_pos hj, if_pos hj]
      have hcast : ((n : Nat) : Int) = (n : Int) := by push_cast; rfl
      rw [hcast]
      have hne : (n : Int) ≠ 0 := by exact_mod_cast (NeZero.ne n)
      exact Int.ediv_self hne
    · rw [if_neg hj, if_neg hj]; exact Int.zero_ediv _
  rw [hupd]
  exact sumFinInt_singleI i 1

private theorem sumFinInt_singleI_neg_n_ediv (k n : Nat) [NeZero n] (i : Fin k) :
    sumFinInt k (fun j => (singleI i (-((n : Nat) : Int)) j).ediv n) = -1 := by
  have hupd : (fun j => (singleI i (-((n : Nat) : Int)) j).ediv (n : Int))
      = singleI i (-1 : Int) := by
    funext j
    show (if j = i then -((n : Nat) : Int) else 0).ediv (n : Int)
        = (if j = i then (-1 : Int) else 0)
    by_cases hj : j = i
    · rw [if_pos hj, if_pos hj]
      have hcast : ((n : Nat) : Int) = (n : Int) := by push_cast; rfl
      rw [hcast]
      have hne : (n : Int) ≠ 0 := by exact_mod_cast (NeZero.ne n)
      -- (-n).ediv n = -(n.ediv n) = -1.
      show (-(n : Int)) / (n : Int) = -1
      rw [Int.neg_ediv_of_dvd (Int.dvd_refl _), Int.ediv_self hne]
    · rw [if_neg hj, if_neg hj]; exact Int.zero_ediv _
  rw [hupd]
  exact sumFinInt_singleI i (-1)

private theorem intToFin_singleI_n_at (k n : Nat) [NeZero n] (i j : Fin k) :
    intToFin n (singleI i ((n : Nat) : Int) j) = (0 : Fin n) := by
  show intToFin n (if j = i then ((n : Nat) : Int) else 0) = (0 : Fin n)
  by_cases hj : j = i
  · rw [if_pos hj]
    apply Fin.ext
    apply intToFin_val_eq_of_emod
    show ((n : Nat) : Int).emod (n : Int) = ((0 : Fin n).val : Int)
    have h0 : (0 : Fin n).val = 0 := rfl
    rw [h0]
    have hcast : ((n : Nat) : Int) = (n : Int) := by push_cast; rfl
    rw [hcast]
    show (n : Int) % (n : Int) = ((0 : Nat) : Int)
    rw [Int.emod_self]; rfl
  · rw [if_neg hj]; exact intToFin_zero n

private theorem intToFin_singleI_neg_n_at (k n : Nat) [NeZero n] (i j : Fin k) :
    intToFin n (singleI i (-((n : Nat) : Int)) j) = (0 : Fin n) := by
  show intToFin n (if j = i then -((n : Nat) : Int) else 0) = (0 : Fin n)
  by_cases hj : j = i
  · rw [if_pos hj]
    apply Fin.ext
    apply intToFin_val_eq_of_emod
    show (-((n : Nat) : Int)).emod (n : Int) = ((0 : Fin n).val : Int)
    have h0 : (0 : Fin n).val = 0 := rfl
    rw [h0]
    have hcast : ((n : Nat) : Int) = (n : Int) := by push_cast; rfl
    rw [hcast]
    show (-(n : Int)) % (n : Int) = ((0 : Nat) : Int)
    rw [Int.neg_emod_self]; rfl
  · rw [if_neg hj]; exact intToFin_zero n

/-- Reduce `⟨singleI i n, 0, 0⟩` to `Z k n`. -/
private theorem reduce_a_axis_n (k n : Nat) [NeZero n] (i : Fin k) :
    reduce k n (⟨singleI i ((n : Nat) : Int), fun _ => 0, 0⟩ : H k) = Z k n := by
  apply X.ext
  · funext j
    show intToFin n (singleI i ((n : Nat) : Int) j) = (0 : Fin n)
    exact intToFin_singleI_n_at k n i j
  · funext j; show intToFin n (0 : Int) = (0 : Fin n); exact intToFin_zero n
  · -- z: intToFin n (0 + 1 - 0) = 1
    show intToFin n ((0 : Int) + sumFinInt k (fun j => (singleI i ((n : Nat) : Int) j).ediv n)
        - sumFinInt k (fun _ => (0 : Int).ediv n)) = (1 : Fin n)
    have hz0 : sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun _ => Int.zero_ediv _)
    rw [hz0, sumFinInt_singleI_n_ediv k n i]
    show intToFin n ((0 : Int) + 1 - 0) = (1 : Fin n)
    rw [show ((0 : Int) + 1 - 0) = 1 from by omega]
    exact intToFin_one n

/-- Reduce `⟨singleI i (-n), 0, 0⟩` to `invX k n (Z k n)`. -/
private theorem reduce_a_axis_neg_n (k n : Nat) [NeZero n] (i : Fin k) :
    reduce k n (⟨singleI i (-((n : Nat) : Int)), fun _ => 0, 0⟩ : H k) = invX k n (Z k n) := by
  -- Strategy: reduce ⟨singleI i (-n), 0, 0⟩ = reduce ⟨0, 0, -1⟩ = invX Z.
  -- We show this via equality of all three reduced coordinates.
  have hZinv : invX k n (Z k n) = reduce k n (H.inv (H.Z k)) := by
    rw [reduce_inv, reduce_Z]
  rw [hZinv]
  apply X.ext
  · funext j
    show intToFin n (singleI i (-((n : Nat) : Int)) j) = intToFin n ((H.inv (H.Z k)).a j)
    rw [intToFin_singleI_neg_n_at k n i j]
    rw [H.inv_Z]
    -- (H.inv (H.Z k)).a j = 0
    show (0 : Fin n) = intToFin n ((⟨fun _ => 0, fun _ => 0, -1⟩ : H k).a j)
    show (0 : Fin n) = intToFin n (0 : Int)
    rw [intToFin_zero]
  · funext j
    show intToFin n (0 : Int) = intToFin n ((H.inv (H.Z k)).c j)
    rw [H.inv_Z]
  · -- z: both reduce to intToFin n (-1)
    show intToFin n ((0 : Int) + sumFinInt k (fun j => (singleI i (-((n : Nat) : Int)) j).ediv n)
        - sumFinInt k (fun _ => (0 : Int).ediv n))
        = intToFin n ((H.inv (H.Z k)).z
            + sumFinInt k (fun j => ((H.inv (H.Z k)).a j).ediv n)
            - sumFinInt k (fun j => ((H.inv (H.Z k)).c j).ediv n))
    rw [H.inv_Z]
    have hz0 : sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun _ => Int.zero_ediv _)
    -- Reduce both sides to `intToFin n (-1)`.
    change intToFin n ((0 : Int) + sumFinInt k (fun j => (singleI i (-((n : Nat) : Int)) j).ediv n)
        - sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv n))
        = intToFin n ((-1 : Int) + sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv n)
            - sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv n))
    rw [sumFinInt_singleI_neg_n_ediv k n i, hz0]
    congr 1

/-- Reduce `⟨0, singleI i n, 0⟩` to `invX k n (Z k n)`. -/
private theorem reduce_c_axis_n (k n : Nat) [NeZero n] (i : Fin k) :
    reduce k n (⟨fun _ => 0, singleI i ((n : Nat) : Int), 0⟩ : H k) = invX k n (Z k n) := by
  have hZinv : invX k n (Z k n) = reduce k n (H.inv (H.Z k)) := by
    rw [reduce_inv, reduce_Z]
  rw [hZinv]
  apply X.ext
  · funext j
    show intToFin n (0 : Int) = intToFin n ((H.inv (H.Z k)).a j)
    rw [H.inv_Z]
  · funext j
    show intToFin n (singleI i ((n : Nat) : Int) j) = intToFin n ((H.inv (H.Z k)).c j)
    rw [intToFin_singleI_n_at k n i j]
    rw [H.inv_Z]
    show (0 : Fin n) = intToFin n (0 : Int)
    rw [intToFin_zero]
  · show intToFin n ((0 : Int) + sumFinInt k (fun _ => (0 : Int).ediv n)
        - sumFinInt k (fun j => (singleI i ((n : Nat) : Int) j).ediv n))
        = intToFin n ((H.inv (H.Z k)).z
            + sumFinInt k (fun j => ((H.inv (H.Z k)).a j).ediv n)
            - sumFinInt k (fun j => ((H.inv (H.Z k)).c j).ediv n))
    rw [H.inv_Z]
    have hz0 : sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun _ => Int.zero_ediv _)
    change intToFin n ((0 : Int) + sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv n)
        - sumFinInt k (fun j => (singleI i ((n : Nat) : Int) j).ediv n))
        = intToFin n ((-1 : Int) + sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv n)
            - sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv n))
    rw [hz0, sumFinInt_singleI_n_ediv k n i]
    congr 1

/-- Reduce `⟨0, singleI i (-n), 0⟩` to `Z k n`. -/
private theorem reduce_c_axis_neg_n (k n : Nat) [NeZero n] (i : Fin k) :
    reduce k n (⟨fun _ => 0, singleI i (-((n : Nat) : Int)), 0⟩ : H k) = Z k n := by
  -- reduce gives z-coord = intToFin n (0 + 0 - (-1)) = intToFin n 1 = (1 : Fin n) = Z.z.
  apply X.ext
  · funext j; show intToFin n (0 : Int) = (0 : Fin n); exact intToFin_zero n
  · funext j
    show intToFin n (singleI i (-((n : Nat) : Int)) j) = (0 : Fin n)
    exact intToFin_singleI_neg_n_at k n i j
  · show intToFin n ((0 : Int) + sumFinInt k (fun _ => (0 : Int).ediv n)
        - sumFinInt k (fun j => (singleI i (-((n : Nat) : Int)) j).ediv n)) = (1 : Fin n)
    have hz0 : sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun _ => Int.zero_ediv _)
    rw [hz0, sumFinInt_singleI_neg_n_ediv k n i, Int.add_zero]
    show intToFin n ((0 : Int) - -1) = (1 : Fin n)
    rw [show ((0 : Int) - -1) = 1 from by omega]
    exact intToFin_one n

/-! ### The cyclic-period evaluation: `(evalStep d)^n = Z^{qSign d}` -/

/-- **Cyclic relator (cover image).**  In the finite quotient `X k n`,
the `n`-fold word along a single signed axis evaluates to `Z` if
`qSign d = 1` and to `invX Z` if `qSign d = -1`. -/
theorem evalWord_axis_n (k n : Nat) [NeZero n] (d : SignedAxis k) :
    evalWord k n (List.replicate n (signedAxisStep d))
      = zEpsPow k n (qSign d) := by
  rcases d with ⟨sd, axd⟩
  cases sd with
  | pos =>
    cases axd with
    | AAxis i =>
      -- signedAxisStep (pos, AAxis i) = Ap i; qSign = 1; expected Z.
      show evalWord k n (List.replicate n (Step.Ap i)) = zEpsPow k n 1
      rw [zEpsPow_one]
      rw [← reduce_evalWord, H.evalWord_replicate_Ap]
      exact reduce_a_axis_n k n i
    | CAxis i =>
      -- signedAxisStep (pos, CAxis i) = Cp i; qSign = -1; expected invX Z.
      show evalWord k n (List.replicate n (Step.Cp i)) = zEpsPow k n (-1)
      rw [zEpsPow_neg_one]
      rw [← reduce_evalWord, H.evalWord_replicate_Cp]
      exact reduce_c_axis_n k n i
  | neg =>
    cases axd with
    | AAxis i =>
      -- signedAxisStep (neg, AAxis i) = Am i; qSign = -1; expected invX Z.
      show evalWord k n (List.replicate n (Step.Am i)) = zEpsPow k n (-1)
      rw [zEpsPow_neg_one]
      rw [← reduce_evalWord, H.evalWord_replicate_Am]
      exact reduce_a_axis_neg_n k n i
    | CAxis i =>
      -- signedAxisStep (neg, CAxis i) = Cm i; qSign = 1; expected Z.
      show evalWord k n (List.replicate n (Step.Cm i)) = zEpsPow k n 1
      rw [zEpsPow_one]
      rw [← reduce_evalWord, H.evalWord_replicate_Cm]
      exact reduce_c_axis_neg_n k n i

/-! ### The commutator relation: `d * e = e * d * Z^{ε d e}` -/

/-! ### Cover-side products of two axis steps

We classify `H.evalStep s_d * H.evalStep s_e` against `H.evalStep s_e * H.evalStep s_d`
for each of the 16 combinations of (sd, axd, se, axe).

The key observation: the horizontal coordinates of the product depend only on
the *bag* of the two factors (they commute under `+`), so `LHS.a = RHS.a` and
`LHS.c = RHS.c` always.  The only difference is the central `z`-coordinate,
which differs by `Σ_j (sd.a j) · (se.c j) - Σ_j (se.a j) · (sd.c j)`.  This is
zero on `AA` and `CC` blocks (one of the c-coords or one of the a-coords is
zero); on `AC` it equals `signVal sd · signVal se · δ_{i,j}`; on `CA` it equals
`-(signVal sd · signVal se · δ_{i,j})`.  -/

private theorem H_axis_commute_a_diff_AA {k} (sd se : Sign) (id ie : Fin k) :
    (H.evalStep (signedAxisStep ((sd, Axis.AAxis id) : SignedAxis k)))
        * (H.evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)))
      = (H.evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)))
        * (H.evalStep (signedAxisStep ((sd, Axis.AAxis id) : SignedAxis k))) := by
  -- Both axes are a-axes, so all c-coords are zero, so the cross terms vanish.
  -- The horizontal coords add.  z-coords add (both 0) + zero cross.
  cases sd with
  | pos =>
    cases se with
    | pos =>
      -- H.A id * H.A ie = H.A ie * H.A id (both have c = 0, z = 0).
      apply H.ext
      · funext j
        show singleI id 1 j + singleI ie 1 j = singleI ie 1 j + singleI id 1 j
        omega
      · funext j; show (0 : Int) + 0 = 0 + 0; rfl
      · show (0 : Int) + 0 + sumFinInt k (fun j => singleI id 1 j * (0 : Int))
            = (0 : Int) + 0 + sumFinInt k (fun j => singleI ie 1 j * (0 : Int))
        rw [sumFinInt_eq_zero (fun j => Int.mul_zero _),
            sumFinInt_eq_zero (fun j => Int.mul_zero _)]
    | neg =>
      -- H.A id * H.inv (H.A ie)
      rw [show H.evalStep (signedAxisStep ((Sign.pos, Axis.AAxis id) : SignedAxis k)) = H.A id from rfl,
          show H.evalStep (signedAxisStep ((Sign.neg, Axis.AAxis ie) : SignedAxis k)) = H.inv (H.A ie) from rfl,
          H.inv_A]
      apply H.ext
      · funext j
        show singleI id 1 j + -singleI ie 1 j = -singleI ie 1 j + singleI id 1 j
        omega
      · funext j; show (0 : Int) + 0 = 0 + 0; rfl
      · show (0 : Int) + 0 + sumFinInt k (fun j => singleI id 1 j * (0 : Int))
            = (0 : Int) + 0 + sumFinInt k (fun j => -singleI ie 1 j * (0 : Int))
        rw [sumFinInt_eq_zero (fun j => Int.mul_zero _),
            sumFinInt_eq_zero (fun j => Int.mul_zero _)]
  | neg =>
    cases se with
    | pos =>
      rw [show H.evalStep (signedAxisStep ((Sign.neg, Axis.AAxis id) : SignedAxis k)) = H.inv (H.A id) from rfl,
          show H.evalStep (signedAxisStep ((Sign.pos, Axis.AAxis ie) : SignedAxis k)) = H.A ie from rfl,
          H.inv_A]
      apply H.ext
      · funext j
        show -singleI id 1 j + singleI ie 1 j = singleI ie 1 j + -singleI id 1 j
        omega
      · funext j; show (0 : Int) + 0 = 0 + 0; rfl
      · show (0 : Int) + 0 + sumFinInt k (fun j => -singleI id 1 j * (0 : Int))
            = (0 : Int) + 0 + sumFinInt k (fun j => singleI ie 1 j * (0 : Int))
        rw [sumFinInt_eq_zero (fun j => Int.mul_zero _),
            sumFinInt_eq_zero (fun j => Int.mul_zero _)]
    | neg =>
      rw [show H.evalStep (signedAxisStep ((Sign.neg, Axis.AAxis id) : SignedAxis k)) = H.inv (H.A id) from rfl,
          show H.evalStep (signedAxisStep ((Sign.neg, Axis.AAxis ie) : SignedAxis k)) = H.inv (H.A ie) from rfl,
          H.inv_A, H.inv_A]
      apply H.ext
      · funext j
        show -singleI id 1 j + -singleI ie 1 j = -singleI ie 1 j + -singleI id 1 j
        omega
      · funext j; show (0 : Int) + 0 = 0 + 0; rfl
      · show (0 : Int) + 0 + sumFinInt k (fun j => -singleI id 1 j * (0 : Int))
            = (0 : Int) + 0 + sumFinInt k (fun j => -singleI ie 1 j * (0 : Int))
        rw [sumFinInt_eq_zero (fun j => Int.mul_zero _),
            sumFinInt_eq_zero (fun j => Int.mul_zero _)]

private theorem H_axis_commute_c_diff_CC {k} (sd se : Sign) (id ie : Fin k) :
    (H.evalStep (signedAxisStep ((sd, Axis.CAxis id) : SignedAxis k)))
        * (H.evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)))
      = (H.evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)))
        * (H.evalStep (signedAxisStep ((sd, Axis.CAxis id) : SignedAxis k))) := by
  -- All a-coords are 0, so cross terms vanish.
  cases sd with
  | pos =>
    cases se with
    | pos =>
      apply H.ext
      · funext j; show (0 : Int) + 0 = 0 + 0; rfl
      · funext j
        show singleI id 1 j + singleI ie 1 j = singleI ie 1 j + singleI id 1 j
        omega
      · show (0 : Int) + 0 + sumFinInt k (fun j => (0 : Int) * singleI ie 1 j)
            = (0 : Int) + 0 + sumFinInt k (fun j => (0 : Int) * singleI id 1 j)
        rw [sumFinInt_eq_zero (fun j => Int.zero_mul _),
            sumFinInt_eq_zero (fun j => Int.zero_mul _)]
    | neg =>
      rw [show H.evalStep (signedAxisStep ((Sign.pos, Axis.CAxis id) : SignedAxis k)) = H.C id from rfl,
          show H.evalStep (signedAxisStep ((Sign.neg, Axis.CAxis ie) : SignedAxis k)) = H.inv (H.C ie) from rfl,
          H.inv_C]
      apply H.ext
      · funext j; show (0 : Int) + 0 = 0 + 0; rfl
      · funext j
        show singleI id 1 j + -singleI ie 1 j = -singleI ie 1 j + singleI id 1 j
        omega
      · show (0 : Int) + 0 + sumFinInt k (fun j => (0 : Int) * -singleI ie 1 j)
            = (0 : Int) + 0 + sumFinInt k (fun j => (0 : Int) * singleI id 1 j)
        rw [sumFinInt_eq_zero (fun j => Int.zero_mul _),
            sumFinInt_eq_zero (fun j => Int.zero_mul _)]
  | neg =>
    cases se with
    | pos =>
      rw [show H.evalStep (signedAxisStep ((Sign.neg, Axis.CAxis id) : SignedAxis k)) = H.inv (H.C id) from rfl,
          show H.evalStep (signedAxisStep ((Sign.pos, Axis.CAxis ie) : SignedAxis k)) = H.C ie from rfl,
          H.inv_C]
      apply H.ext
      · funext j; show (0 : Int) + 0 = 0 + 0; rfl
      · funext j
        show -singleI id 1 j + singleI ie 1 j = singleI ie 1 j + -singleI id 1 j
        omega
      · show (0 : Int) + 0 + sumFinInt k (fun j => (0 : Int) * singleI ie 1 j)
            = (0 : Int) + 0 + sumFinInt k (fun j => (0 : Int) * -singleI id 1 j)
        rw [sumFinInt_eq_zero (fun j => Int.zero_mul _),
            sumFinInt_eq_zero (fun j => Int.zero_mul _)]
    | neg =>
      rw [show H.evalStep (signedAxisStep ((Sign.neg, Axis.CAxis id) : SignedAxis k)) = H.inv (H.C id) from rfl,
          show H.evalStep (signedAxisStep ((Sign.neg, Axis.CAxis ie) : SignedAxis k)) = H.inv (H.C ie) from rfl,
          H.inv_C, H.inv_C]
      apply H.ext
      · funext j; show (0 : Int) + 0 = 0 + 0; rfl
      · funext j
        show -singleI id 1 j + -singleI ie 1 j = -singleI ie 1 j + -singleI id 1 j
        omega
      · show (0 : Int) + 0 + sumFinInt k (fun j => (0 : Int) * -singleI ie 1 j)
            = (0 : Int) + 0 + sumFinInt k (fun j => (0 : Int) * -singleI id 1 j)
        rw [sumFinInt_eq_zero (fun j => Int.zero_mul _),
            sumFinInt_eq_zero (fun j => Int.zero_mul _)]

/-! ### Cover-side AC and CA products

The cover product `(sd, AAxis id) * (se, CAxis ie)` has:
  * a-coord: `singleI id (signVal sd) + 0 = singleI id (signVal sd)`,
  * c-coord: `0 + singleI ie (signVal se) = singleI ie (signVal se)`,
  * z-coord: `Σ_j (signVal sd · singleI id 1 j) · (signVal se · singleI ie 1 j)`
            `= signVal sd · signVal se · Σ_j singleI id 1 j · singleI ie 1 j`
            `= signVal sd · signVal se · δ_{id,ie}`.

The cover product `(se, CAxis ie) * (sd, AAxis id)` has the same horizontal
coords (sum order doesn't matter), z-coord = 0 (since the a-side of the left
factor is zero).  Hence
  LHS = RHS multiplied by `H.Z^{signVal sd · signVal se · δ_{id,ie}}`. -/

private theorem singleI_signVal_a {k} (s : Sign) (i : Fin k) :
    ((⟨singleI i (signVal s), fun _ => 0, 0⟩ : H k))
      = (H.evalStep (signedAxisStep ((s, Axis.AAxis i) : SignedAxis k))) := by
  cases s with
  | pos =>
    show (⟨singleI i (signVal Sign.pos), fun _ => 0, 0⟩ : H k) = H.A i
    show (⟨singleI i (1 : Int), fun _ => 0, 0⟩ : H k) = H.A i
    rfl
  | neg =>
    show (⟨singleI i (signVal Sign.neg), fun _ => 0, 0⟩ : H k) = H.inv (H.A i)
    rw [H.inv_A]
    show (⟨singleI i (-1 : Int), fun _ => 0, 0⟩ : H k)
      = ⟨fun j => -singleI i 1 j, fun _ => 0, 0⟩
    apply H.ext
    · funext j
      show (if j = i then (-1 : Int) else 0) = -(if j = i then (1 : Int) else 0)
      by_cases hj : j = i
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj]; rfl
    · rfl
    · rfl

private theorem singleI_signVal_c {k} (s : Sign) (i : Fin k) :
    ((⟨fun _ => 0, singleI i (signVal s), 0⟩ : H k))
      = (H.evalStep (signedAxisStep ((s, Axis.CAxis i) : SignedAxis k))) := by
  cases s with
  | pos => rfl
  | neg =>
    show (⟨fun _ => 0, singleI i (-1 : Int), 0⟩ : H k) = H.inv (H.C i)
    rw [H.inv_C]
    apply H.ext
    · rfl
    · funext j
      show (if j = i then (-1 : Int) else 0) = -(if j = i then (1 : Int) else 0)
      by_cases hj : j = i
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj]; rfl
    · rfl

/-- Symbolic cover-side form of `H.evalStep (signedAxisStep d)` for an a-axis: `⟨singleI id (signVal sd), 0, 0⟩`. -/
private theorem H_evalStep_a {k} (s : Sign) (i : Fin k) :
    (H.evalStep (signedAxisStep ((s, Axis.AAxis i) : SignedAxis k)))
      = (⟨singleI i (signVal s), fun _ => 0, 0⟩ : H k) :=
  (singleI_signVal_a s i).symm

private theorem H_evalStep_c {k} (s : Sign) (i : Fin k) :
    (H.evalStep (signedAxisStep ((s, Axis.CAxis i) : SignedAxis k)))
      = (⟨fun _ => 0, singleI i (signVal s), 0⟩ : H k) :=
  (singleI_signVal_c s i).symm

/-- Sum of `singleI id a · singleI ie b` is `a · b · δ_{id,ie}`. -/
private theorem sumFinInt_singleI_singleI_cross {k} (id ie : Fin k) (a b : Int) :
    sumFinInt k (fun j => singleI id a j * singleI ie b j)
      = if id = ie then a * b else 0 := by
  by_cases hi : id = ie
  · subst hi
    rw [if_pos rfl]
    rw [show (fun j => singleI id a j * singleI id b j) = singleI id (a * b)
        from singleI_mul_singleI id a b]
    exact sumFinInt_singleI id (a * b)
  · rw [if_neg hi]
    apply sumFinInt_eq_zero
    intro j
    show (if j = id then a else 0) * (if j = ie then b else 0) = 0
    by_cases hj1 : j = id
    · -- j = id ≠ ie, so j ≠ ie
      have hj2 : ¬ j = ie := fun h => hi (hj1.symm.trans h)
      rw [if_pos hj1, if_neg hj2, Int.mul_zero]
    · rw [if_neg hj1, Int.zero_mul]

/-- **AC swap in the cover.**  `H.evalStep (sd,AAxis id) * H.evalStep (se,CAxis ie)`
equals `H.evalStep (se,CAxis ie) * H.evalStep (sd,AAxis id) * ⟨0, 0, signVal sd · signVal se · δ_{id,ie}⟩`. -/
private theorem H_AC_swap {k} (sd se : Sign) (id ie : Fin k) :
    (H.evalStep (signedAxisStep ((sd, Axis.AAxis id) : SignedAxis k)))
        * (H.evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)))
      = (H.evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)))
        * (H.evalStep (signedAxisStep ((sd, Axis.AAxis id) : SignedAxis k)))
        * (⟨fun _ => 0, fun _ => 0,
            if id = ie then signVal sd * signVal se else 0⟩ : H k) := by
  -- Rewrite both evalSteps to their explicit ⟨_,_,_⟩ form.
  have hLA : H.evalStep (signedAxisStep ((sd, Axis.AAxis id) : SignedAxis k))
           = (⟨singleI id (signVal sd), fun _ => 0, 0⟩ : H k) := H_evalStep_a sd id
  have hRC : H.evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k))
           = (⟨fun _ => 0, singleI ie (signVal se), 0⟩ : H k) := H_evalStep_c se ie
  rw [hLA, hRC]
  apply H.ext
  · funext j
    show singleI id (signVal sd) j + 0 = (0 + singleI id (signVal sd) j) + 0
    omega
  · funext j
    show (0 : Int) + singleI ie (signVal se) j = (singleI ie (signVal se) j + 0) + 0
    omega
  · show (0 : Int) + 0
            + sumFinInt k (fun j => singleI id (signVal sd) j * singleI ie (signVal se) j)
        = ((0 : Int) + 0 + sumFinInt k (fun j => (0 : Int) * (0 : Int))
            + (if id = ie then signVal sd * signVal se else 0))
          + sumFinInt k (fun j => ((0 : Int) + singleI id (signVal sd) j) * (0 : Int))
    rw [sumFinInt_singleI_singleI_cross id ie (signVal sd) (signVal se)]
    rw [sumFinInt_eq_zero (fun j => Int.zero_mul _),
        sumFinInt_eq_zero (fun j => Int.mul_zero _)]
    omega

/-- **CA swap in the cover.** -/
private theorem H_CA_swap {k} (sd se : Sign) (id ie : Fin k) :
    (H.evalStep (signedAxisStep ((sd, Axis.CAxis id) : SignedAxis k)))
        * (H.evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)))
      = (H.evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)))
        * (H.evalStep (signedAxisStep ((sd, Axis.CAxis id) : SignedAxis k)))
        * (⟨fun _ => 0, fun _ => 0,
            if ie = id then -(signVal sd * signVal se) else 0⟩ : H k) := by
  have hLC : H.evalStep (signedAxisStep ((sd, Axis.CAxis id) : SignedAxis k))
           = (⟨fun _ => 0, singleI id (signVal sd), 0⟩ : H k) := H_evalStep_c sd id
  have hRA : H.evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k))
           = (⟨singleI ie (signVal se), fun _ => 0, 0⟩ : H k) := H_evalStep_a se ie
  rw [hLC, hRA]
  apply H.ext
  · funext j
    show (0 : Int) + singleI ie (signVal se) j = (singleI ie (signVal se) j + 0) + 0
    omega
  · funext j
    show singleI id (signVal sd) j + 0 = (0 + singleI id (signVal sd) j) + 0
    omega
  · -- LHS = (⟨0, singleI id (signVal sd), 0⟩ * ⟨singleI ie (signVal se), 0, 0⟩).z
    --     = 0 + 0 + Σ_j 0 · 0 = 0.
    -- RHS = ((⟨singleI ie, 0, 0⟩ * ⟨0, singleI id, 0⟩) * ⟨0, 0, ε⟩).z
    --     = ((0 + 0 + Σ_j singleI ie · singleI id) + ε) + Σ_j (singleI ie + 0) · 0
    --     = signVal se · signVal sd · δ + ε.
    show (0 : Int) + 0
            + sumFinInt k (fun j => (0 : Int) * (0 : Int))
        = ((0 : Int) + 0 + sumFinInt k (fun j => singleI ie (signVal se) j * singleI id (signVal sd) j)
            + (if ie = id then -(signVal sd * signVal se) else 0))
          + sumFinInt k (fun j => (singleI ie (signVal se) j + (0 : Int)) * (0 : Int))
    rw [sumFinInt_singleI_singleI_cross ie id (signVal se) (signVal sd)]
    rw [sumFinInt_eq_zero (fun j => Int.zero_mul _),
        sumFinInt_eq_zero (fun j => Int.mul_zero _)]
    by_cases hie : ie = id
    · rw [if_pos hie, if_pos hie]
      rw [Int.mul_comm (signVal se) (signVal sd)]
      omega
    · rw [if_neg hie, if_neg hie]; omega

/-! ### Reductions of `⟨0, 0, e⟩` to `zEpsPow e` for `e ∈ {-1, 0, 1}` -/

private theorem reduce_pure_z_zero (k n : Nat) [NeZero n] :
    reduce k n (⟨fun _ => 0, fun _ => 0, (0 : Int)⟩ : H k) = (1 : X k n) := by
  show reduce k n (1 : H k) = (1 : X k n)
  exact reduce_one k n

private theorem reduce_pure_z_one (k n : Nat) [NeZero n] :
    reduce k n (⟨fun _ => 0, fun _ => 0, (1 : Int)⟩ : H k) = Z k n := by
  show reduce k n (H.Z k) = Z k n
  exact reduce_Z k n

private theorem reduce_pure_z_neg_one (k n : Nat) [NeZero n] :
    reduce k n (⟨fun _ => 0, fun _ => 0, (-1 : Int)⟩ : H k) = invX k n (Z k n) := by
  rw [show (⟨fun _ => 0, fun _ => 0, (-1 : Int)⟩ : H k) = H.inv (H.Z k) from by
        rw [H.inv_Z]]
  rw [reduce_inv, reduce_Z]

/-- The reduction of a pure central element `⟨0, 0, e⟩` for `e ∈ {-1, 0, 1}`
matches `zEpsPow`. -/
private theorem reduce_pure_central (k n : Nat) [NeZero n] (e : Int) (he : e = 0 ∨ e = 1 ∨ e = -1) :
    reduce k n (⟨fun _ => 0, fun _ => 0, e⟩ : H k) = zEpsPow k n e := by
  rcases he with h | h | h
  · subst h; rw [zEpsPow_zero]; exact reduce_pure_z_zero k n
  · subst h; rw [zEpsPow_one]; exact reduce_pure_z_one k n
  · subst h; rw [zEpsPow_neg_one]; exact reduce_pure_z_neg_one k n

/-! ### The commutator relation: `d * e = e * d * zEpsPow (ε d e)` -/

/-- Helper: `reduce` of `H.evalStep s` is `evalStep s`. -/
private theorem reduce_H_evalStep_signedAxis (k n : Nat) [NeZero n] (d : SignedAxis k) :
    reduce k n (H.evalStep (signedAxisStep d)) = evalStep (signedAxisStep d) :=
  reduce_evalStep k n (signedAxisStep d)

/-- **Commutator relation.**  For any two signed axes `d`, `e`, the products
`evalStep s_d * evalStep s_e` and `evalStep s_e * evalStep s_d` differ by the
central element `zEpsPow k n (ε d e)`. -/
theorem commute_epsilon_relation (k n : Nat) [NeZero n] (d e : SignedAxis k) :
    evalStep (signedAxisStep d) * evalStep (signedAxisStep e)
      = evalStep (signedAxisStep e) * evalStep (signedAxisStep d)
        * zEpsPow k n (epsilon d e) := by
  rcases d with ⟨sd, axd⟩
  rcases e with ⟨se, axe⟩
  cases axd with
  | AAxis id =>
    cases axe with
    | AAxis ie =>
      -- AA: ε = 0, commute, RHS extra = 1.
      rw [epsilon_AAxis_AAxis, zEpsPow_zero, mul_one_X]
      -- LHS = RHS by AA commutation in the cover.
      have hH := H_axis_commute_a_diff_AA sd se id ie
      -- Reduce both sides.
      have := congrArg (reduce k n) hH
      rw [reduce_mul, reduce_mul, reduce_H_evalStep_signedAxis, reduce_H_evalStep_signedAxis] at this
      exact this
    | CAxis ie =>
      -- AC: ε = if id = ie then signVal sd · signVal se else 0.
      rw [epsilon_AAxis_CAxis]
      have hH := H_AC_swap sd se id ie
      have := congrArg (reduce k n) hH
      rw [reduce_mul, reduce_H_evalStep_signedAxis, reduce_H_evalStep_signedAxis] at this
      rw [reduce_mul, reduce_mul, reduce_H_evalStep_signedAxis, reduce_H_evalStep_signedAxis] at this
      rw [this]
      -- Now show `reduce ⟨0, 0, if id=ie then signVal sd * signVal se else 0⟩ = zEpsPow k n ...`.
      congr 1
      apply reduce_pure_central
      by_cases hid : id = ie
      · rw [if_pos hid]
        -- signVal sd * signVal se ∈ {-1, 1}: case-split on signs.
        cases sd with
        | pos =>
          cases se with
          | pos => right; left; rfl
          | neg => right; right; rfl
        | neg =>
          cases se with
          | pos => right; right; rfl
          | neg => right; left; rfl
      · rw [if_neg hid]; left; rfl
  | CAxis id =>
    cases axe with
    | AAxis ie =>
      -- CA: ε = if id = ie then -(signVal sd * signVal se) else 0.
      rw [epsilon_CAxis_AAxis]
      have hH := H_CA_swap sd se id ie
      have := congrArg (reduce k n) hH
      rw [reduce_mul, reduce_H_evalStep_signedAxis, reduce_H_evalStep_signedAxis] at this
      rw [reduce_mul, reduce_mul, reduce_H_evalStep_signedAxis, reduce_H_evalStep_signedAxis] at this
      -- Convert the `ie = id` condition in this to `id = ie`.
      have hcond : (if ie = id then -(signVal sd * signVal se) else 0)
                 = (if id = ie then -(signVal sd * signVal se) else 0) := by
        by_cases hid : id = ie
        · rw [if_pos hid, if_pos hid.symm]
        · have hie : ¬ ie = id := fun h => hid h.symm
          rw [if_neg hid, if_neg hie]
      rw [hcond] at this
      rw [this]
      congr 1
      apply reduce_pure_central
      by_cases hid : id = ie
      · rw [if_pos hid]
        cases sd with
        | pos =>
          cases se with
          | pos => right; right; show -(1 * 1) = -1; omega
          | neg => right; left; show -(1 * -1) = 1; omega
        | neg =>
          cases se with
          | pos => right; left; show -(-1 * 1) = 1; omega
          | neg => right; right; show -(-1 * -1) = -1; omega
      · rw [if_neg hid]; left; rfl
    | CAxis ie =>
      rw [epsilon_CAxis_CAxis, zEpsPow_zero, mul_one_X]
      have hH := H_axis_commute_c_diff_CC sd se id ie
      have := congrArg (reduce k n) hH
      rw [reduce_mul, reduce_mul, reduce_H_evalStep_signedAxis, reduce_H_evalStep_signedAxis] at this
      exact this

end Extraspecial
