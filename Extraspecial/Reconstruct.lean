/-
# Extraspecial.Reconstruct — single-step projection-pinning (packet 9b)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

This packet is the rank-`k` analogue of the rank-1 `black_neighbor_eq_of_proj`
(`Heisenberg/Reconstruct.lean`).  It proves that, at `n ≥ 5`, a black neighbour
of `p` is uniquely pinned by its torus projection:

  * `torusStep_injective_step_at` — the meaty helper.  At a fixed torus point
    `v`, the four kinds of step (`Ap` / `Am` / `Cp` / `Cm` for each `i : Fin k`)
    move `v` to distinct torus points.  We reduce to `signedAxisPoint_inj`
    (from `TorusRigidity`) via the bijection `toSignedAxis : Step k → SignedAxis k`.

  * `black_neighbor_eq_of_proj` — the primary single-step pinning theorem.  If
    `q` is black-adjacent to `p` and `projT q = torusStep s (projT p)`, then
    `q = p * evalStep s`.

  * `black_neighbor_eq_of_proj'` — the convenience variant matching against an
    explicit candidate `r = p * evalStep s`.

The next packet (9c) will use this single-step pinning to reconstruct multi-step
words on a diagonal.
-/

import Extraspecial.EpsilonQ

namespace Extraspecial

/-! ### Step ↔ SignedAxis bijection -/

/-- The signed axis corresponding to a directed black generator.  This is the
inverse of `signedAxisStep` (proved as `signedAxisStep_toSignedAxis` below). -/
def toSignedAxis {k : Nat} : Step k → SignedAxis k
  | Step.Ap i => (Sign.pos, Axis.AAxis i)
  | Step.Am i => (Sign.neg, Axis.AAxis i)
  | Step.Cp i => (Sign.pos, Axis.CAxis i)
  | Step.Cm i => (Sign.neg, Axis.CAxis i)

/-- `signedAxisStep` is a left inverse of `toSignedAxis`. -/
theorem signedAxisStep_toSignedAxis {k : Nat} (s : Step k) :
    signedAxisStep (toSignedAxis s) = s := by
  cases s <;> rfl

/-- `toSignedAxis` is injective (via the left inverse `signedAxisStep`). -/
theorem toSignedAxis_injective {k : Nat} :
    Function.Injective (toSignedAxis (k := k)) := by
  intro s t h
  have hs : signedAxisStep (toSignedAxis s) = signedAxisStep (toSignedAxis t) :=
    congrArg signedAxisStep h
  rw [signedAxisStep_toSignedAxis, signedAxisStep_toSignedAxis] at hs
  exact hs

/-- `projT (evalStep s) = signedAxisPoint (toSignedAxis s)`.  Direct case split:
each of the four `Step` constructors matches a `signedAxisPoint_*` formula. -/
theorem projT_evalStep_eq_signedAxisPoint
    {k n : Nat} [NeZero n] (s : Step k) :
    projT (evalStep s : X k n) = signedAxisPoint (toSignedAxis s) := by
  cases s with
  | Ap i =>
    show projT (evalStep (Step.Ap i) : X k n) =
      signedAxisPoint ((Sign.pos, Axis.AAxis i) : SignedAxis k)
    rw [signedAxisPoint_AAxis_pos]
    apply Prod.ext
    · funext j
      show (evalStep (Step.Ap i) : X k n).a j = single i (1 : Fin n) j
      rw [evalStep_Ap_a]
    · funext j
      show (evalStep (Step.Ap i) : X k n).c j = 0
      rw [evalStep_Ap_c]
  | Am i =>
    show projT (evalStep (Step.Am i) : X k n) =
      signedAxisPoint ((Sign.neg, Axis.AAxis i) : SignedAxis k)
    rw [signedAxisPoint_AAxis_neg]
    apply Prod.ext
    · funext j
      show (evalStep (Step.Am i) : X k n).a j = single i (negFin n) j
      rw [evalStep_Am_a]
    · funext j
      show (evalStep (Step.Am i) : X k n).c j = 0
      rw [evalStep_Am_c]
  | Cp i =>
    show projT (evalStep (Step.Cp i) : X k n) =
      signedAxisPoint ((Sign.pos, Axis.CAxis i) : SignedAxis k)
    rw [signedAxisPoint_CAxis_pos]
    apply Prod.ext
    · funext j
      show (evalStep (Step.Cp i) : X k n).a j = 0
      rw [evalStep_Cp_a]
    · funext j
      show (evalStep (Step.Cp i) : X k n).c j = single i (1 : Fin n) j
      rw [evalStep_Cp_c]
  | Cm i =>
    show projT (evalStep (Step.Cm i) : X k n) =
      signedAxisPoint ((Sign.neg, Axis.CAxis i) : SignedAxis k)
    rw [signedAxisPoint_CAxis_neg]
    apply Prod.ext
    · funext j
      show (evalStep (Step.Cm i) : X k n).a j = 0
      rw [evalStep_Cm_a]
    · funext j
      show (evalStep (Step.Cm i) : X k n).c j = single i (negFin n) j
      rw [evalStep_Cm_c]

/-! ### `Fin n` left-cancellation helper

Single fact used by `torusStep_injective_step_at` to strip a common torus base
from the equation `v + x = v + y` coordinatewise.  We do not introduce a general
`AddGroup` structure on `Fin n`; this is just the explicit modular cancellation. -/

private theorem fin_add_left_cancel_of {n : Nat} [NeZero n] (a : Fin n) {b c : Fin n}
    (h : a + b = a + c) : b = c := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hv : (a + b).val = (a + c).val := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_add] at hv
  -- hv : (a.val + b.val) % n = (a.val + c.val) % n
  rcases Nat.lt_or_ge (a.val + b.val) n with hbn | hbn
  · rw [Nat.mod_eq_of_lt hbn] at hv
    rcases Nat.lt_or_ge (a.val + c.val) n with hcn | hcn
    · rw [Nat.mod_eq_of_lt hcn] at hv; omega
    · -- a.val + c.val ≥ n; rewrite as n + r where r < n.
      have hkey : a.val + c.val = n + (a.val + c.val - n) := by omega
      have hrlt : a.val + c.val - n < n := by omega
      rw [hkey, Nat.add_mod_left, Nat.mod_eq_of_lt hrlt] at hv
      omega
  · have hkey : a.val + b.val = n + (a.val + b.val - n) := by omega
    have hrlt : a.val + b.val - n < n := by omega
    rw [hkey, Nat.add_mod_left, Nat.mod_eq_of_lt hrlt] at hv
    rcases Nat.lt_or_ge (a.val + c.val) n with hcn | hcn
    · rw [Nat.mod_eq_of_lt hcn] at hv; omega
    · have hkey2 : a.val + c.val = n + (a.val + c.val - n) := by omega
      have hrlt2 : a.val + c.val - n < n := by omega
      rw [hkey2, Nat.add_mod_left, Nat.mod_eq_of_lt hrlt2] at hv
      omega

/-! ### T1 — single-step injectivity at a fixed torus point -/

/-- **Step-at-`v` injectivity.**  At a fixed torus point `v`, different steps
land at different places.  Proof: cancel `v` pointwise (via
`fin_add_left_cancel_of`) to reduce to `projT (evalStep s) = projT (evalStep t)`,
then use `projT_evalStep_signedAxis` to rewrite both sides as `signedAxisPoint`
of the corresponding signed axes, and finish with `signedAxisPoint_inj`. -/
theorem torusStep_injective_step_at
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) (v : Torus k n) :
    Function.Injective (fun s : Step k => torusStep s v) := by
  intro s t h
  -- Unpack: h says torusStep s v = torusStep t v, i.e., for all j the .a and .c
  -- shifts agree pointwise after adding v.
  -- Extract .a and .c components.
  have ha_eq : ∀ j, v.1 j + (evalStep s : X k n).a j = v.1 j + (evalStep t).a j := by
    intro j
    have := congrArg Prod.fst h
    exact congrFun this j
  have hc_eq : ∀ j, v.2 j + (evalStep s : X k n).c j = v.2 j + (evalStep t).c j := by
    intro j
    have := congrArg Prod.snd h
    exact congrFun this j
  -- Cancel v pointwise on each side.
  have ha_eq' : ∀ j, (evalStep s : X k n).a j = (evalStep t).a j := fun j =>
    fin_add_left_cancel_of (v.1 j) (ha_eq j)
  have hc_eq' : ∀ j, (evalStep s : X k n).c j = (evalStep t).c j := fun j =>
    fin_add_left_cancel_of (v.2 j) (hc_eq j)
  -- Repackage as projT equality.
  have hproj : projT (evalStep s : X k n) = projT (evalStep t : X k n) := by
    apply Prod.ext
    · funext j; exact ha_eq' j
    · funext j; exact hc_eq' j
  -- Convert to signedAxisPoint via projT_evalStep_eq_signedAxisPoint.
  have hsax_eq :
      (signedAxisPoint (toSignedAxis s) : Torus k n)
        = signedAxisPoint (toSignedAxis t) := by
    rw [← projT_evalStep_eq_signedAxisPoint (n := n) s,
        ← projT_evalStep_eq_signedAxisPoint (n := n) t]
    exact hproj
  -- signedAxisPoint_inj gives toSignedAxis s = toSignedAxis t.
  have htoSA : toSignedAxis s = toSignedAxis t := signedAxisPoint_inj hn hsax_eq
  -- toSignedAxis is injective.
  exact toSignedAxis_injective htoSA

/-! ### T2 — primary single-step projection pinning -/

/-- **Single-step projection pinning** (`n ≥ 5`).  If `q` is a black neighbour of
`p` and the torus projection of `q` matches the candidate translate
`torusStep s (projT p)`, then `q = p * evalStep s`.

`hblack` supplies some step `t` with `q = p * evalStep t`; project via
`projT_mul_evalStep` to get `projT q = torusStep t (projT p)`.  Combined with
`hproj`, `torusStep_injective_step_at` forces `s = t`, finishing. -/
theorem black_neighbor_eq_of_proj
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    {p q : X k n} {s : Step k}
    (hblack : blackAdjP k n p q)
    (hproj : projT q = torusStep s (projT p)) :
    q = p * evalStep s := by
  obtain ⟨t, ht⟩ := hblack
  -- From ht: q = p * evalStep t.  Project: projT q = torusStep t (projT p).
  have hprojt : projT q = torusStep t (projT p) := by
    rw [ht]; exact projT_mul_evalStep p t
  -- Combined: torusStep s (projT p) = torusStep t (projT p).
  have hstep_eq : torusStep s (projT p) = torusStep t (projT p) := by
    rw [← hproj]; exact hprojt
  -- Step-at-v injectivity forces s = t.
  have hst : s = t :=
    torusStep_injective_step_at hn (projT p) hstep_eq
  -- Conclude.
  rw [hst, ht]

/-! ### T3 — convenience variant: pinning against an explicit candidate -/

/-- **Convenience variant.**  If `q` is a black neighbour of `p`, `r` is the
candidate translate `p * evalStep s`, and `q` and `r` agree on the torus, then
`q = r`.  Pure repackaging of `black_neighbor_eq_of_proj`. -/
theorem black_neighbor_eq_of_proj'
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    {p q r : X k n} {s : Step k}
    (hblack : blackAdjP k n p q)
    (hr : r = p * evalStep s)
    (hproj : projT q = projT r) :
    q = r := by
  -- Rewrite projT r via projT_mul_evalStep.
  have hprojr : projT r = torusStep s (projT p) := by
    rw [hr]; exact projT_mul_evalStep p s
  have hprojq : projT q = torusStep s (projT p) := by
    rw [hproj]; exact hprojr
  have := black_neighbor_eq_of_proj hn hblack hprojq
  rw [this, hr]

end Extraspecial
