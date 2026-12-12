/-
# Extraspecial.TorusRigidity — axis / direction API on the torus (packet 8d-1)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

This packet introduces the *axis / signed-axis* layer on the torus.  A directed
black generator `Step k` always points along one of the `2k` undirected axes —
the `k` `a`-axes `AAxis i` (where `Ap i` / `Am i` live) and the `k` `c`-axes
`CAxis i` (where `Cp i` / `Cm i` live) — together with a sign `pos` / `neg`.
We package this as `SignedAxis k := Sign × Axis k`, with conversion
`signedAxisStep : SignedAxis k → Step k`.  The corresponding torus point is
`signedAxisPoint d := torusStep (signedAxisStep d) (torusZero k n)`, i.e. the
single-step image of the origin.  An involution `opposite` flips the sign
(same axis) and pairs each signed axis with its opposite.

This packet is **definitions and coordinate lemmas only**.  It does not classify
the torus neighbours of `torusZero` (that is packet 8d-2) and does not introduce
a torus-automorphism structure (that is packet 8d-3).
-/

import Extraspecial.TorusMap

namespace Extraspecial

/-! ### The axis / sign / signed-axis types -/

/-- An *undirected axis* of the rank-`k` torus: either an `a`-axis `AAxis i`
or a `c`-axis `CAxis i`, for some block index `i : Fin k`.  There are `2k`
such axes. -/
inductive Axis (k : Nat) : Type
  | AAxis : Fin k → Axis k
  | CAxis : Fin k → Axis k
  deriving DecidableEq

/-- A *sign* attached to a signed axis.  `pos` corresponds to `Ap`/`Cp`
(positive generator); `neg` corresponds to `Am`/`Cm` (inverse generator). -/
inductive Sign : Type
  | pos : Sign
  | neg : Sign
  deriving DecidableEq

/-- A *signed axis* of the rank-`k` torus: a sign together with an undirected
axis.  There are `4k` signed axes, in bijection with the `4k` directed black
generators `Step k`.  See `signedAxisStep`. -/
abbrev SignedAxis (k : Nat) : Type := Sign × Axis k

/-! ### Conversion to a directed black generator -/

/-- The directed black generator `Step k` corresponding to a signed axis.
This is the obvious bijection: `(pos, AAxis i) ↦ Ap i`, `(neg, AAxis i) ↦ Am i`,
`(pos, CAxis i) ↦ Cp i`, `(neg, CAxis i) ↦ Cm i`. -/
def signedAxisStep {k : Nat} : SignedAxis k → Step k
  | (Sign.pos, Axis.AAxis i) => Step.Ap i
  | (Sign.neg, Axis.AAxis i) => Step.Am i
  | (Sign.pos, Axis.CAxis i) => Step.Cp i
  | (Sign.neg, Axis.CAxis i) => Step.Cm i

/-! ### The torus point at a signed axis -/

/-- The torus point reached from the origin by one directed step along the
signed axis `d`.  Equivalently, the `projT` image of `evalStep (signedAxisStep
d)` (see `projT_evalStep_signedAxis`).  These `4k` points are exactly the
non-zero `torusAdj`-neighbours of `torusZero` (the classification will be
established in packet 8d-2). -/
def signedAxisPoint {k n : Nat} [NeZero n] (d : SignedAxis k) : Torus k n :=
  torusStep (signedAxisStep d) (torusZero k n)

/-! ### The sign-flipping involution -/

/-- Flip the sign of a signed axis (same axis).  This is the involution that
pairs each signed axis with its opposite. -/
def opposite {k : Nat} : SignedAxis k → SignedAxis k
  | (Sign.pos, ax) => (Sign.neg, ax)
  | (Sign.neg, ax) => (Sign.pos, ax)

/-- `opposite` preserves the underlying undirected axis. -/
@[simp] theorem axis_opposite {k : Nat} (d : SignedAxis k) :
    (opposite d).2 = d.2 := by
  rcases d with ⟨s, ax⟩
  cases s <;> rfl

/-- `opposite` is an involution. -/
@[simp] theorem opposite_opposite {k : Nat} (d : SignedAxis k) :
    opposite (opposite d) = d := by
  rcases d with ⟨s, ax⟩
  cases s <;> rfl

/-- Two signed axes share the same underlying undirected axis. -/
def sameAxis {k : Nat} (d e : SignedAxis k) : Prop := d.2 = e.2

/-- `d` and `opposite d` always share the same undirected axis. -/
theorem sameAxis_opposite {k : Nat} (d : SignedAxis k) : sameAxis d (opposite d) := by
  unfold sameAxis; rw [axis_opposite]

/-! ### `Fin n` representation of `-1` -/

/-- The image of `-1 : Int` in `Fin n` (i.e., `n-1` when `n ≥ 1`).  This is the
coefficient produced by `Am i` / `Cm i` along their axis in `X k n`. -/
def negFin (n : Nat) [NeZero n] : Fin n := intToFin n (-1)

/-- Cover-side computation: `intToFin n (-((1 : Fin n).val : Int)) = negFin n`.
Used to identify the `Am`/`Cm` axis coordinate. -/
private theorem intToFin_neg_one_eq_negFin (n : Nat) [NeZero n] :
    intToFin n (-(((1 : Fin n).val : Int))) = negFin n := by
  -- Compare `(intToFin n _).val : Int` on both sides via `intToFin_val_int`.
  have hpos : 0 < n := pos_of_neZero n
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · -- n = 1: both sides forced to `(0 : Fin 1)`.
    have hn : n = 1 := by omega
    subst hn
    rfl
  · -- n ≥ 2: `(1 : Fin n).val = 1`, and we can identify the LHS with `intToFin n (-1) = negFin n`.
    have hv : (1 : Fin n).val = 1 := by
      show 1 % n = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hcast : (((1 : Fin n).val : Int)) = (1 : Int) := by
      rw [hv]; rfl
    rw [hcast]
    rfl

/-! ### Coordinate of `(evalStep s).a` / `(evalStep s).c` at each step -/

/-- `Ap i`: the `a`-coordinate is `single i 1`. -/
theorem evalStep_Ap_a {k n : Nat} [NeZero n] (i : Fin k) :
    (evalStep (Step.Ap i) : X k n).a = single i (1 : Fin n) := rfl

/-- `Ap i`: the `c`-coordinate is constant zero. -/
theorem evalStep_Ap_c {k n : Nat} [NeZero n] (i : Fin k) :
    (evalStep (Step.Ap i) : X k n).c = (fun _ => (0 : Fin n)) := rfl

/-- `Cp i`: the `a`-coordinate is constant zero. -/
theorem evalStep_Cp_a {k n : Nat} [NeZero n] (i : Fin k) :
    (evalStep (Step.Cp i) : X k n).a = (fun _ => (0 : Fin n)) := rfl

/-- `Cp i`: the `c`-coordinate is `single i 1`. -/
theorem evalStep_Cp_c {k n : Nat} [NeZero n] (i : Fin k) :
    (evalStep (Step.Cp i) : X k n).c = single i (1 : Fin n) := rfl

/-- `Am i`: the `a`-coordinate is `single i (negFin n)`.
Computed via `reduce ∘ H.inv ∘ lift`: the `a`-coordinate of `H.inv (lift (A i))`
is `-(single i 1 j)` as an `Int`, and `intToFin n` of `-(if j=i then 1 else 0)`
is `if j=i then negFin n else 0`. -/
theorem evalStep_Am_a {k n : Nat} [NeZero n] (i : Fin k) :
    (evalStep (Step.Am i) : X k n).a = single i (negFin n) := by
  funext j
  -- `evalStep (Am i) = invX k n (A i) = reduce k n (H.inv (lift (A i)))`.
  show intToFin n (-(((A i).a j).val : Int)) = single i (negFin n) j
  -- `(A i).a j = single i 1 j` in `Fin n`.
  show intToFin n (-((single i (1 : Fin n) j).val : Int)) = single i (negFin n) j
  by_cases hj : j = i
  · -- `j = i`: LHS = `intToFin n (-((1 : Fin n).val : Int)) = negFin n`; RHS = `negFin n`.
    have hsL : single i (1 : Fin n) j = (1 : Fin n) := by
      show (if j = i then (1 : Fin n) else 0) = (1 : Fin n)
      rw [if_pos hj]
    have hsR : single i (negFin n) j = negFin n := by
      show (if j = i then negFin n else 0) = negFin n
      rw [if_pos hj]
    rw [hsL, hsR]
    exact intToFin_neg_one_eq_negFin n
  · -- `j ≠ i`: both sides reduce to `0`.
    have hsL : single i (1 : Fin n) j = (0 : Fin n) := by
      show (if j = i then (1 : Fin n) else 0) = (0 : Fin n)
      rw [if_neg hj]
    have hsR : single i (negFin n) j = (0 : Fin n) := by
      show (if j = i then negFin n else 0) = (0 : Fin n)
      rw [if_neg hj]
    rw [hsL, hsR]
    show intToFin n (-((0 : Fin n).val : Int)) = (0 : Fin n)
    show intToFin n (-((0 : Nat) : Int)) = (0 : Fin n)
    show intToFin n (- (0 : Int)) = (0 : Fin n)
    exact intToFin_zero n

/-- `Am i`: the `c`-coordinate is constant zero. -/
theorem evalStep_Am_c {k n : Nat} [NeZero n] (i : Fin k) :
    (evalStep (Step.Am i) : X k n).c = (fun _ => (0 : Fin n)) := by
  funext j
  show intToFin n (-(((A i).c j).val : Int)) = (0 : Fin n)
  show intToFin n (-(((0 : Fin n)).val : Int)) = (0 : Fin n)
  show intToFin n (-((0 : Nat) : Int)) = (0 : Fin n)
  show intToFin n (- (0 : Int)) = (0 : Fin n)
  exact intToFin_zero n

/-- `Cm i`: the `a`-coordinate is constant zero. -/
theorem evalStep_Cm_a {k n : Nat} [NeZero n] (i : Fin k) :
    (evalStep (Step.Cm i) : X k n).a = (fun _ => (0 : Fin n)) := by
  funext j
  show intToFin n (-(((C i).a j).val : Int)) = (0 : Fin n)
  show intToFin n (-(((0 : Fin n)).val : Int)) = (0 : Fin n)
  show intToFin n (- (0 : Int)) = (0 : Fin n)
  exact intToFin_zero n

/-- `Cm i`: the `c`-coordinate is `single i (negFin n)`. -/
theorem evalStep_Cm_c {k n : Nat} [NeZero n] (i : Fin k) :
    (evalStep (Step.Cm i) : X k n).c = single i (negFin n) := by
  funext j
  show intToFin n (-(((C i).c j).val : Int)) = single i (negFin n) j
  show intToFin n (-((single i (1 : Fin n) j).val : Int)) = single i (negFin n) j
  by_cases hj : j = i
  · have hsL : single i (1 : Fin n) j = (1 : Fin n) := by
      show (if j = i then (1 : Fin n) else 0) = (1 : Fin n)
      rw [if_pos hj]
    have hsR : single i (negFin n) j = negFin n := by
      show (if j = i then negFin n else 0) = negFin n
      rw [if_pos hj]
    rw [hsL, hsR]
    exact intToFin_neg_one_eq_negFin n
  · have hsL : single i (1 : Fin n) j = (0 : Fin n) := by
      show (if j = i then (1 : Fin n) else 0) = (0 : Fin n)
      rw [if_neg hj]
    have hsR : single i (negFin n) j = (0 : Fin n) := by
      show (if j = i then negFin n else 0) = (0 : Fin n)
      rw [if_neg hj]
    rw [hsL, hsR]
    show intToFin n (-((0 : Fin n).val : Int)) = (0 : Fin n)
    show intToFin n (- (0 : Int)) = (0 : Fin n)
    exact intToFin_zero n

/-! ### The four signed-axis coordinate identities -/

/-- `signedAxisPoint (pos, AAxis i)` is `(single i 1, 0)`. -/
theorem signedAxisPoint_AAxis_pos {k n : Nat} [NeZero n] (i : Fin k) :
    signedAxisPoint ((Sign.pos, Axis.AAxis i) : SignedAxis k) =
      ((single i (1 : Fin n)), (fun _ => (0 : Fin n))) := by
  apply Prod.ext
  · funext j
    show (0 : Fin n) + (evalStep (Step.Ap i)).a j = single i (1 : Fin n) j
    rw [evalStep_Ap_a]; exact Fin.zero_add _
  · funext j
    show (0 : Fin n) + (evalStep (Step.Ap i)).c j = 0
    rw [evalStep_Ap_c]; exact Fin.zero_add _

/-- `signedAxisPoint (neg, AAxis i)` is `(single i (negFin n), 0)`. -/
theorem signedAxisPoint_AAxis_neg {k n : Nat} [NeZero n] (i : Fin k) :
    signedAxisPoint ((Sign.neg, Axis.AAxis i) : SignedAxis k) =
      ((single i (negFin n)), (fun _ => (0 : Fin n))) := by
  apply Prod.ext
  · funext j
    show (0 : Fin n) + (evalStep (Step.Am i)).a j = single i (negFin n) j
    rw [evalStep_Am_a]; exact Fin.zero_add _
  · funext j
    show (0 : Fin n) + (evalStep (Step.Am i)).c j = 0
    rw [evalStep_Am_c]; exact Fin.zero_add _

/-- `signedAxisPoint (pos, CAxis i)` is `(0, single i 1)`. -/
theorem signedAxisPoint_CAxis_pos {k n : Nat} [NeZero n] (i : Fin k) :
    signedAxisPoint ((Sign.pos, Axis.CAxis i) : SignedAxis k) =
      ((fun _ => (0 : Fin n)), (single i (1 : Fin n))) := by
  apply Prod.ext
  · funext j
    show (0 : Fin n) + (evalStep (Step.Cp i)).a j = 0
    rw [evalStep_Cp_a]; exact Fin.zero_add _
  · funext j
    show (0 : Fin n) + (evalStep (Step.Cp i)).c j = single i (1 : Fin n) j
    rw [evalStep_Cp_c]; exact Fin.zero_add _

/-- `signedAxisPoint (neg, CAxis i)` is `(0, single i (negFin n))`. -/
theorem signedAxisPoint_CAxis_neg {k n : Nat} [NeZero n] (i : Fin k) :
    signedAxisPoint ((Sign.neg, Axis.CAxis i) : SignedAxis k) =
      ((fun _ => (0 : Fin n)), (single i (negFin n))) := by
  apply Prod.ext
  · funext j
    show (0 : Fin n) + (evalStep (Step.Cm i)).a j = 0
    rw [evalStep_Cm_a]; exact Fin.zero_add _
  · funext j
    show (0 : Fin n) + (evalStep (Step.Cm i)).c j = single i (negFin n) j
    rw [evalStep_Cm_c]; exact Fin.zero_add _

/-! ### `projT` of `evalStep (signedAxisStep d)` -/

/-- `projT (evalStep (signedAxisStep d)) = signedAxisPoint d` for every signed
axis `d`.  Both sides are pairs of `Fin n` functions; the LHS just packages the
horizontal coordinates of `evalStep`, and the RHS is the same thing with a
prepended `0 +` that is killed by `Fin.zero_add`. -/
theorem projT_evalStep_signedAxis {k n : Nat} [NeZero n] (d : SignedAxis k) :
    projT (evalStep (signedAxisStep d) : X k n) = signedAxisPoint d := by
  -- Cases on `d`; each reduces `signedAxisStep` to its concrete `Step` and
  -- matches the corresponding `signedAxisPoint_*` lemma.
  rcases d with ⟨s, ax⟩
  cases s with
  | pos =>
    cases ax with
    | AAxis i =>
      -- LHS: `projT (evalStep (Ap i)) = ((Ap i).a, (Ap i).c) = (single i 1, 0)`.
      -- RHS: by `signedAxisPoint_AAxis_pos`.
      rw [signedAxisPoint_AAxis_pos]
      apply Prod.ext
      · funext j
        show (evalStep (Step.Ap i) : X k n).a j = single i (1 : Fin n) j
        rw [evalStep_Ap_a]
      · funext j
        show (evalStep (Step.Ap i) : X k n).c j = 0
        rw [evalStep_Ap_c]
    | CAxis i =>
      rw [signedAxisPoint_CAxis_pos]
      apply Prod.ext
      · funext j
        show (evalStep (Step.Cp i) : X k n).a j = 0
        rw [evalStep_Cp_a]
      · funext j
        show (evalStep (Step.Cp i) : X k n).c j = single i (1 : Fin n) j
        rw [evalStep_Cp_c]
  | neg =>
    cases ax with
    | AAxis i =>
      rw [signedAxisPoint_AAxis_neg]
      apply Prod.ext
      · funext j
        show (evalStep (Step.Am i) : X k n).a j = single i (negFin n) j
        rw [evalStep_Am_a]
      · funext j
        show (evalStep (Step.Am i) : X k n).c j = 0
        rw [evalStep_Am_c]
    | CAxis i =>
      rw [signedAxisPoint_CAxis_neg]
      apply Prod.ext
      · funext j
        show (evalStep (Step.Cm i) : X k n).a j = 0
        rw [evalStep_Cm_a]
      · funext j
        show (evalStep (Step.Cm i) : X k n).c j = single i (negFin n) j
        rw [evalStep_Cm_c]

/-! ### `signedAxisPoint` of the opposite

`signedAxisPoint d` and `signedAxisPoint (opposite d)` are the two signed-axis
points along the same axis but with opposite signs.  Concretely: an `a`-axis
point has its `a`-coordinate flipped (`1 ↔ negFin n`) while the `c`-coordinate
stays at zero, and symmetrically for a `c`-axis.  Packet 8d-2 uses these to
pair up the `4k` non-zero neighbours of `torusZero` into `2k` opposite pairs. -/
theorem signedAxisPoint_opposite_AAxis_pos {k n : Nat} [NeZero n] (i : Fin k) :
    (signedAxisPoint (opposite ((Sign.pos, Axis.AAxis i) : SignedAxis k)) : Torus k n) =
      ((single i (negFin n)), (fun _ => (0 : Fin n))) := by
  show signedAxisPoint ((Sign.neg, Axis.AAxis i) : SignedAxis k) = _
  exact signedAxisPoint_AAxis_neg i

theorem signedAxisPoint_opposite_AAxis_neg {k n : Nat} [NeZero n] (i : Fin k) :
    (signedAxisPoint (opposite ((Sign.neg, Axis.AAxis i) : SignedAxis k)) : Torus k n) =
      ((single i (1 : Fin n)), (fun _ => (0 : Fin n))) := by
  show signedAxisPoint ((Sign.pos, Axis.AAxis i) : SignedAxis k) = _
  exact signedAxisPoint_AAxis_pos i

theorem signedAxisPoint_opposite_CAxis_pos {k n : Nat} [NeZero n] (i : Fin k) :
    (signedAxisPoint (opposite ((Sign.pos, Axis.CAxis i) : SignedAxis k)) : Torus k n) =
      ((fun _ => (0 : Fin n)), (single i (negFin n))) := by
  show signedAxisPoint ((Sign.neg, Axis.CAxis i) : SignedAxis k) = _
  exact signedAxisPoint_CAxis_neg i

theorem signedAxisPoint_opposite_CAxis_neg {k n : Nat} [NeZero n] (i : Fin k) :
    (signedAxisPoint (opposite ((Sign.neg, Axis.CAxis i) : SignedAxis k)) : Torus k n) =
      ((fun _ => (0 : Fin n)), (single i (1 : Fin n))) := by
  show signedAxisPoint ((Sign.pos, Axis.CAxis i) : SignedAxis k) = _
  exact signedAxisPoint_CAxis_pos i


/-! ## Stage 0 — algebraic helpers -/

private theorem negOne_emod_eq (n : Nat) (hn : 1 ≤ n) [NeZero n] :
    (-1 : Int).emod (n : Int) = ((n : Int) - 1) := by
  have h0 : (0 : Int) ≤ ((n : Int) - 1) := by
    have : (1 : Int) ≤ (n : Int) := by exact_mod_cast hn
    omega
  have hlt : ((n : Int) - 1) < (n : Int) := by omega
  have key : (-1 + (n : Int) * 1) % (n : Int) = (-1 : Int) % (n : Int) :=
    Int.add_mul_emod_self_left (-1) (n : Int) 1
  have rewrite_lhs : (-1 + (n : Int) * 1) = ((n : Int) - 1) := by omega
  rw [rewrite_lhs] at key
  show (-1 : Int) % (n : Int) = (n - 1 : Int)
  rw [← key]
  exact Int.emod_eq_of_lt h0 hlt

private theorem negFin_val' (n : Nat) (hn : 1 ≤ n) [NeZero n] : (negFin n).val = n - 1 := by
  show ((-1 : Int).emod (n : Int)).toNat = n - 1
  rw [negOne_emod_eq n hn]
  have hcast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by push_cast; omega
  rw [← hcast]
  exact Int.toNat_natCast _

private theorem Fin_add_val {n : Nat} [NeZero n] (a b : Fin n) :
    (a + b).val = (a.val + b.val) % n := rfl

private theorem single_at_self {k n : Nat} [NeZero n] (i : Fin k) (v : Fin n) :
    single i v i = v := by show (if i = i then v else 0) = v; rw [if_pos rfl]

private theorem single_at_ne {k n : Nat} [NeZero n] {i j : Fin k} (v : Fin n) (h : j ≠ i) :
    single i v j = 0 := by show (if j = i then v else 0) = 0; rw [if_neg h]

private theorem Fin_add_right_comm {n : Nat} [NeZero n] (a b c : Fin n) :
    a + b + c = a + c + b := by
  apply Fin.ext
  show ((a.val + b.val) % n + c.val) % n = ((a.val + c.val) % n + b.val) % n
  rw [Nat.mod_add_mod (a.val + b.val) n c.val]
  rw [Nat.mod_add_mod (a.val + c.val) n b.val]
  congr 1; omega

/-! ## Stage 1 — origin-neighbour classification -/

theorem origin_torusAdj_iff_signedAxis
    {k n : Nat} [NeZero k] [NeZero n] (v : Torus k n) :
    torusAdj (torusZero k n) v ↔ ∃ d : SignedAxis k, v = signedAxisPoint d := by
  constructor
  · rintro ⟨s, hs⟩
    cases s with
    | Ap i => refine ⟨(Sign.pos, Axis.AAxis i), ?_⟩; rw [hs]; rfl
    | Am i => refine ⟨(Sign.neg, Axis.AAxis i), ?_⟩; rw [hs]; rfl
    | Cp i => refine ⟨(Sign.pos, Axis.CAxis i), ?_⟩; rw [hs]; rfl
    | Cm i => refine ⟨(Sign.neg, Axis.CAxis i), ?_⟩; rw [hs]; rfl
  · rintro ⟨d, hd⟩
    refine ⟨signedAxisStep d, ?_⟩
    rw [hd]; rfl

/-! ## Stage 2 — `Fin n` facts and `signedAxisPoint` injectivity -/

theorem one_ne_zero_of_nge5 (n : Nat) (hn : 5 ≤ n) [NeZero n] : (1 : Fin n) ≠ 0 := by
  intro h
  have hv : (1 : Fin n).val = 1 := by show 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have h0 : (0 : Fin n).val = 0 := rfl
  have := congrArg Fin.val h
  rw [hv, h0] at this; omega

theorem negFin_ne_zero_of_nge5 (n : Nat) (hn : 5 ≤ n) [NeZero n] : negFin n ≠ 0 := by
  intro h
  have hv : (negFin n).val = n - 1 := negFin_val' n (by omega)
  have h0 : (0 : Fin n).val = 0 := rfl
  have := congrArg Fin.val h
  rw [hv, h0] at this; omega

theorem one_ne_negFin_of_nge5 (n : Nat) (hn : 5 ≤ n) [NeZero n] : (1 : Fin n) ≠ negFin n := by
  intro h
  have hv1 : (1 : Fin n).val = 1 := by show 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have hvn : (negFin n).val = n - 1 := negFin_val' n (by omega)
  have := congrArg Fin.val h
  rw [hv1, hvn] at this; omega

theorem signedAxisPoint_inj {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) :
    Function.Injective (signedAxisPoint (k := k) (n := n)) := by
  intro d e hde
  rcases d with ⟨sd, axd⟩
  rcases e with ⟨se, axe⟩
  cases sd with
  | pos =>
    cases axd with
    | AAxis id =>
      rw [signedAxisPoint_AAxis_pos] at hde
      cases se with
      | pos =>
        cases axe with
        | AAxis ie =>
          rw [signedAxisPoint_AAxis_pos] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          by_cases hid : id = ie
          · subst hid; rfl
          · have := congrFun h1 id
            rw [single_at_self, single_at_ne (1 : Fin n) hid] at this
            exact absurd this (one_ne_zero_of_nge5 n hn)
        | CAxis ie =>
          rw [signedAxisPoint_CAxis_pos] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          have := congrFun h1 id
          rw [single_at_self] at this
          exact absurd this (one_ne_zero_of_nge5 n hn)
      | neg =>
        cases axe with
        | AAxis ie =>
          rw [signedAxisPoint_AAxis_neg] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          by_cases hid : id = ie
          · subst hid
            have := congrFun h1 id
            rw [single_at_self, single_at_self] at this
            exact absurd this (one_ne_negFin_of_nge5 n hn)
          · have := congrFun h1 id
            rw [single_at_self, single_at_ne (negFin n) hid] at this
            exact absurd this (one_ne_zero_of_nge5 n hn)
        | CAxis ie =>
          rw [signedAxisPoint_CAxis_neg] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          have := congrFun h1 id
          rw [single_at_self] at this
          exact absurd this (one_ne_zero_of_nge5 n hn)
    | CAxis id =>
      rw [signedAxisPoint_CAxis_pos] at hde
      cases se with
      | pos =>
        cases axe with
        | AAxis ie =>
          rw [signedAxisPoint_AAxis_pos] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          have := congrFun h1 ie
          rw [single_at_self] at this
          exact absurd this.symm (one_ne_zero_of_nge5 n hn)
        | CAxis ie =>
          rw [signedAxisPoint_CAxis_pos] at hde
          have h2 := (Prod.mk.injEq _ _ _ _).mp hde |>.2
          by_cases hid : id = ie
          · subst hid; rfl
          · have := congrFun h2 id
            rw [single_at_self, single_at_ne (1 : Fin n) hid] at this
            exact absurd this (one_ne_zero_of_nge5 n hn)
      | neg =>
        cases axe with
        | AAxis ie =>
          rw [signedAxisPoint_AAxis_neg] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          have := congrFun h1 ie
          rw [single_at_self] at this
          exact absurd this.symm (negFin_ne_zero_of_nge5 n hn)
        | CAxis ie =>
          rw [signedAxisPoint_CAxis_neg] at hde
          have h2 := (Prod.mk.injEq _ _ _ _).mp hde |>.2
          by_cases hid : id = ie
          · subst hid
            have := congrFun h2 id
            rw [single_at_self, single_at_self] at this
            exact absurd this (one_ne_negFin_of_nge5 n hn)
          · have := congrFun h2 id
            rw [single_at_self, single_at_ne (negFin n) hid] at this
            exact absurd this (one_ne_zero_of_nge5 n hn)
  | neg =>
    cases axd with
    | AAxis id =>
      rw [signedAxisPoint_AAxis_neg] at hde
      cases se with
      | pos =>
        cases axe with
        | AAxis ie =>
          rw [signedAxisPoint_AAxis_pos] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          by_cases hid : id = ie
          · subst hid
            have := congrFun h1 id
            rw [single_at_self, single_at_self] at this
            exact absurd this.symm (one_ne_negFin_of_nge5 n hn)
          · have := congrFun h1 id
            rw [single_at_self, single_at_ne (1 : Fin n) hid] at this
            exact absurd this (negFin_ne_zero_of_nge5 n hn)
        | CAxis ie =>
          rw [signedAxisPoint_CAxis_pos] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          have := congrFun h1 id
          rw [single_at_self] at this
          exact absurd this (negFin_ne_zero_of_nge5 n hn)
      | neg =>
        cases axe with
        | AAxis ie =>
          rw [signedAxisPoint_AAxis_neg] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          by_cases hid : id = ie
          · subst hid; rfl
          · have := congrFun h1 id
            rw [single_at_self, single_at_ne (negFin n) hid] at this
            exact absurd this (negFin_ne_zero_of_nge5 n hn)
        | CAxis ie =>
          rw [signedAxisPoint_CAxis_neg] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          have := congrFun h1 id
          rw [single_at_self] at this
          exact absurd this (negFin_ne_zero_of_nge5 n hn)
    | CAxis id =>
      rw [signedAxisPoint_CAxis_neg] at hde
      cases se with
      | pos =>
        cases axe with
        | AAxis ie =>
          rw [signedAxisPoint_AAxis_pos] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          have := congrFun h1 ie
          rw [single_at_self] at this
          exact absurd this.symm (one_ne_zero_of_nge5 n hn)
        | CAxis ie =>
          rw [signedAxisPoint_CAxis_pos] at hde
          have h2 := (Prod.mk.injEq _ _ _ _).mp hde |>.2
          by_cases hid : id = ie
          · subst hid
            have := congrFun h2 id
            rw [single_at_self, single_at_self] at this
            exact absurd this.symm (one_ne_negFin_of_nge5 n hn)
          · have := congrFun h2 id
            rw [single_at_self, single_at_ne (1 : Fin n) hid] at this
            exact absurd this (negFin_ne_zero_of_nge5 n hn)
      | neg =>
        cases axe with
        | AAxis ie =>
          rw [signedAxisPoint_AAxis_neg] at hde
          have h1 := (Prod.mk.injEq _ _ _ _).mp hde |>.1
          have := congrFun h1 ie
          rw [single_at_self] at this
          exact absurd this.symm (negFin_ne_zero_of_nge5 n hn)
        | CAxis ie =>
          rw [signedAxisPoint_CAxis_neg] at hde
          have h2 := (Prod.mk.injEq _ _ _ _).mp hde |>.2
          by_cases hid : id = ie
          · subst hid; rfl
          · have := congrFun h2 id
            rw [single_at_self, single_at_ne (negFin n) hid] at this
            exact absurd this (negFin_ne_zero_of_nge5 n hn)

/-! ## Stage 3 — common-neighbour analysis -/

private theorem one_add_negFin_zero (n : Nat) (hn : 1 ≤ n) [NeZero n] :
    (1 : Fin n) + negFin n = 0 := by
  apply Fin.ext
  rw [Fin_add_val]
  have hv1 : (1 : Fin n).val = 1 % n := rfl
  have hvn : (negFin n).val = n - 1 := negFin_val' n hn
  rw [hv1, hvn]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have hn1 : n = 1 := by omega
    subst hn1; rfl
  · have hk : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hk]
    have : 1 + (n - 1) = n := by omega
    rw [this]; exact Nat.mod_self n

private theorem negFin_add_one_zero (n : Nat) (hn : 1 ≤ n) [NeZero n] :
    negFin n + (1 : Fin n) = 0 := by
  apply Fin.ext
  rw [Fin_add_val]
  have hv1 : (1 : Fin n).val = 1 % n := rfl
  have hvn : (negFin n).val = n - 1 := negFin_val' n hn
  rw [hvn, hv1]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have hn1 : n = 1 := by omega
    subst hn1; rfl
  · have hk : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hk]
    have : n - 1 + 1 = n := by omega
    rw [this]; exact Nat.mod_self n

-- Specifically: at n ≥ 5, x + (1 : Fin n) ≠ x always (when x is sufficiently small),
-- and similar inequalities. We just enumerate the arithmetic facts we need.

-- Val of (1 : Fin n) + (1 : Fin n) = 2 for n ≥ 3.
private theorem one_add_one_val (n : Nat) [NeZero n] (hn : 3 ≤ n) :
    ((1 : Fin n) + 1).val = 2 := by
  rw [Fin_add_val]
  have hv1 : (1 : Fin n).val = 1 := by
    show 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [hv1]
  show (1 + 1) % n = 2
  exact Nat.mod_eq_of_lt (by omega)

-- Val of negFin n + negFin n = n - 2 for n ≥ 2.
private theorem negFin_add_negFin_val (n : Nat) [NeZero n] (hn : 2 ≤ n) :
    (negFin n + negFin n).val = n - 2 := by
  rw [Fin_add_val]
  rw [negFin_val' n (by omega)]
  have hk : (n - 1) + (n - 1) = (n - 2) + n := by omega
  rw [hk, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

-- All Fin n inequalities for n ≥ 5
-- For valid analysis, we'll use these via congrArg Fin.val.

private theorem one_add_one_ne_zero_in_Fin (n : Nat) [NeZero n] (hn : 5 ≤ n) : (1 : Fin n) + 1 ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [one_add_one_val n (by omega)] at this
  have h0 : (0 : Fin n).val = 0 := rfl
  rw [h0] at this; omega

private theorem one_add_one_ne_one_in_Fin (n : Nat) [NeZero n] (hn : 5 ≤ n) : (1 : Fin n) + 1 ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  rw [one_add_one_val n (by omega)] at this
  have h1 : (1 : Fin n).val = 1 := by
    show 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1] at this; omega

private theorem one_add_one_ne_negFin_in_Fin (n : Nat) [NeZero n] (hn : 5 ≤ n) : (1 : Fin n) + 1 ≠ negFin n := by
  intro h
  have := congrArg Fin.val h
  rw [one_add_one_val n (by omega), negFin_val' n (by omega)] at this
  omega

private theorem negFin_add_negFin_ne_zero_in_Fin (n : Nat) [NeZero n] (hn : 5 ≤ n) : negFin n + negFin n ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [negFin_add_negFin_val n (by omega)] at this
  have h0 : (0 : Fin n).val = 0 := rfl
  rw [h0] at this; omega

private theorem negFin_add_negFin_ne_one_in_Fin (n : Nat) [NeZero n] (hn : 5 ≤ n) : negFin n + negFin n ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  rw [negFin_add_negFin_val n (by omega)] at this
  have h1 : (1 : Fin n).val = 1 := by
    show 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1] at this; omega

private theorem negFin_add_negFin_ne_negFin_in_Fin (n : Nat) [NeZero n] (hn : 5 ≤ n) : negFin n + negFin n ≠ negFin n := by
  intro h
  have := congrArg Fin.val h
  rw [negFin_add_negFin_val n (by omega), negFin_val' n (by omega)] at this
  omega

-- Commutativity at the torus level
theorem torusStep_comm {k n : Nat} [NeZero n] (s t : Step k) (v : Torus k n) :
    torusStep s (torusStep t v) = torusStep t (torusStep s v) := by
  apply Prod.ext
  · funext j
    show v.1 j + (evalStep t).a j + (evalStep s).a j = v.1 j + (evalStep s).a j + (evalStep t).a j
    exact Fin_add_right_comm _ _ _
  · funext j
    show v.2 j + (evalStep t).c j + (evalStep s).c j = v.2 j + (evalStep s).c j + (evalStep t).c j
    exact Fin_add_right_comm _ _ _

-- Helper: if d.2 = e.2, then d = e or e = opposite d.
theorem sameAxis_cases {k : Nat} (d e : SignedAxis k) (h : d.2 = e.2) :
    d = e ∨ e = opposite d := by
  rcases d with ⟨sd, axd⟩
  rcases e with ⟨se, axe⟩
  cases h
  cases sd <;> cases se
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! ### Stage 3a — non-opposite pair has a non-origin common neighbour -/

private def signVal (n : Nat) [NeZero n] : Sign → Fin n
  | Sign.pos => 1
  | Sign.neg => negFin n

private theorem signVal_ne_zero {n : Nat} [NeZero n] (hn : 5 ≤ n) (s : Sign) : signVal n s ≠ 0 := by
  cases s
  · exact one_ne_zero_of_nge5 n hn
  · exact negFin_ne_zero_of_nge5 n hn

private theorem evalStep_signedAxis_a_AAxis {k n : Nat} [NeZero n] (s : Sign) (i : Fin k) :
    (evalStep (signedAxisStep (s, Axis.AAxis i)) : X k n).a = single i (signVal n s) := by
  cases s
  · exact evalStep_Ap_a i
  · exact evalStep_Am_a i

private theorem evalStep_signedAxis_a_CAxis {k n : Nat} [NeZero n] (s : Sign) (i : Fin k) :
    (evalStep (signedAxisStep (s, Axis.CAxis i)) : X k n).a = (fun _ => (0 : Fin n)) := by
  cases s
  · exact evalStep_Cp_a i
  · exact evalStep_Cm_a i

private theorem evalStep_signedAxis_c_AAxis {k n : Nat} [NeZero n] (s : Sign) (i : Fin k) :
    (evalStep (signedAxisStep (s, Axis.AAxis i)) : X k n).c = (fun _ => (0 : Fin n)) := by
  cases s
  · exact evalStep_Ap_c i
  · exact evalStep_Am_c i

private theorem evalStep_signedAxis_c_CAxis {k n : Nat} [NeZero n] (s : Sign) (i : Fin k) :
    (evalStep (signedAxisStep (s, Axis.CAxis i)) : X k n).c = single i (signVal n s) := by
  cases s
  · exact evalStep_Cp_c i
  · exact evalStep_Cm_c i

private theorem signedAxisPoint_a_AAxis {k n : Nat} [NeZero n] (s : Sign) (i : Fin k) :
    (signedAxisPoint ((s, Axis.AAxis i) : SignedAxis k) : Torus k n).1 = single i (signVal n s) := by
  cases s
  · exact congrArg Prod.fst (signedAxisPoint_AAxis_pos i)
  · exact congrArg Prod.fst (signedAxisPoint_AAxis_neg i)

private theorem signedAxisPoint_a_CAxis {k n : Nat} [NeZero n] (s : Sign) (i : Fin k) :
    (signedAxisPoint ((s, Axis.CAxis i) : SignedAxis k) : Torus k n).1 = (fun _ => (0 : Fin n)) := by
  cases s
  · exact congrArg Prod.fst (signedAxisPoint_CAxis_pos i)
  · exact congrArg Prod.fst (signedAxisPoint_CAxis_neg i)

private theorem signedAxisPoint_c_AAxis {k n : Nat} [NeZero n] (s : Sign) (i : Fin k) :
    (signedAxisPoint ((s, Axis.AAxis i) : SignedAxis k) : Torus k n).2 = (fun _ => (0 : Fin n)) := by
  cases s
  · exact congrArg Prod.snd (signedAxisPoint_AAxis_pos i)
  · exact congrArg Prod.snd (signedAxisPoint_AAxis_neg i)

private theorem signedAxisPoint_c_CAxis {k n : Nat} [NeZero n] (s : Sign) (i : Fin k) :
    (signedAxisPoint ((s, Axis.CAxis i) : SignedAxis k) : Torus k n).2 = single i (signVal n s) := by
  cases s
  · exact congrArg Prod.snd (signedAxisPoint_CAxis_pos i)
  · exact congrArg Prod.snd (signedAxisPoint_CAxis_neg i)

/-- **Stage 3a.**  If `d ≠ e` and `e ≠ opposite d`, then `signedAxisPoint d` and
`signedAxisPoint e` share a non-zero torus neighbour.  Witness: the "diagonal"
common neighbour obtained by stepping by `e` from `signedAxisPoint d`. -/
theorem common_neighbour_of_not_opposite
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) (d e : SignedAxis k)
    (hne_opp : e ≠ opposite d) (hne : d ≠ e) :
    ∃ w : Torus k n, w ≠ torusZero k n ∧
      torusAdj (signedAxisPoint d) w ∧
      torusAdj (signedAxisPoint e) w := by
  refine ⟨torusStep (signedAxisStep e) (signedAxisPoint d), ?_, ?_, ?_⟩
  · -- `w ≠ torusZero`.
    have hne_ax : d.2 ≠ e.2 := by
      intro h
      rcases sameAxis_cases d e h with h1 | h2
      · exact hne h1
      · exact hne_opp h2
    rcases d with ⟨sd, axd⟩
    rcases e with ⟨se, axe⟩
    intro hwz
    cases axd with
    | AAxis id =>
      cases axe with
      | AAxis ie =>
        have hii : id ≠ ie := fun h => hne_ax (by rw [h])
        have hw1 := congrArg Prod.fst hwz
        have hw1_at_ie := congrFun hw1 ie
        show False
        rw [show ((torusStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k))
                     (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k)) : Torus k n).1 ie)
                  = signVal n se from ?_] at hw1_at_ie
        · have : (torusZero k n : Torus k n).1 ie = (0 : Fin n) := rfl
          rw [this] at hw1_at_ie
          exact (signVal_ne_zero hn se) hw1_at_ie
        · show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).1 ie +
                 (evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)) : X k n).a ie =
               signVal n se
          rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_AAxis]
          rw [single_at_ne (signVal n sd) (fun h => hii h.symm)]
          rw [single_at_self]
          exact Fin.zero_add _
      | CAxis ie =>
        have hw1 := congrArg Prod.fst hwz
        have hw1_at_id := congrFun hw1 id
        show False
        rw [show ((torusStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k))
                     (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k)) : Torus k n).1 id)
                  = signVal n sd from ?_] at hw1_at_id
        · have : (torusZero k n : Torus k n).1 id = (0 : Fin n) := rfl
          rw [this] at hw1_at_id
          exact (signVal_ne_zero hn sd) hw1_at_id
        · show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).1 id +
                 (evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)) : X k n).a id =
               signVal n sd
          rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_CAxis]
          rw [single_at_self]
          show signVal n sd + 0 = signVal n sd
          exact Fin.add_zero _
    | CAxis id =>
      cases axe with
      | AAxis ie =>
        have hw2 := congrArg Prod.snd hwz
        have hw2_at_id := congrFun hw2 id
        show False
        rw [show ((torusStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k))
                     (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k)) : Torus k n).2 id)
                  = signVal n sd from ?_] at hw2_at_id
        · have : (torusZero k n : Torus k n).2 id = (0 : Fin n) := rfl
          rw [this] at hw2_at_id
          exact (signVal_ne_zero hn sd) hw2_at_id
        · show (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 id +
                 (evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)) : X k n).c id =
               signVal n sd
          rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_AAxis]
          rw [single_at_self]
          show signVal n sd + 0 = signVal n sd
          exact Fin.add_zero _
      | CAxis ie =>
        have hii : id ≠ ie := fun h => hne_ax (by rw [h])
        have hw2 := congrArg Prod.snd hwz
        have hw2_at_ie := congrFun hw2 ie
        show False
        rw [show ((torusStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k))
                     (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k)) : Torus k n).2 ie)
                  = signVal n se from ?_] at hw2_at_ie
        · have : (torusZero k n : Torus k n).2 ie = (0 : Fin n) := rfl
          rw [this] at hw2_at_ie
          exact (signVal_ne_zero hn se) hw2_at_ie
        · show (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 ie +
                 (evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)) : X k n).c ie =
               signVal n se
          rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_CAxis]
          rw [single_at_ne (signVal n sd) (fun h => hii h.symm)]
          rw [single_at_self]
          exact Fin.zero_add _
  · exact ⟨signedAxisStep e, rfl⟩
  · refine ⟨signedAxisStep d, ?_⟩
    show torusStep (signedAxisStep e) (signedAxisPoint d)
       = torusStep (signedAxisStep d) (signedAxisPoint e)
    unfold signedAxisPoint
    exact torusStep_comm _ _ _

/-! ### Stage 3b — opposite pair has only the origin as common neighbour -/

-- Helpers: explicit "at j" forms for each step.
private theorem evalStep_Ap_a_at {k n : Nat} [NeZero n] (i j : Fin k) :
    (evalStep (Step.Ap i) : X k n).a j = if j = i then 1 else 0 := by
  rw [evalStep_Ap_a]; rfl

private theorem evalStep_Am_a_at {k n : Nat} [NeZero n] (i j : Fin k) :
    (evalStep (Step.Am i) : X k n).a j = if j = i then negFin n else 0 := by
  rw [evalStep_Am_a]; rfl

private theorem evalStep_Cp_a_at {k n : Nat} [NeZero n] (i j : Fin k) :
    (evalStep (Step.Cp i) : X k n).a j = 0 := by
  rw [evalStep_Cp_a]

private theorem evalStep_Cm_a_at {k n : Nat} [NeZero n] (i j : Fin k) :
    (evalStep (Step.Cm i) : X k n).a j = 0 := by
  rw [evalStep_Cm_a]

private theorem evalStep_Ap_c_at {k n : Nat} [NeZero n] (i j : Fin k) :
    (evalStep (Step.Ap i) : X k n).c j = 0 := by
  rw [evalStep_Ap_c]

private theorem evalStep_Am_c_at {k n : Nat} [NeZero n] (i j : Fin k) :
    (evalStep (Step.Am i) : X k n).c j = 0 := by
  rw [evalStep_Am_c]

private theorem evalStep_Cp_c_at {k n : Nat} [NeZero n] (i j : Fin k) :
    (evalStep (Step.Cp i) : X k n).c j = if j = i then 1 else 0 := by
  rw [evalStep_Cp_c]; rfl

private theorem evalStep_Cm_c_at {k n : Nat} [NeZero n] (i j : Fin k) :
    (evalStep (Step.Cm i) : X k n).c j = if j = i then negFin n else 0 := by
  rw [evalStep_Cm_c]; rfl

-- Helper: single i v j = if j = i then v else 0
private theorem single_at {k n : Nat} [NeZero n] (i j : Fin k) (v : Fin n) :
    single i v j = if j = i then v else 0 := rfl

/-- For `d = (pos, AAxis i)`, given `w` is a common neighbour of `signedAxisPoint d`
and `signedAxisPoint (opposite d)`, derive `w = torusZero`. -/
private theorem opposite_origin_AAxis_pos
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) (i : Fin k) (w : Torus k n)
    (s1 : Step k) (s2 : Step k)
    (hs1 : w = torusStep s1 (signedAxisPoint ((Sign.pos, Axis.AAxis i) : SignedAxis k)))
    (hs2 : w = torusStep s2 (signedAxisPoint ((Sign.neg, Axis.AAxis i) : SignedAxis k))) :
    w = torusZero k n := by
  rw [signedAxisPoint_AAxis_pos] at hs1
  rw [signedAxisPoint_AAxis_neg] at hs2
  -- ha j: w.1 j = single i 1 j + (evalStep s1).a j
  -- hc j: w.2 j = 0 + (evalStep s1).c j = (evalStep s1).c j
  -- ha' j: w.1 j = single i (negFin n) j + (evalStep s2).a j
  -- hc' j: w.2 j = (evalStep s2).c j
  have hwa1 : ∀ j, w.1 j = single i (1 : Fin n) j + (evalStep s1 : X k n).a j := by
    intro j
    rw [hs1]
    rfl
  have hwc1 : ∀ j, w.2 j = (evalStep s1 : X k n).c j := by
    intro j
    rw [hs1]
    show (0 : Fin n) + (evalStep s1 : X k n).c j = _
    exact Fin.zero_add _
  have hwa2 : ∀ j, w.1 j = single i (negFin n) j + (evalStep s2 : X k n).a j := by
    intro j
    rw [hs2]
    rfl
  have hwc2 : ∀ j, w.2 j = (evalStep s2 : X k n).c j := by
    intro j
    rw [hs2]
    show (0 : Fin n) + (evalStep s2 : X k n).c j = _
    exact Fin.zero_add _
  -- Combine: at each j, single i 1 j + (evalStep s1).a j = single i (negFin n) j + (evalStep s2).a j (a-eq).
  --         (evalStep s1).c j = (evalStep s2).c j (c-eq).
  have heq_a_at : ∀ j, single i (1 : Fin n) j + (evalStep s1 : X k n).a j =
                       single i (negFin n) j + (evalStep s2 : X k n).a j := by
    intro j
    rw [← hwa1, hwa2]
  have heq_c_at : ∀ j, (evalStep s1 : X k n).c j = (evalStep s2 : X k n).c j := by
    intro j
    rw [← hwc1, hwc2]
  -- Now case analysis on s1, s2.
  cases s1 with
  | Ap j1 =>
    cases s2 with
    | Ap j2 =>
      exfalso
      -- a-eq: single i 1 j + (if j = j1 then 1 else 0) = single i (negFin n) j + (if j = j2 then 1 else 0).
      -- Want: contradiction.
      -- Look at index j = i.
      have hi := heq_a_at i
      rw [evalStep_Ap_a_at, evalStep_Ap_a_at] at hi
      rw [single_at, single_at] at hi
      -- hi: (if i = i then 1 else 0) + (if i = j1 then 1 else 0) =
      --     (if i = i then negFin n else 0) + (if i = j2 then 1 else 0)
      rw [if_pos rfl, if_pos rfl] at hi
      -- hi: 1 + (if i = j1 then 1 else 0) = negFin n + (if i = j2 then 1 else 0)
      by_cases hj1 : i = j1
      · by_cases hj2 : i = j2
        · rw [if_pos hj1, if_pos hj2] at hi
          -- 1 + 1 = negFin n + 1
          have h3 : negFin n + (1 : Fin n) = 0 := negFin_add_one_zero n (by omega)
          rw [h3] at hi
          exact (one_add_one_ne_zero_in_Fin n hn) hi
        · rw [if_pos hj1, if_neg hj2] at hi
          rw [Fin.add_zero] at hi
          exact (one_add_one_ne_negFin_in_Fin n hn) hi
      · by_cases hj2 : i = j2
        · rw [if_neg hj1, if_pos hj2] at hi
          rw [Fin.add_zero] at hi
          have h3 : negFin n + (1 : Fin n) = 0 := negFin_add_one_zero n (by omega)
          rw [h3] at hi
          exact (one_ne_zero_of_nge5 n hn) hi
        · rw [if_neg hj1, if_neg hj2] at hi
          rw [Fin.add_zero, Fin.add_zero] at hi
          exact (one_ne_negFin_of_nge5 n hn) hi
    | Am j2 =>
      exfalso
      have hi := heq_a_at i
      rw [evalStep_Ap_a_at, evalStep_Am_a_at] at hi
      rw [single_at, single_at] at hi
      rw [if_pos rfl, if_pos rfl] at hi
      by_cases hj1 : i = j1
      · by_cases hj2 : i = j2
        · rw [if_pos hj1, if_pos hj2] at hi
          -- 1 + 1 = negFin n + negFin n
          have hval := congrArg Fin.val hi
          rw [one_add_one_val n (by omega), negFin_add_negFin_val n (by omega)] at hval
          omega
        · rw [if_pos hj1, if_neg hj2] at hi
          rw [Fin.add_zero] at hi
          exact (one_add_one_ne_negFin_in_Fin n hn) hi
      · by_cases hj2 : i = j2
        · rw [if_neg hj1, if_pos hj2] at hi
          rw [Fin.add_zero] at hi
          -- 1 = negFin n + negFin n
          have hval := congrArg Fin.val hi
          rw [negFin_add_negFin_val n (by omega)] at hval
          have h1v : (1 : Fin n).val = 1 := by show 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1v] at hval
          omega
        · rw [if_neg hj1, if_neg hj2] at hi
          rw [Fin.add_zero, Fin.add_zero] at hi
          exact (one_ne_negFin_of_nge5 n hn) hi
    | Cp j2 =>
      exfalso
      -- c-eq at j2: (evalStep Ap j1).c j2 = (evalStep Cp j2).c j2 = 1 (since j2 = j2)
      have hi := heq_c_at j2
      rw [evalStep_Ap_c_at, evalStep_Cp_c_at] at hi
      rw [if_pos rfl] at hi
      -- hi: 0 = 1
      exact (one_ne_zero_of_nge5 n hn) hi.symm
    | Cm j2 =>
      exfalso
      have hi := heq_c_at j2
      rw [evalStep_Ap_c_at, evalStep_Cm_c_at] at hi
      rw [if_pos rfl] at hi
      exact (negFin_ne_zero_of_nge5 n hn) hi.symm
  | Am j1 =>
    cases s2 with
    | Ap j2 =>
      -- The good case: j1 = j2 = i gives w = torusZero.
      by_cases hj1 : i = j1
      · by_cases hj2 : i = j2
        · -- Good: w = torusZero. Note: hj1 : i = j1, hj2 : i = j2.
          apply Prod.ext
          · funext j
            rw [hwa1 j]
            rw [evalStep_Am_a_at, single_at]
            -- single i 1 j + (if j = j1 then negFin n else 0)
            -- = (if j = i then 1 else 0) + (if j = j1 then negFin n else 0)
            by_cases hj : j = i
            · -- j = i, so j = j1 also.
              have hjj1 : j = j1 := hj.trans hj1
              rw [if_pos hj, if_pos hjj1]
              show (1 : Fin n) + negFin n = (torusZero k n : Torus k n).1 j
              have h1n : (1 : Fin n) + negFin n = 0 := one_add_negFin_zero n (by omega : 1 ≤ n)
              rw [h1n]
              rfl
            · -- j ≠ i, so j ≠ j1.
              have hj' : j ≠ j1 := fun h => hj (h.trans hj1.symm)
              rw [if_neg hj, if_neg hj']
              show (0 : Fin n) + 0 = (torusZero k n : Torus k n).1 j
              rw [Fin.add_zero]
              rfl
          · funext j
            rw [hwc1 j]
            rw [evalStep_Am_c_at]
            rfl
        · exfalso
          have hi := heq_a_at j2
          rw [evalStep_Am_a_at, evalStep_Ap_a_at] at hi
          rw [single_at, single_at] at hi
          -- LHS j2: (if j2 = i then 1 else 0) + (if j2 = j1 then negFin n else 0)
          -- Note hj2 : ¬i = j2, so j2 ≠ i.
          have hne : j2 ≠ i := fun h => hj2 h.symm
          have hne' : j2 ≠ j1 := fun h => hj2 (hj1.trans h.symm)
          rw [if_neg hne, if_neg hne'] at hi
          rw [if_neg hne, if_pos rfl] at hi
          rw [Fin.zero_add, Fin.zero_add] at hi
          exact (one_ne_zero_of_nge5 n hn) hi.symm
      · exfalso
        have hi := heq_a_at j1
        rw [evalStep_Am_a_at, evalStep_Ap_a_at] at hi
        rw [single_at, single_at] at hi
        have hne : j1 ≠ i := fun h => hj1 h.symm
        rw [if_neg hne, if_pos rfl] at hi
        rw [if_neg hne] at hi
        rw [Fin.zero_add] at hi
        -- negFin n = 0 + (if j1 = j2 then 1 else 0)
        by_cases hj1j2 : j1 = j2
        · rw [if_pos hj1j2] at hi
          rw [Fin.zero_add] at hi
          exact (one_ne_negFin_of_nge5 n hn) hi.symm
        · rw [if_neg hj1j2] at hi
          rw [Fin.zero_add] at hi
          exact (negFin_ne_zero_of_nge5 n hn) hi
    | Am j2 =>
      exfalso
      have hi := heq_a_at i
      rw [evalStep_Am_a_at, evalStep_Am_a_at] at hi
      rw [single_at, single_at] at hi
      rw [if_pos rfl, if_pos rfl] at hi
      by_cases hj1 : i = j1
      · by_cases hj2 : i = j2
        · rw [if_pos hj1, if_pos hj2] at hi
          -- 1 + negFin n = negFin n + negFin n
          have h3 : (1 : Fin n) + negFin n = 0 := one_add_negFin_zero n (by omega)
          rw [h3] at hi
          exact (negFin_add_negFin_ne_zero_in_Fin n hn) hi.symm
        · rw [if_pos hj1, if_neg hj2] at hi
          rw [Fin.add_zero] at hi
          -- 1 + negFin n = negFin n. negFin n = 0 (rfl?). No, h3 says 1 + negFin n = 0. So 0 = negFin n.
          have h3 : (1 : Fin n) + negFin n = 0 := one_add_negFin_zero n (by omega)
          rw [h3] at hi
          exact (negFin_ne_zero_of_nge5 n hn) hi.symm
      · by_cases hj2 : i = j2
        · rw [if_neg hj1, if_pos hj2] at hi
          rw [Fin.add_zero] at hi
          exact (negFin_add_negFin_ne_one_in_Fin n hn) hi.symm
        · rw [if_neg hj1, if_neg hj2] at hi
          rw [Fin.add_zero, Fin.add_zero] at hi
          exact (one_ne_negFin_of_nge5 n hn) hi
    | Cp j2 =>
      exfalso
      have hi := heq_c_at j2
      rw [evalStep_Am_c_at, evalStep_Cp_c_at] at hi
      rw [if_pos rfl] at hi
      exact (one_ne_zero_of_nge5 n hn) hi.symm
    | Cm j2 =>
      exfalso
      have hi := heq_c_at j2
      rw [evalStep_Am_c_at, evalStep_Cm_c_at] at hi
      rw [if_pos rfl] at hi
      exact (negFin_ne_zero_of_nge5 n hn) hi.symm
  | Cp j1 =>
    cases s2 with
    | Ap j2 =>
      exfalso
      have hi := heq_c_at j1
      rw [evalStep_Cp_c_at, evalStep_Ap_c_at] at hi
      rw [if_pos rfl] at hi
      exact (one_ne_zero_of_nge5 n hn) hi
    | Am j2 =>
      exfalso
      have hi := heq_c_at j1
      rw [evalStep_Cp_c_at, evalStep_Am_c_at] at hi
      rw [if_pos rfl] at hi
      exact (one_ne_zero_of_nge5 n hn) hi
    | Cp j2 =>
      exfalso
      have hi := heq_a_at i
      rw [evalStep_Cp_a_at, evalStep_Cp_a_at] at hi
      rw [single_at, single_at] at hi
      rw [if_pos rfl, if_pos rfl] at hi
      rw [Fin.add_zero, Fin.add_zero] at hi
      exact (one_ne_negFin_of_nge5 n hn) hi
    | Cm j2 =>
      exfalso
      have hi := heq_a_at i
      rw [evalStep_Cp_a_at, evalStep_Cm_a_at] at hi
      rw [single_at, single_at] at hi
      rw [if_pos rfl, if_pos rfl] at hi
      rw [Fin.add_zero, Fin.add_zero] at hi
      exact (one_ne_negFin_of_nge5 n hn) hi
  | Cm j1 =>
    cases s2 with
    | Ap j2 =>
      exfalso
      have hi := heq_c_at j1
      rw [evalStep_Cm_c_at, evalStep_Ap_c_at] at hi
      rw [if_pos rfl] at hi
      exact (negFin_ne_zero_of_nge5 n hn) hi
    | Am j2 =>
      exfalso
      have hi := heq_c_at j1
      rw [evalStep_Cm_c_at, evalStep_Am_c_at] at hi
      rw [if_pos rfl] at hi
      exact (negFin_ne_zero_of_nge5 n hn) hi
    | Cp j2 =>
      exfalso
      have hi := heq_a_at i
      rw [evalStep_Cm_a_at, evalStep_Cp_a_at] at hi
      rw [single_at, single_at] at hi
      rw [if_pos rfl, if_pos rfl] at hi
      rw [Fin.add_zero, Fin.add_zero] at hi
      exact (one_ne_negFin_of_nge5 n hn) hi
    | Cm j2 =>
      exfalso
      have hi := heq_a_at i
      rw [evalStep_Cm_a_at, evalStep_Cm_a_at] at hi
      rw [single_at, single_at] at hi
      rw [if_pos rfl, if_pos rfl] at hi
      rw [Fin.add_zero, Fin.add_zero] at hi
      exact (one_ne_negFin_of_nge5 n hn) hi

/-- For `d = (neg, AAxis i)`, derive `w = torusZero`.  Symmetric to AAxis-pos
(swap the roles of `s1` and `s2`). -/
private theorem opposite_origin_AAxis_neg
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) (i : Fin k) (w : Torus k n)
    (s1 : Step k) (s2 : Step k)
    (hs1 : w = torusStep s1 (signedAxisPoint ((Sign.neg, Axis.AAxis i) : SignedAxis k)))
    (hs2 : w = torusStep s2 (signedAxisPoint ((Sign.pos, Axis.AAxis i) : SignedAxis k))) :
    w = torusZero k n :=
  opposite_origin_AAxis_pos hn i w s2 s1 hs2 hs1

/-- For `d = (pos, CAxis i)`, derive `w = torusZero`.  Same proof as AAxis-pos
with a/c coordinates swapped. -/
private theorem opposite_origin_CAxis_pos
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) (i : Fin k) (w : Torus k n)
    (s1 : Step k) (s2 : Step k)
    (hs1 : w = torusStep s1 (signedAxisPoint ((Sign.pos, Axis.CAxis i) : SignedAxis k)))
    (hs2 : w = torusStep s2 (signedAxisPoint ((Sign.neg, Axis.CAxis i) : SignedAxis k))) :
    w = torusZero k n := by
  rw [signedAxisPoint_CAxis_pos] at hs1
  rw [signedAxisPoint_CAxis_neg] at hs2
  -- For CAxis case: signedAxisPoint d = (0, single i 1). The c-coordinate carries the signed-axis info.
  have hwa1 : ∀ j, w.1 j = (evalStep s1 : X k n).a j := by
    intro j; rw [hs1]; show (0 : Fin n) + _ = _; exact Fin.zero_add _
  have hwc1 : ∀ j, w.2 j = single i (1 : Fin n) j + (evalStep s1 : X k n).c j := by
    intro j; rw [hs1]; rfl
  have hwa2 : ∀ j, w.1 j = (evalStep s2 : X k n).a j := by
    intro j; rw [hs2]; show (0 : Fin n) + _ = _; exact Fin.zero_add _
  have hwc2 : ∀ j, w.2 j = single i (negFin n) j + (evalStep s2 : X k n).c j := by
    intro j; rw [hs2]; rfl
  have heq_a_at : ∀ j, (evalStep s1 : X k n).a j = (evalStep s2 : X k n).a j := by
    intro j; rw [← hwa1, hwa2]
  have heq_c_at : ∀ j, single i (1 : Fin n) j + (evalStep s1 : X k n).c j =
                       single i (negFin n) j + (evalStep s2 : X k n).c j := by
    intro j; rw [← hwc1, hwc2]
  -- Now case on s1 and s2. By symmetry with AAxis_pos (a/c swap), the structure is identical.
  cases s1 with
  | Ap j1 =>
    -- (evalStep Ap j1).a = single j1 1 ≠ 0. From heq_a_at, (evalStep s2).a = (evalStep s1).a at j1 = 1.
    -- So s2 must also have nonzero .a at j1.
    -- The cases for s2 split similarly to AAxis but now via heq_a_at instead of heq_c_at.
    cases s2 with
    | Ap j2 =>
      exfalso
      have hi := heq_a_at j1
      rw [evalStep_Ap_a_at, evalStep_Ap_a_at] at hi
      rw [if_pos rfl] at hi
      by_cases hj1j2 : j1 = j2
      · rw [if_pos hj1j2] at hi
        clear hi
        cases hj1j2
        have hi := heq_c_at i
        rw [single_at, single_at] at hi
        rw [if_pos rfl, if_pos rfl] at hi
        -- now: 1 + (evalStep ...).c i = negFin n + (evalStep ...).c i
        rw [evalStep_Ap_c_at] at hi
        rw [Fin.add_zero, Fin.add_zero] at hi
        exact (one_ne_negFin_of_nge5 n hn) hi
      · rw [if_neg hj1j2] at hi
        exact (one_ne_zero_of_nge5 n hn) hi
    | Am j2 =>
      exfalso
      have hi := heq_a_at j1
      rw [evalStep_Ap_a_at, evalStep_Am_a_at] at hi
      rw [if_pos rfl] at hi
      by_cases hj1j2 : j1 = j2
      · rw [if_pos hj1j2] at hi
        exact (one_ne_negFin_of_nge5 n hn) hi
      · rw [if_neg hj1j2] at hi
        exact (one_ne_zero_of_nge5 n hn) hi
    | Cp j2 =>
      exfalso
      have hi := heq_a_at j1
      rw [evalStep_Ap_a_at, evalStep_Cp_a_at] at hi
      rw [if_pos rfl] at hi
      exact (one_ne_zero_of_nge5 n hn) hi
    | Cm j2 =>
      exfalso
      have hi := heq_a_at j1
      rw [evalStep_Ap_a_at, evalStep_Cm_a_at] at hi
      rw [if_pos rfl] at hi
      exact (one_ne_zero_of_nge5 n hn) hi
  | Am j1 =>
    cases s2 with
    | Ap j2 =>
      exfalso
      have hi := heq_a_at j1
      rw [evalStep_Am_a_at, evalStep_Ap_a_at] at hi
      rw [if_pos rfl] at hi
      by_cases hj1j2 : j1 = j2
      · rw [if_pos hj1j2] at hi
        exact (one_ne_negFin_of_nge5 n hn) hi.symm
      · rw [if_neg hj1j2] at hi
        exact (negFin_ne_zero_of_nge5 n hn) hi
    | Am j2 =>
      exfalso
      have hi := heq_a_at j1
      rw [evalStep_Am_a_at, evalStep_Am_a_at] at hi
      rw [if_pos rfl] at hi
      by_cases hj1j2 : j1 = j2
      · clear hi
        cases hj1j2
        -- Now s1 = s2 = Am j1. Use c-equation.
        have hi := heq_c_at i
        rw [single_at, single_at] at hi
        rw [if_pos rfl, if_pos rfl] at hi
        rw [evalStep_Am_c_at] at hi
        rw [Fin.add_zero, Fin.add_zero] at hi
        exact (one_ne_negFin_of_nge5 n hn) hi
      · rw [if_neg hj1j2] at hi
        exact (negFin_ne_zero_of_nge5 n hn) hi
    | Cp j2 =>
      exfalso
      have hi := heq_a_at j1
      rw [evalStep_Am_a_at, evalStep_Cp_a_at] at hi
      rw [if_pos rfl] at hi
      exact (negFin_ne_zero_of_nge5 n hn) hi
    | Cm j2 =>
      exfalso
      have hi := heq_a_at j1
      rw [evalStep_Am_a_at, evalStep_Cm_a_at] at hi
      rw [if_pos rfl] at hi
      exact (negFin_ne_zero_of_nge5 n hn) hi
  | Cp j1 =>
    cases s2 with
    | Ap j2 =>
      exfalso
      have hi := heq_a_at j2
      rw [evalStep_Cp_a_at, evalStep_Ap_a_at] at hi
      rw [if_pos rfl] at hi
      exact (one_ne_zero_of_nge5 n hn) hi.symm
    | Am j2 =>
      exfalso
      have hi := heq_a_at j2
      rw [evalStep_Cp_a_at, evalStep_Am_a_at] at hi
      rw [if_pos rfl] at hi
      exact (negFin_ne_zero_of_nge5 n hn) hi.symm
    | Cp j2 =>
      -- All four s1=Cp, s2=Cp cases contradict on c.
      exfalso
      have hi := heq_c_at i
      rw [evalStep_Cp_c_at, evalStep_Cp_c_at] at hi
      rw [single_at, single_at] at hi
      rw [if_pos rfl, if_pos rfl] at hi
      by_cases hj1 : i = j1
      · by_cases hj2 : i = j2
        · rw [if_pos hj1, if_pos hj2] at hi
          have h3 : negFin n + (1 : Fin n) = 0 := negFin_add_one_zero n (by omega)
          rw [h3] at hi
          exact (one_add_one_ne_zero_in_Fin n hn) hi
        · rw [if_pos hj1, if_neg hj2] at hi
          rw [Fin.add_zero] at hi
          exact (one_add_one_ne_negFin_in_Fin n hn) hi
      · by_cases hj2 : i = j2
        · rw [if_neg hj1, if_pos hj2] at hi
          rw [Fin.add_zero] at hi
          have h3 : negFin n + (1 : Fin n) = 0 := negFin_add_one_zero n (by omega)
          rw [h3] at hi
          exact (one_ne_zero_of_nge5 n hn) hi
        · rw [if_neg hj1, if_neg hj2] at hi
          rw [Fin.add_zero, Fin.add_zero] at hi
          exact (one_ne_negFin_of_nge5 n hn) hi
    | Cm j2 =>
      -- All four s1=Cp, s2=Cm cases contradict on c.
      exfalso
      have hi := heq_c_at i
      rw [evalStep_Cp_c_at, evalStep_Cm_c_at] at hi
      rw [single_at, single_at] at hi
      rw [if_pos rfl, if_pos rfl] at hi
      by_cases hj1 : i = j1
      · by_cases hj2 : i = j2
        · rw [if_pos hj1, if_pos hj2] at hi
          -- 1 + 1 = negFin n + negFin n
          have hval := congrArg Fin.val hi
          rw [one_add_one_val n (by omega), negFin_add_negFin_val n (by omega)] at hval
          omega
        · rw [if_pos hj1, if_neg hj2] at hi
          rw [Fin.add_zero] at hi
          exact (one_add_one_ne_negFin_in_Fin n hn) hi
      · by_cases hj2 : i = j2
        · rw [if_neg hj1, if_pos hj2] at hi
          rw [Fin.add_zero] at hi
          -- 1 = negFin n + negFin n
          have hval := congrArg Fin.val hi
          rw [negFin_add_negFin_val n (by omega)] at hval
          have h1v : (1 : Fin n).val = 1 := by show 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1v] at hval
          omega
        · rw [if_neg hj1, if_neg hj2] at hi
          rw [Fin.add_zero, Fin.add_zero] at hi
          exact (one_ne_negFin_of_nge5 n hn) hi
  | Cm j1 =>
    cases s2 with
    | Ap j2 =>
      exfalso
      have hi := heq_a_at j2
      rw [evalStep_Cm_a_at, evalStep_Ap_a_at] at hi
      rw [if_pos rfl] at hi
      exact (one_ne_zero_of_nge5 n hn) hi.symm
    | Am j2 =>
      exfalso
      have hi := heq_a_at j2
      rw [evalStep_Cm_a_at, evalStep_Am_a_at] at hi
      rw [if_pos rfl] at hi
      exact (negFin_ne_zero_of_nge5 n hn) hi.symm
    | Cp j2 =>
      -- The GOOD case: j1 = j2 = i.
      by_cases hj1 : i = j1
      · by_cases hj2 : i = j2
        · -- w = torusZero
          apply Prod.ext
          · funext j
            rw [hwa1 j, evalStep_Cm_a_at]
            rfl
          · funext j
            rw [hwc1 j, evalStep_Cm_c_at, single_at]
            by_cases hj : j = i
            · have hjj1 : j = j1 := hj.trans hj1
              rw [if_pos hj, if_pos hjj1]
              show (1 : Fin n) + negFin n = (torusZero k n : Torus k n).2 j
              have h1n : (1 : Fin n) + negFin n = 0 := one_add_negFin_zero n (by omega : 1 ≤ n)
              rw [h1n]
              rfl
            · have hj' : j ≠ j1 := fun h => hj (h.trans hj1.symm)
              rw [if_neg hj, if_neg hj']
              show (0 : Fin n) + 0 = (torusZero k n : Torus k n).2 j
              rw [Fin.add_zero]
              rfl
        · exfalso
          have hi := heq_c_at j2
          rw [evalStep_Cm_c_at, evalStep_Cp_c_at] at hi
          rw [single_at, single_at] at hi
          have hne : j2 ≠ i := fun h => hj2 h.symm
          have hne' : j2 ≠ j1 := fun h => hj2 (hj1.trans h.symm)
          rw [if_neg hne, if_neg hne'] at hi
          rw [if_neg hne, if_pos rfl] at hi
          rw [Fin.zero_add, Fin.zero_add] at hi
          exact (one_ne_zero_of_nge5 n hn) hi.symm
      · exfalso
        have hi := heq_c_at j1
        rw [evalStep_Cm_c_at, evalStep_Cp_c_at] at hi
        rw [single_at, single_at] at hi
        have hne : j1 ≠ i := fun h => hj1 h.symm
        rw [if_neg hne, if_pos rfl] at hi
        rw [if_neg hne] at hi
        rw [Fin.zero_add] at hi
        by_cases hj1j2 : j1 = j2
        · rw [if_pos hj1j2] at hi
          rw [Fin.zero_add] at hi
          exact (one_ne_negFin_of_nge5 n hn) hi.symm
        · rw [if_neg hj1j2] at hi
          rw [Fin.zero_add] at hi
          exact (negFin_ne_zero_of_nge5 n hn) hi
    | Cm j2 =>
      -- All s1=Cm, s2=Cm cases contradict (analogous to AAxis Am-Am).
      exfalso
      have hi := heq_c_at i
      rw [evalStep_Cm_c_at, evalStep_Cm_c_at] at hi
      rw [single_at, single_at] at hi
      rw [if_pos rfl, if_pos rfl] at hi
      by_cases hj1 : i = j1
      · by_cases hj2 : i = j2
        · rw [if_pos hj1, if_pos hj2] at hi
          have h3 : (1 : Fin n) + negFin n = 0 := one_add_negFin_zero n (by omega)
          rw [h3] at hi
          exact (negFin_add_negFin_ne_zero_in_Fin n hn) hi.symm
        · rw [if_pos hj1, if_neg hj2] at hi
          rw [Fin.add_zero] at hi
          have h3 : (1 : Fin n) + negFin n = 0 := one_add_negFin_zero n (by omega)
          rw [h3] at hi
          exact (negFin_ne_zero_of_nge5 n hn) hi.symm
      · by_cases hj2 : i = j2
        · rw [if_neg hj1, if_pos hj2] at hi
          rw [Fin.add_zero] at hi
          exact (negFin_add_negFin_ne_one_in_Fin n hn) hi.symm
        · rw [if_neg hj1, if_neg hj2] at hi
          rw [Fin.add_zero, Fin.add_zero] at hi
          exact (one_ne_negFin_of_nge5 n hn) hi

/-- For `d = (neg, CAxis i)`, derive `w = torusZero`.  Symmetric to CAxis-pos. -/
private theorem opposite_origin_CAxis_neg
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) (i : Fin k) (w : Torus k n)
    (s1 : Step k) (s2 : Step k)
    (hs1 : w = torusStep s1 (signedAxisPoint ((Sign.neg, Axis.CAxis i) : SignedAxis k)))
    (hs2 : w = torusStep s2 (signedAxisPoint ((Sign.pos, Axis.CAxis i) : SignedAxis k))) :
    w = torusZero k n :=
  opposite_origin_CAxis_pos hn i w s2 s1 hs2 hs1

/-- **Stage 3b.**  If `d` and `opposite d` share a torus-adjacency neighbour, that
neighbour is the origin. -/
theorem opposite_common_neighbour_is_origin
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) (d : SignedAxis k) (w : Torus k n)
    (h1 : torusAdj (signedAxisPoint d) w)
    (h2 : torusAdj (signedAxisPoint (opposite d)) w) :
    w = torusZero k n := by
  obtain ⟨s1, hs1⟩ := h1
  obtain ⟨s2, hs2⟩ := h2
  rcases d with ⟨sd, axd⟩
  cases sd with
  | pos =>
    cases axd with
    | AAxis i => exact opposite_origin_AAxis_pos hn i w s1 s2 hs1 hs2
    | CAxis i => exact opposite_origin_CAxis_pos hn i w s1 s2 hs1 hs2
  | neg =>
    cases axd with
    | AAxis i => exact opposite_origin_AAxis_neg hn i w s1 s2 hs1 hs2
    | CAxis i => exact opposite_origin_CAxis_neg hn i w s1 s2 hs1 hs2

/-! ## Stage 4 — the graph-local opposite-pair invariant -/

/-- `oppositeAtOrigin u v` says: both `u` and `v` are torus-adjacent to the
origin, they're distinct, and every torus-adjacency-neighbour of both `u` and
`v` is itself the origin.  This is the graph-local property that pairs up the
`4k` non-zero torus-adjacency neighbours of `torusZero` into `2k` opposite
pairs (Stage 4 below).  Crucially, the property is preserved by any rooted
torus automorphism (Stage 8d-3). -/
def oppositeAtOrigin {k n : Nat} [NeZero n] (u v : Torus k n) : Prop :=
  torusAdj (torusZero k n) u ∧
  torusAdj (torusZero k n) v ∧
  u ≠ v ∧
  ∀ w, torusAdj u w → torusAdj v w → w = torusZero k n

/-- **Stage 4.**  For two signed axes `d` and `e`, the graph-local property
`oppositeAtOrigin (signedAxisPoint d) (signedAxisPoint e)` is equivalent to
`e = opposite d`. -/
theorem oppositeAtOrigin_iff
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) (d e : SignedAxis k) :
    oppositeAtOrigin (signedAxisPoint d : Torus k n) (signedAxisPoint e) ↔ e = opposite d := by
  constructor
  · -- Forward: oppositeAtOrigin (signedAxisPoint d) (signedAxisPoint e) → e = opposite d.
    rintro ⟨hud, hvd, hne, hcomm⟩
    -- Contrapositive: e ≠ opposite d → contradiction.
    by_cases hde : d = e
    · -- d = e: signedAxisPoint d = signedAxisPoint e, contradicts hne.
      exfalso
      apply hne
      rw [hde]
    · -- d ≠ e.
      by_cases heop : e = opposite d
      · exact heop
      · -- d ≠ e ∧ e ≠ opposite d: use common_neighbour_of_not_opposite.
        exfalso
        obtain ⟨w, hw_ne, hw_d, hw_e⟩ := common_neighbour_of_not_opposite hn d e heop hde
        exact hw_ne (hcomm w hw_d hw_e)
  · -- Reverse: e = opposite d → 4-conjunct.
    intro heop
    subst heop
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- torusAdj (torusZero k n) (signedAxisPoint d): witness signedAxisStep d.
      refine ⟨signedAxisStep d, ?_⟩
      rfl
    · -- torusAdj (torusZero k n) (signedAxisPoint (opposite d)): witness signedAxisStep (opposite d).
      refine ⟨signedAxisStep (opposite d), ?_⟩
      rfl
    · -- signedAxisPoint d ≠ signedAxisPoint (opposite d).
      intro h
      have : d = opposite d := signedAxisPoint_inj hn h
      -- d = opposite d means d.1 = (opposite d).1. But (opposite d).1 = oppSign d.1, distinct from d.1.
      rcases d with ⟨sd, axd⟩
      cases sd with
      | pos =>
        have := congrArg Prod.fst this
        cases this
      | neg =>
        have := congrArg Prod.fst this
        cases this
    · -- ∀ w, torusAdj (signedAxisPoint d) w → torusAdj (signedAxisPoint (opposite d)) w → w = torusZero.
      intro w hwd hwod
      exact opposite_common_neighbour_is_origin hn d w hwd hwod

/-! ## Stage 5 — `TorusAut` and the rooted-axis-permutation `rootDirMap` (packet 8d-3)

`TorusAut k n` packages a bijection on `Torus k n` that preserves `torusAdj`
(both directions, `↔`).  A `BlackAut k n` descends to a `TorusAut k n` via
`torusMap` (`BlackAut.toTorusAut`), using `torusMap_adj_iff` for the iff and
`torusMap_inv_left` / `torusMap_inv_right` for the two-sided inverse.

A `TorusAut` is *rooted* if it fixes `torusZero`.  A rooted `TorusAut` carries
each `oppositeAtOrigin` pair to an `oppositeAtOrigin` pair
(`map_oppositeAtOrigin`).  Combined with `origin_torusAdj_iff_signedAxis`, this
gives `rootDirMap F hF hn : SignedAxis k → SignedAxis k`, the *root-direction
map*, defined by `F (signedAxisPoint d) = signedAxisPoint (rootDirMap d)`
(`rootDirMap_spec`).  `rootDirMap` is a bijection (`rootDirMap_bijective`) and
commutes with the sign-flip involution `opposite` (`rootDirMap_preserves_opposite`),
i.e. it is a signed permutation of axes.
-/

/-- **The torus automorphism structure.**  A bijection of `Torus k n` that
preserves `torusAdj` in both directions.  The structure is independent of any
ambient bound on `n`; `BlackAut.toTorusAut` consumes `hn : 5 ≤ n` because the
`map_adj` field uses `torusMap_adj_iff` (which needs `hn`). -/
structure TorusAut (k n : Nat) [NeZero k] [NeZero n] where
  toFun : Torus k n → Torus k n
  invFun : Torus k n → Torus k n
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  map_adj : ∀ {v w}, torusAdj v w ↔ torusAdj (toFun v) (toFun w)

/-- Apply a `TorusAut` directly: `F v` means `F.toFun v`. -/
instance (k n : Nat) [NeZero k] [NeZero n] : CoeFun (TorusAut k n)
    (fun _ => Torus k n → Torus k n) := ⟨TorusAut.toFun⟩

/-- A `TorusAut` is injective. -/
theorem TorusAut.injective {k n : Nat} [NeZero k] [NeZero n] (F : TorusAut k n)
    {u v : Torus k n} (h : F.toFun u = F.toFun v) : u = v :=
  calc u = F.invFun (F.toFun u) := (F.left_inv u).symm
    _ = F.invFun (F.toFun v) := by rw [h]
    _ = v := F.left_inv v

/-- A `TorusAut` is surjective: `F.invFun v` is a preimage of `v`. -/
theorem TorusAut.surjective {k n : Nat} [NeZero k] [NeZero n] (F : TorusAut k n)
    (v : Torus k n) : ∃ u, F.toFun u = v := ⟨F.invFun v, F.right_inv v⟩

/-- The inverse `TorusAut`: swap `toFun`/`invFun` and flip the `map_adj` iff. -/
def TorusAut.inv {k n : Nat} [NeZero k] [NeZero n] (F : TorusAut k n) : TorusAut k n where
  toFun := F.invFun
  invFun := F.toFun
  left_inv := F.right_inv
  right_inv := F.left_inv
  map_adj := fun {v w} => by
    -- `torusAdj v w ↔ torusAdj (F.invFun v) (F.invFun w)`.
    -- Apply `F.map_adj` at `F.invFun v`, `F.invFun w`, then rewrite by `F.right_inv`.
    have hh := @TorusAut.map_adj _ _ _ _ F (F.invFun v) (F.invFun w)
    rw [F.right_inv, F.right_inv] at hh
    exact hh.symm

/-- Underlying map of `TorusAut.inv F` is `F.invFun`. -/
theorem TorusAut.inv_toFun {k n : Nat} [NeZero k] [NeZero n] (F : TorusAut k n)
    (v : Torus k n) : (TorusAut.inv F).toFun v = F.invFun v := rfl

/-! ### Descent of `BlackAut` to `TorusAut` -/

/-- **A `BlackAut` descends to a `TorusAut`.**  The map is `torusMap φ`; the
inverse is `torusMap (BlackAut.inv k n φ)` (i.e., `torusMap` of the inverse
black-graph automorphism).  Inverse laws are `torusMap_inv_left` /
`torusMap_inv_right`; adjacency preservation is `torusMap_adj_iff`. -/
def BlackAut.toTorusAut {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut k n) : TorusAut k n where
  toFun := torusMap φ
  invFun := torusMap (BlackAut.inv k n φ)
  left_inv := torusMap_inv_left hn φ
  right_inv := torusMap_inv_right hn φ
  map_adj := fun {v w} => torusMap_adj_iff hn φ v w

/-! ### Rooted torus automorphisms -/

/-- A `TorusAut` is *rooted* if it fixes the origin `torusZero`. -/
def TorusAut.Rooted {k n : Nat} [NeZero k] [NeZero n] (F : TorusAut k n) : Prop :=
  F.toFun (torusZero k n) = torusZero k n

/-- **The inverse of a rooted `TorusAut` is rooted.**  If `F` fixes the origin,
then `F.invFun` fixes it too: substituting `torusZero = F.toFun torusZero`
inside `F.invFun` collapses by `left_inv`. -/
theorem TorusAut.inv_rooted {k n : Nat} [NeZero k] [NeZero n] {F : TorusAut k n}
    (hF : F.Rooted) : (TorusAut.inv F).Rooted := by
  -- `(TorusAut.inv F).toFun (torusZero) = F.invFun (torusZero)`.
  show F.invFun (torusZero k n) = torusZero k n
  -- Substitute `torusZero = F.toFun torusZero` in the argument (LHS), then
  -- close by `F.left_inv`.
  calc F.invFun (torusZero k n)
      = F.invFun (F.toFun (torusZero k n)) := by rw [hF]
    _ = torusZero k n := F.left_inv _

/-! ### Preservation of `oppositeAtOrigin` by a rooted `TorusAut` -/

/-- **A rooted `TorusAut` preserves the `oppositeAtOrigin` relation.**

`oppositeAtOrigin` is graph-theoretic: it is the conjunction of
`torusAdj (torusZero) u`, `torusAdj (torusZero) v`, `u ≠ v`, and a universal
"every common torus-adjacency-neighbour is the origin" clause.  Each conjunct
transports along `F`:

* `torusAdj` is preserved by `F.map_adj` (forward direction);
* the origin `torusZero` is preserved by `hF`;
* distinctness is preserved by `F.injective`;
* the universal clause is preserved because (i) given a common neighbour `w'`
  of `F u` and `F v`, the preimage `F.invFun w'` is a common neighbour of `u`
  and `v` (by `F.map_adj` reverse plus `F.right_inv`), so it must equal the
  origin; (ii) then `w' = F (F.invFun w') = F (torusZero) = torusZero` by
  `F.right_inv` and `hF`. -/
theorem TorusAut.map_oppositeAtOrigin {k n : Nat} [NeZero k] [NeZero n]
    {F : TorusAut k n} (hF : F.Rooted) {u v : Torus k n}
    (h : oppositeAtOrigin u v) :
    oppositeAtOrigin (F.toFun u) (F.toFun v) := by
  obtain ⟨h1, h2, hne, hcomm⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `torusAdj (torusZero) (F u)`: rewrite `torusZero = F (torusZero)` by `hF`,
    -- then apply `F.map_adj` forward to `h1`.
    rw [show torusZero k n = F.toFun (torusZero k n) from hF.symm]
    exact F.map_adj.mp h1
  · -- `torusAdj (torusZero) (F v)`: same argument with `h2`.
    rw [show torusZero k n = F.toFun (torusZero k n) from hF.symm]
    exact F.map_adj.mp h2
  · -- `F u ≠ F v`: from `hne` by `F.injective` contrapositive.
    intro hFuv
    exact hne (F.injective hFuv)
  · -- `∀ w', torusAdj (F u) w' → torusAdj (F v) w' → w' = torusZero`.
    intro w' hw'_u hw'_v
    -- The preimage `F.invFun w'` is a common neighbour of `u` and `v`.
    -- (i) `torusAdj u (F.invFun w')`: by `F.map_adj`, this is equivalent to
    --     `torusAdj (F u) (F (F.invFun w'))`; rewrite by `F.right_inv` to get
    --     `torusAdj (F u) w'`, which is `hw'_u`.
    have hu_pre : torusAdj u (F.invFun w') := by
      have hh : torusAdj u (F.invFun w') ↔ torusAdj (F.toFun u) (F.toFun (F.invFun w')) :=
        F.map_adj
      rw [F.right_inv] at hh
      exact hh.mpr hw'_u
    have hv_pre : torusAdj v (F.invFun w') := by
      have hh : torusAdj v (F.invFun w') ↔ torusAdj (F.toFun v) (F.toFun (F.invFun w')) :=
        F.map_adj
      rw [F.right_inv] at hh
      exact hh.mpr hw'_v
    -- By the universal clause `hcomm`, the preimage is the origin.
    have hpre_zero : F.invFun w' = torusZero k n := hcomm (F.invFun w') hu_pre hv_pre
    -- Push through: `w' = F (F.invFun w') = F (torusZero) = torusZero`.
    have hw'_zero : w' = torusZero k n := by
      have := F.right_inv w'
      rw [hpre_zero] at this
      rw [← this, hF]
    exact hw'_zero

/-! ### The root-direction map and its specification -/

/-- **Helper.**  If `F` is rooted and `d : SignedAxis k`, then
`F (signedAxisPoint d)` is a `torusAdj`-neighbour of `torusZero`.

`signedAxisPoint d` is a neighbour of the origin (by
`origin_torusAdj_iff_signedAxis` reverse direction).  Apply `F.map_adj`
forward and use `hF` on the LHS endpoint. -/
private theorem rootDirMap_neighbour {k n : Nat} [NeZero k] [NeZero n]
    {F : TorusAut k n} (hF : F.Rooted) (d : SignedAxis k) :
    torusAdj (torusZero k n) (F.toFun (signedAxisPoint d)) := by
  -- `torusAdj (torusZero) (signedAxisPoint d)` from the reverse direction of
  -- `origin_torusAdj_iff_signedAxis`.
  have hd : torusAdj (torusZero k n) (signedAxisPoint d) :=
    (origin_torusAdj_iff_signedAxis (signedAxisPoint d)).mpr ⟨d, rfl⟩
  -- Apply `F.map_adj`.
  have hF_d : torusAdj (F.toFun (torusZero k n)) (F.toFun (signedAxisPoint d)) :=
    F.map_adj.mp hd
  -- Rewrite the LHS via `hF`.
  rw [hF] at hF_d
  exact hF_d

/-- **The root-direction map.**  For a rooted `TorusAut F` and `n ≥ 5`,
`rootDirMap F hF hn d` is the unique signed axis `d'` such that
`F (signedAxisPoint d) = signedAxisPoint d'`.  Defined via `Classical.choose`
on the existential from `origin_torusAdj_iff_signedAxis`. -/
noncomputable def rootDirMap {k n : Nat} [NeZero k] [NeZero n] (F : TorusAut k n)
    (hF : F.Rooted) (hn : 5 ≤ n) (d : SignedAxis k) : SignedAxis k :=
  Classical.choose
    ((origin_torusAdj_iff_signedAxis (F.toFun (signedAxisPoint d))).mp
      (rootDirMap_neighbour hF d))

/-- **Specification of `rootDirMap`.**  `F (signedAxisPoint d) = signedAxisPoint
(rootDirMap F hF hn d)`. -/
theorem rootDirMap_spec {k n : Nat} [NeZero k] [NeZero n] (F : TorusAut k n)
    (hF : F.Rooted) (hn : 5 ≤ n) (d : SignedAxis k) :
    F.toFun (signedAxisPoint d) = signedAxisPoint (rootDirMap F hF hn d) :=
  Classical.choose_spec
    ((origin_torusAdj_iff_signedAxis (F.toFun (signedAxisPoint d))).mp
      (rootDirMap_neighbour hF d))

/-! ### Bijectivity of `rootDirMap` -/

/-- **Injectivity of `rootDirMap`.**  If `rootDirMap d = rootDirMap e`, then
both `F (signedAxisPoint d)` and `F (signedAxisPoint e)` equal the same
`signedAxisPoint`, so `F (signedAxisPoint d) = F (signedAxisPoint e)`, then
`signedAxisPoint d = signedAxisPoint e` by `F.injective`, then `d = e` by
`signedAxisPoint_inj`. -/
theorem rootDirMap_injective {k n : Nat} [NeZero k] [NeZero n] (F : TorusAut k n)
    (hF : F.Rooted) (hn : 5 ≤ n) :
    Function.Injective (rootDirMap F hF hn) := by
  intro d e hde
  have hFd : F.toFun (signedAxisPoint d) = signedAxisPoint (rootDirMap F hF hn d) :=
    rootDirMap_spec F hF hn d
  have hFe : F.toFun (signedAxisPoint e) = signedAxisPoint (rootDirMap F hF hn e) :=
    rootDirMap_spec F hF hn e
  rw [hde] at hFd
  have hFeq : F.toFun (signedAxisPoint d) = F.toFun (signedAxisPoint e) := hFd.trans hFe.symm
  have hpts : (signedAxisPoint d : Torus k n) = signedAxisPoint e := F.injective hFeq
  exact signedAxisPoint_inj hn hpts

/-- **Surjectivity of `rootDirMap`.**  Given `d' : SignedAxis k`, set
`d := rootDirMap F.inv (inv_rooted hF) hn d'`.  Then by `rootDirMap_spec` on
`F.inv`,
  `F.invFun (signedAxisPoint d') = signedAxisPoint d`,
and applying `F.toFun` to both sides and using `F.right_inv`,
  `signedAxisPoint d' = F.toFun (signedAxisPoint d) = signedAxisPoint (rootDirMap F hF hn d)`.
Then `signedAxisPoint_inj` gives `d' = rootDirMap d`. -/
theorem rootDirMap_surjective {k n : Nat} [NeZero k] [NeZero n] (F : TorusAut k n)
    (hF : F.Rooted) (hn : 5 ≤ n) :
    Function.Surjective (rootDirMap F hF hn) := by
  intro d'
  -- Preimage candidate uses the inverse `TorusAut`.
  let Finv : TorusAut k n := TorusAut.inv F
  have hFinv_rooted : Finv.Rooted := TorusAut.inv_rooted hF
  refine ⟨rootDirMap Finv hFinv_rooted hn d', ?_⟩
  -- `Finv.toFun (signedAxisPoint d') = signedAxisPoint (rootDirMap Finv ... d')`,
  -- and `Finv.toFun = F.invFun` definitionally.
  have hinv_spec :
      Finv.toFun (signedAxisPoint d') =
        signedAxisPoint (rootDirMap Finv hFinv_rooted hn d') :=
    rootDirMap_spec Finv hFinv_rooted hn d'
  have hinv_apply : Finv.toFun (signedAxisPoint d') = F.invFun (signedAxisPoint d') := rfl
  rw [hinv_apply] at hinv_spec
  -- Apply `F.toFun` to both sides; use `F.right_inv` to cancel.
  have happly : F.toFun (F.invFun (signedAxisPoint d')) =
      F.toFun (signedAxisPoint (rootDirMap Finv hFinv_rooted hn d')) := by
    rw [hinv_spec]
  rw [F.right_inv] at happly
  -- `signedAxisPoint d' = signedAxisPoint (rootDirMap F hF hn (rootDirMap Finv ... d'))`.
  have hFd : F.toFun (signedAxisPoint (rootDirMap Finv hFinv_rooted hn d')) =
      signedAxisPoint (rootDirMap F hF hn (rootDirMap Finv hFinv_rooted hn d')) :=
    rootDirMap_spec F hF hn (rootDirMap Finv hFinv_rooted hn d')
  rw [hFd] at happly
  -- Conclude by `signedAxisPoint_inj`.
  exact (signedAxisPoint_inj hn happly).symm

/-- **`rootDirMap` is a bijection of `SignedAxis k`** — packaged as the pair
of `Injective`/`Surjective`, since core Lean has no `Function.Bijective`. -/
theorem rootDirMap_bijective {k n : Nat} [NeZero k] [NeZero n] (F : TorusAut k n)
    (hF : F.Rooted) (hn : 5 ≤ n) :
    Function.Injective (rootDirMap F hF hn) ∧ Function.Surjective (rootDirMap F hF hn) :=
  ⟨rootDirMap_injective F hF hn, rootDirMap_surjective F hF hn⟩

/-! ### `rootDirMap` commutes with `opposite` -/

/-- **`rootDirMap` is a signed permutation: it commutes with `opposite`.**

By `oppositeAtOrigin_iff` reverse direction (instantiated at `d` and `opposite d`),
`(signedAxisPoint d, signedAxisPoint (opposite d))` satisfies `oppositeAtOrigin`.
A rooted `TorusAut` preserves `oppositeAtOrigin` (`map_oppositeAtOrigin`), so
`(F (signedAxisPoint d), F (signedAxisPoint (opposite d)))` satisfies
`oppositeAtOrigin`.  By `rootDirMap_spec`, these are
`(signedAxisPoint (rootDirMap d), signedAxisPoint (rootDirMap (opposite d)))`.
Then `oppositeAtOrigin_iff` forward direction gives
`rootDirMap (opposite d) = opposite (rootDirMap d)`. -/
theorem rootDirMap_preserves_opposite {k n : Nat} [NeZero k] [NeZero n]
    (F : TorusAut k n) (hF : F.Rooted) (hn : 5 ≤ n) (d : SignedAxis k) :
    rootDirMap F hF hn (opposite d) = opposite (rootDirMap F hF hn d) := by
  -- (i) `(signedAxisPoint d, signedAxisPoint (opposite d))` is `oppositeAtOrigin`.
  have hopp : oppositeAtOrigin (signedAxisPoint d : Torus k n) (signedAxisPoint (opposite d)) :=
    (oppositeAtOrigin_iff hn d (opposite d)).mpr rfl
  -- (ii) `F` preserves `oppositeAtOrigin`.
  have hFopp : oppositeAtOrigin (F.toFun (signedAxisPoint d : Torus k n))
      (F.toFun (signedAxisPoint (opposite d))) :=
    TorusAut.map_oppositeAtOrigin hF hopp
  -- (iii) Rewrite by `rootDirMap_spec`.
  rw [rootDirMap_spec F hF hn d, rootDirMap_spec F hF hn (opposite d)] at hFopp
  -- (iv) Now apply `oppositeAtOrigin_iff` forward direction.
  have hd' : rootDirMap F hF hn (opposite d) = opposite (rootDirMap F hF hn d) :=
    (oppositeAtOrigin_iff hn (rootDirMap F hF hn d) (rootDirMap F hF hn (opposite d))).mp hFopp
  exact hd'

/-! ## Stage 6 — translation, iterated steps, and the local opposite invariant (packet 8e-2a)

This stage prepares the local invariants used in 8e-2 to prove axis cycles are
preserved under a rooted `TorusAut`.  Three deliverables:

  * `oppositeAt x u v` — the *translated* opposite-pair predicate (the
    `oppositeAtOrigin` formula with `torusZero` replaced by an arbitrary
    base point `x`).
  * `oppositeAt_origin_iff_oppositeAtOrigin` — the trivial bridge.
  * `oppositeAt_torusStep_iff` — for any `x` and any signed axes `d, e`, the
    pair `(torusStep d x, torusStep e x)` is locally opposite at `x` iff
    `e = opposite d`.

The proof of `oppositeAt_torusStep_iff` uses *translation invariance*: there is
a pointwise bijection `torusTranslate x : Torus k n → Torus k n` (with inverse
`torusUntranslate x`) that sends the origin to `x`, commutes with `torusStep`,
and preserves `torusAdj` in both directions.  Combined with `oppositeAtOrigin_iff`
at `(d, e)` for the origin case, this gives the full statement.

The TorusAut version `TorusAut.map_oppositeAt` does not need translation: it is
a direct conjunct-by-conjunct transport (graph-level), structurally parallel to
`TorusAut.map_oppositeAtOrigin` but with an arbitrary base point.
-/

/-! ### Iterated torus step -/

/-- Iterate `torusStep s` a `Nat`-indexed number of times. -/
def torusStepIter {k n : Nat} [NeZero n] (s : Step k) : Nat → Torus k n → Torus k n
  | 0, v => v
  | r+1, v => torusStep s (torusStepIter s r v)

/-! ### The translated opposite-pair predicate `oppositeAt` -/

/-- **Local opposite-pair predicate.**  The translation of `oppositeAtOrigin`
to an arbitrary base point `x`: `u` and `v` are both `torusAdj`-neighbours of
`x`, are distinct, and the only common `torusAdj`-neighbour of `u` and `v` is
`x`. -/
def oppositeAt {k n : Nat} [NeZero n] (x u v : Torus k n) : Prop :=
  torusAdj x u ∧ torusAdj x v ∧ u ≠ v ∧ ∀ w, torusAdj u w → torusAdj v w → w = x

/-- **Bridge: `oppositeAt` at the origin is `oppositeAtOrigin`.**  The two
definitions differ only in the literal placement of `torusZero`. -/
theorem oppositeAt_origin_iff_oppositeAtOrigin
    {k n : Nat} [NeZero n] (u v : Torus k n) :
    oppositeAt (torusZero k n) u v ↔ oppositeAtOrigin u v := Iff.rfl

/-! ### Fin n add-assoc helper -/

/-- Right-side associativity for `Fin n` addition.  Standalone helper for the
translation lemmas. -/
private theorem Fin_add_assoc {n : Nat} [NeZero n] (a b c : Fin n) :
    a + b + c = a + (b + c) := by
  apply Fin.ext
  show ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n
  have h1 : ((a.val + b.val) % n + c.val) % n = (a.val + b.val + c.val) % n :=
    Nat.mod_add_mod (a.val + b.val) n c.val
  have h2 : (a.val + (b.val + c.val) % n) % n = (a.val + (b.val + c.val)) % n := by
    rw [Nat.add_mod a ((b.val+c.val) % n) n]
    rw [Nat.mod_mod]
    rw [← Nat.add_mod]
  rw [h1, h2, Nat.add_assoc]

/-- `Fin n` subtraction cancellation: `(a - b) + b = a`. -/
private theorem Fin_sub_add_cancel {n : Nat} [NeZero n] (a b : Fin n) :
    a - b + b = a := by
  apply Fin.ext
  show ((n - b.val + a.val) % n + b.val) % n = a.val
  rw [Nat.mod_add_mod]
  have hb : b.val < n := b.isLt
  have ha : a.val < n := a.isLt
  have heq : n - b.val + a.val + b.val = a.val + n := by omega
  rw [heq, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt ha

/-- `Fin n` subtraction cancellation: `a + b - b = a`. -/
private theorem Fin_add_sub_cancel {n : Nat} [NeZero n] (a b : Fin n) :
    a + b - b = a := by
  apply Fin.ext
  show (n - b.val + (a.val + b.val) % n) % n = a.val
  -- Push the modulo: `(n - b + (a + b) % n) % n = (n - b + (a + b)) % n`.
  have hshift : (n - b.val + (a.val + b.val) % n) % n = (n - b.val + (a.val + b.val)) % n := by
    rw [Nat.add_mod (n - b.val) ((a.val + b.val) % n) n, Nat.mod_mod]
    rw [← Nat.add_mod]
  rw [hshift]
  have hb : b.val < n := b.isLt
  have ha : a.val < n := a.isLt
  have heq : n - b.val + (a.val + b.val) = a.val + n := by omega
  rw [heq, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt ha

/-! ### Translation on the torus -/

/-- **Pointwise torus translation by `x`.**  Componentwise addition in each
coordinate. -/
def torusTranslate {k n : Nat} [NeZero n] (x v : Torus k n) : Torus k n :=
  ((fun i => x.1 i + v.1 i), (fun i => x.2 i + v.2 i))

/-- **Pointwise torus inverse-translation by `x`.**  Componentwise subtraction in
each coordinate. -/
def torusUntranslate {k n : Nat} [NeZero n] (x v : Torus k n) : Torus k n :=
  ((fun i => v.1 i - x.1 i), (fun i => v.2 i - x.2 i))

/-- Translation at the origin is the identity on the first argument:
`torusTranslate x torusZero = x`. -/
theorem torusTranslate_zero {k n : Nat} [NeZero n] (x : Torus k n) :
    torusTranslate x (torusZero k n) = x := by
  apply Prod.ext
  · funext i; show x.1 i + 0 = x.1 i
    exact Fin.ext (by show (x.1 i).val % n = (x.1 i).val; exact Nat.mod_eq_of_lt (x.1 i).isLt)
  · funext i; show x.2 i + 0 = x.2 i
    exact Fin.ext (by show (x.2 i).val % n = (x.2 i).val; exact Nat.mod_eq_of_lt (x.2 i).isLt)

/-- **Translation and untranslation are inverses (left).**  Untranslating then
translating recovers the input. -/
theorem torusTranslate_untranslate {k n : Nat} [NeZero n] (x v : Torus k n) :
    torusTranslate x (torusUntranslate x v) = v := by
  apply Prod.ext
  · funext i; show x.1 i + (v.1 i - x.1 i) = v.1 i
    -- Goal: x + (v - x) = v.  Rewrite by add-comm and use sub-add-cancel.
    have h : v.1 i - x.1 i + x.1 i = v.1 i := Fin_sub_add_cancel (v.1 i) (x.1 i)
    -- Now need x + (v - x) = (v - x) + x.
    have hcomm : x.1 i + (v.1 i - x.1 i) = (v.1 i - x.1 i) + x.1 i := by
      apply Fin.ext
      show ((x.1 i).val + (v.1 i - x.1 i).val) % n = ((v.1 i - x.1 i).val + (x.1 i).val) % n
      congr 1; omega
    rw [hcomm]; exact h
  · funext i; show x.2 i + (v.2 i - x.2 i) = v.2 i
    have h : v.2 i - x.2 i + x.2 i = v.2 i := Fin_sub_add_cancel (v.2 i) (x.2 i)
    have hcomm : x.2 i + (v.2 i - x.2 i) = (v.2 i - x.2 i) + x.2 i := by
      apply Fin.ext
      show ((x.2 i).val + (v.2 i - x.2 i).val) % n = ((v.2 i - x.2 i).val + (x.2 i).val) % n
      congr 1; omega
    rw [hcomm]; exact h

/-- **Translation and untranslation are inverses (right).**  Translating then
untranslating recovers the input. -/
theorem torusUntranslate_translate {k n : Nat} [NeZero n] (x v : Torus k n) :
    torusUntranslate x (torusTranslate x v) = v := by
  apply Prod.ext
  · funext i; show (x.1 i + v.1 i) - x.1 i = v.1 i
    -- Goal: (x + v) - x = v.  Rewrite by add-comm to (v + x) - x and use add_sub_cancel.
    have hcomm : (x.1 i) + (v.1 i) = (v.1 i) + (x.1 i) := by
      apply Fin.ext
      show ((x.1 i).val + (v.1 i).val) % n = ((v.1 i).val + (x.1 i).val) % n
      congr 1; omega
    rw [hcomm]
    exact Fin_add_sub_cancel (v.1 i) (x.1 i)
  · funext i; show (x.2 i + v.2 i) - x.2 i = v.2 i
    have hcomm : (x.2 i) + (v.2 i) = (v.2 i) + (x.2 i) := by
      apply Fin.ext
      show ((x.2 i).val + (v.2 i).val) % n = ((v.2 i).val + (x.2 i).val) % n
      congr 1; omega
    rw [hcomm]
    exact Fin_add_sub_cancel (v.2 i) (x.2 i)

/-- **Translation commutes with `torusStep`.**  Stepping then translating is the
same as translating then stepping (the step adds a basis vector to each
coordinate; addition is commutative). -/
theorem torusStep_torusTranslate {k n : Nat} [NeZero n] (s : Step k) (x v : Torus k n) :
    torusStep s (torusTranslate x v) = torusTranslate x (torusStep s v) := by
  apply Prod.ext
  · funext i
    show (x.1 i + v.1 i) + (evalStep s).a i = x.1 i + (v.1 i + (evalStep s).a i)
    exact Fin_add_assoc _ _ _
  · funext i
    show (x.2 i + v.2 i) + (evalStep s).c i = x.2 i + (v.2 i + (evalStep s).c i)
    exact Fin_add_assoc _ _ _

/-- **Translation preserves `torusAdj` (forward).** -/
theorem torusAdj_torusTranslate_of_torusAdj {k n : Nat} [NeZero n]
    {x v w : Torus k n} (h : torusAdj v w) :
    torusAdj (torusTranslate x v) (torusTranslate x w) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, ?_⟩
  rw [hs]
  exact (torusStep_torusTranslate s x v).symm

/-- **Translation preserves `torusAdj` (iff).**  Translation by `x` is a
bijection that preserves the adjacency relation in both directions. -/
theorem torusAdj_torusTranslate_iff {k n : Nat} [NeZero n] (x v w : Torus k n) :
    torusAdj (torusTranslate x v) (torusTranslate x w) ↔ torusAdj v w := by
  constructor
  · intro h
    -- Apply the forward lemma to the *untranslated* pair: `torusAdj` between
    -- `torusUntranslate x (torusTranslate x v) = v` and similarly for `w`.
    have hfwd : torusAdj (torusTranslate (torusUntranslate x x)
                          (torusTranslate x v))
                         (torusTranslate (torusUntranslate x x)
                          (torusTranslate x w)) := by
      -- Apply the forward lemma in the same direction, with base = torusUntranslate x x.
      exact torusAdj_torusTranslate_of_torusAdj (x := torusUntranslate x x) h
    -- Alternative: use the explicit untranslate bijection.  Simpler argument:
    -- translate by `-x` (i.e. apply `torusUntranslate x` componentwise).  But
    -- `torusUntranslate x` is not literally `torusTranslate (-x)`.  Do it
    -- componentwise.  We extract a step `s` from `h` and use `torusStep`
    -- commutation directly.
    obtain ⟨s, hs⟩ := h
    refine ⟨s, ?_⟩
    -- `hs : torusTranslate x w = torusStep s (torusTranslate x v)`.
    -- Apply `torusUntranslate x` to both sides.
    have h1 : torusUntranslate x (torusTranslate x w)
              = torusUntranslate x (torusStep s (torusTranslate x v)) := by rw [hs]
    rw [torusUntranslate_translate] at h1
    rw [torusStep_torusTranslate, torusUntranslate_translate] at h1
    exact h1
  · exact torusAdj_torusTranslate_of_torusAdj

/-! ### Translation of `oppositeAt` -/

/-- **Translation transports `oppositeAt`.**  If `oppositeAt y u v`, then for
the translate, `oppositeAt (torusTranslate x y) (torusTranslate x u) (torusTranslate x v)`.
-/
theorem oppositeAt_torusTranslate
    {k n : Nat} [NeZero n] {x y u v : Torus k n} (h : oppositeAt y u v) :
    oppositeAt (torusTranslate x y) (torusTranslate x u) (torusTranslate x v) := by
  obtain ⟨h1, h2, hne, hcomm⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (torusAdj_torusTranslate_iff x y u).mpr h1
  · exact (torusAdj_torusTranslate_iff x y v).mpr h2
  · intro heq
    -- `torusTranslate x u = torusTranslate x v` ⇒ `u = v` by left-inverse.
    apply hne
    have hu : torusUntranslate x (torusTranslate x u) = u := torusUntranslate_translate x u
    have hv : torusUntranslate x (torusTranslate x v) = v := torusUntranslate_translate x v
    have h' : torusUntranslate x (torusTranslate x u)
              = torusUntranslate x (torusTranslate x v) := by rw [heq]
    rw [hu, hv] at h'
    exact h'
  · intro w' hw'_u hw'_v
    -- Let w := torusUntranslate x w'.  Then translate(w) = w'.
    let w : Torus k n := torusUntranslate x w'
    have hw_eq : torusTranslate x w = w' := torusTranslate_untranslate x w'
    -- `torusAdj (torusTranslate x u) w' = torusAdj (torusTranslate x u) (torusTranslate x w)`.
    rw [← hw_eq] at hw'_u hw'_v
    have hu_w : torusAdj u w := (torusAdj_torusTranslate_iff x u w).mp hw'_u
    have hv_w : torusAdj v w := (torusAdj_torusTranslate_iff x v w).mp hw'_v
    -- By the original common-neighbour clause, `w = y`.
    have hw_y : w = y := hcomm w hu_w hv_w
    -- Hence `w' = torusTranslate x w = torusTranslate x y`.
    rw [← hw_eq, hw_y]

/-! ### Reverse translation (translate at `oppositeAt y` from a translated source) -/

/-- The reverse of `oppositeAt_torusTranslate`: translating *back* via
`torusUntranslate x`.  This is `oppositeAt_torusTranslate` applied at the
target after rewriting `y = torusTranslate x (torusUntranslate x y)`. -/
theorem oppositeAt_torusUntranslate
    {k n : Nat} [NeZero n] {x y u v : Torus k n}
    (h : oppositeAt (torusTranslate x y) (torusTranslate x u) (torusTranslate x v)) :
    oppositeAt y u v := by
  -- Derive directly using the bijection `torusUntranslate x` for the
  -- common-neighbour clause; the first three conjuncts unfold via
  -- `torusAdj_torusTranslate_iff` and injectivity.
  obtain ⟨h1, h2, hne, hcomm⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (torusAdj_torusTranslate_iff x y u).mp h1
  · exact (torusAdj_torusTranslate_iff x y v).mp h2
  · intro heq
    apply hne
    rw [heq]
  · intro w' hw'_u hw'_v
    -- Translate `w'` forward and apply hcomm.
    have hu' : torusAdj (torusTranslate x u) (torusTranslate x w') :=
      (torusAdj_torusTranslate_iff x u w').mpr hw'_u
    have hv' : torusAdj (torusTranslate x v) (torusTranslate x w') :=
      (torusAdj_torusTranslate_iff x v w').mpr hw'_v
    have hxw : torusTranslate x w' = torusTranslate x y := hcomm _ hu' hv'
    -- Cancel by injectivity of `torusTranslate x`.
    have hu : torusUntranslate x (torusTranslate x w') = w' := torusUntranslate_translate x w'
    have hv : torusUntranslate x (torusTranslate x y) = y := torusUntranslate_translate x y
    have heqU : torusUntranslate x (torusTranslate x w')
                = torusUntranslate x (torusTranslate x y) := by rw [hxw]
    rw [hu, hv] at heqU
    exact heqU

/-! ### The local opposite invariant -/

/-- **The core lemma of packet 8e-2a.**  For any base point `x` and any signed
axes `d, e`, the local opposite-pair predicate holds iff `e = opposite d`.

Proof.  `(torusStep d x, torusStep e x) = (torusTranslate x (signedAxisPoint d),
torusTranslate x (signedAxisPoint e))`, since `signedAxisPoint d = torusStep d
torusZero` and `torusStep s (torusTranslate x torusZero) = torusTranslate x
(torusStep s torusZero) = torusTranslate x (signedAxisPoint s')`.  Then by
`oppositeAt_torusTranslate` and `oppositeAt_torusUntranslate`, the predicate at
`x` is equivalent to the predicate at `torusZero`, which by
`oppositeAt_origin_iff_oppositeAtOrigin` and `oppositeAtOrigin_iff` is
equivalent to `e = opposite d`. -/
theorem oppositeAt_torusStep_iff {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    (x : Torus k n) (d e : SignedAxis k) :
    oppositeAt x (torusStep (signedAxisStep d) x) (torusStep (signedAxisStep e) x)
      ↔ e = opposite d := by
  -- First, express `torusStep s x` as `torusTranslate x (signedAxisPoint s)`.
  have hd : torusStep (signedAxisStep d) x = torusTranslate x (signedAxisPoint d) := by
    -- `signedAxisPoint d = torusStep d torusZero`; translate + step commute.
    show torusStep (signedAxisStep d) x = torusTranslate x (torusStep (signedAxisStep d) (torusZero k n))
    -- Both sides equal `torusTranslate x (torusStep d torusZero)` = `torusStep d (torusTranslate x torusZero)`
    -- and `torusTranslate x torusZero = x`.
    rw [← torusStep_torusTranslate, torusTranslate_zero]
  have he : torusStep (signedAxisStep e) x = torusTranslate x (signedAxisPoint e) := by
    show torusStep (signedAxisStep e) x = torusTranslate x (torusStep (signedAxisStep e) (torusZero k n))
    rw [← torusStep_torusTranslate, torusTranslate_zero]
  -- Rewrite the goal in translated form.
  rw [hd, he]
  -- The translated predicate is equivalent to the origin predicate.
  have hbridge :
      oppositeAt x (torusTranslate x (signedAxisPoint d))
                   (torusTranslate x (signedAxisPoint e))
        ↔ oppositeAt (torusZero k n) (signedAxisPoint d) (signedAxisPoint e) := by
    constructor
    · intro h
      -- `h : oppositeAt x (translate x ud) (translate x ue)`.  Rewrite `x` on the
      -- base as `translate x torusZero` first, then apply `oppositeAt_torusUntranslate`.
      have hxx : torusTranslate x (torusZero k n) = x := torusTranslate_zero x
      have h' : oppositeAt (torusTranslate x (torusZero k n))
                  (torusTranslate x (signedAxisPoint d))
                  (torusTranslate x (signedAxisPoint e)) := by rw [hxx]; exact h
      exact oppositeAt_torusUntranslate h'
    · intro h
      have h' := oppositeAt_torusTranslate (x := x) h
      rw [torusTranslate_zero] at h'
      exact h'
  rw [hbridge]
  -- Bridge to `oppositeAtOrigin`, then apply Stage 4's `oppositeAtOrigin_iff`.
  rw [oppositeAt_origin_iff_oppositeAtOrigin]
  exact oppositeAtOrigin_iff hn d e

/-! ### TorusAut transport of `oppositeAt` -/

/-- **A `TorusAut` (not necessarily rooted) preserves `oppositeAt`.**  The
property is purely graph-theoretic: each conjunct transports along `F` using
`F.map_adj` and the inverse `F.invFun` for the common-neighbour clause. -/
theorem TorusAut.map_oppositeAt {k n : Nat} [NeZero k] [NeZero n] (F : TorusAut k n)
    {x u v : Torus k n} (h : oppositeAt x u v) :
    oppositeAt (F x) (F u) (F v) := by
  obtain ⟨h1, h2, hne, hcomm⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `torusAdj (F x) (F u)` from `torusAdj x u` via `F.map_adj`.
    exact F.map_adj.mp h1
  · exact F.map_adj.mp h2
  · -- `F u ≠ F v` from `u ≠ v` via injectivity.
    intro hFuv
    exact hne (F.injective hFuv)
  · -- Universal clause: any common neighbour of `F u, F v` is `F x`.
    intro w' hw'_u hw'_v
    -- Preimage `F.invFun w'`.
    have hu_pre : torusAdj u (F.invFun w') := by
      have hh : torusAdj u (F.invFun w') ↔ torusAdj (F.toFun u) (F.toFun (F.invFun w')) :=
        F.map_adj
      rw [F.right_inv] at hh
      exact hh.mpr hw'_u
    have hv_pre : torusAdj v (F.invFun w') := by
      have hh : torusAdj v (F.invFun w') ↔ torusAdj (F.toFun v) (F.toFun (F.invFun w')) :=
        F.map_adj
      rw [F.right_inv] at hh
      exact hh.mpr hw'_v
    -- By the original common-neighbour clause, the preimage equals `x`.
    have hpre_x : F.invFun w' = x := hcomm (F.invFun w') hu_pre hv_pre
    -- Push through: `w' = F (F.invFun w') = F x`.
    have hround : F.toFun (F.invFun w') = w' := F.right_inv w'
    rw [hpre_x] at hround
    exact hround.symm

/-! ## Stage 7 — axis-cycle preservation (packet 8e-2b)

Goal: a rooted `TorusAut F` (for `n ≥ 5`) maps the iterated axis orbit of
`signedAxisStep d` (starting at `torusZero`) onto the iterated axis orbit of
`signedAxisStep (rootDirMap d)`.  The key step is the two-step induction:
given that `F` sends the `r`th and `(r+1)`th iterates correctly, the
`(r+2)`th iterate is determined by the `oppositeAt` predicate at the current
iterate together with the two existing iterates (the predecessor by `H2`
and the successor that we wish to identify).  Because a `TorusAut` preserves
`oppositeAt` and the local opposite predicate `oppositeAt_torusStep_iff`
classifies adjacent pairs around any base point, the next iterate must lie
along the image direction `rootDirMap d`. -/

/-! ### Helper H1 — single-step opposite-cancellation -/

/-- Coordinate sum cancellation: `single i 1 j + single i (negFin n) j = 0`. -/
private theorem single_one_plus_single_negFin {k n : Nat} [NeZero n]
    (i j : Fin k) :
    single i (1 : Fin n) j + single i (negFin n) j = 0 := by
  by_cases hj : j = i
  · have h1 : single i (1 : Fin n) j = (1 : Fin n) := by
      show (if j = i then (1 : Fin n) else 0) = (1 : Fin n)
      rw [if_pos hj]
    have h2 : single i (negFin n) j = negFin n := by
      show (if j = i then negFin n else 0) = negFin n
      rw [if_pos hj]
    rw [h1, h2]
    exact one_add_negFin_zero n (by have := pos_of_neZero n; omega)
  · have h1 : single i (1 : Fin n) j = (0 : Fin n) := by
      show (if j = i then (1 : Fin n) else 0) = (0 : Fin n)
      rw [if_neg hj]
    have h2 : single i (negFin n) j = (0 : Fin n) := by
      show (if j = i then negFin n else 0) = (0 : Fin n)
      rw [if_neg hj]
    rw [h1, h2]; exact Fin.add_zero _

/-- Coordinate sum cancellation (reversed order):
`single i (negFin n) j + single i 1 j = 0`. -/
private theorem single_negFin_plus_single_one {k n : Nat} [NeZero n]
    (i j : Fin k) :
    single i (negFin n) j + single i (1 : Fin n) j = 0 := by
  by_cases hj : j = i
  · have h1 : single i (negFin n) j = negFin n := by
      show (if j = i then negFin n else 0) = negFin n
      rw [if_pos hj]
    have h2 : single i (1 : Fin n) j = (1 : Fin n) := by
      show (if j = i then (1 : Fin n) else 0) = (1 : Fin n)
      rw [if_pos hj]
    rw [h1, h2]
    exact negFin_add_one_zero n (by have := pos_of_neZero n; omega)
  · have h1 : single i (negFin n) j = (0 : Fin n) := by
      show (if j = i then negFin n else 0) = (0 : Fin n)
      rw [if_neg hj]
    have h2 : single i (1 : Fin n) j = (0 : Fin n) := by
      show (if j = i then (1 : Fin n) else 0) = (0 : Fin n)
      rw [if_neg hj]
    rw [h1, h2]; exact Fin.add_zero _

/-- **H1.** Stepping by `signedAxisStep d` then by `signedAxisStep (opposite d)`
returns to the start point. -/
theorem torusStep_opposite_cancel {k n : Nat} [NeZero n]
    (d : SignedAxis k) (x : Torus k n) :
    torusStep (signedAxisStep (opposite d)) (torusStep (signedAxisStep d) x) = x := by
  rcases d with ⟨s, ax⟩
  cases s with
  | pos =>
    cases ax with
    | AAxis i =>
      -- d = (pos, AAxis i) ⇒ signedAxisStep d = Ap i, signedAxisStep (opposite d) = Am i.
      show torusStep (Step.Am i) (torusStep (Step.Ap i) x) = x
      apply Prod.ext
      · funext j
        show x.1 j + (evalStep (Step.Ap i)).a j + (evalStep (Step.Am i)).a j = x.1 j
        rw [evalStep_Ap_a, evalStep_Am_a]
        rw [Fin_add_assoc]
        rw [single_one_plus_single_negFin]
        exact Fin.add_zero _
      · funext j
        show x.2 j + (evalStep (Step.Ap i)).c j + (evalStep (Step.Am i)).c j = x.2 j
        rw [evalStep_Ap_c, evalStep_Am_c]
        show x.2 j + 0 + 0 = x.2 j
        rw [Fin.add_zero, Fin.add_zero]
    | CAxis i =>
      show torusStep (Step.Cm i) (torusStep (Step.Cp i) x) = x
      apply Prod.ext
      · funext j
        show x.1 j + (evalStep (Step.Cp i)).a j + (evalStep (Step.Cm i)).a j = x.1 j
        rw [evalStep_Cp_a, evalStep_Cm_a]
        show x.1 j + 0 + 0 = x.1 j
        rw [Fin.add_zero, Fin.add_zero]
      · funext j
        show x.2 j + (evalStep (Step.Cp i)).c j + (evalStep (Step.Cm i)).c j = x.2 j
        rw [evalStep_Cp_c, evalStep_Cm_c]
        rw [Fin_add_assoc]
        rw [single_one_plus_single_negFin]
        exact Fin.add_zero _
  | neg =>
    cases ax with
    | AAxis i =>
      -- d = (neg, AAxis i) ⇒ signedAxisStep d = Am i, signedAxisStep (opposite d) = Ap i.
      show torusStep (Step.Ap i) (torusStep (Step.Am i) x) = x
      apply Prod.ext
      · funext j
        show x.1 j + (evalStep (Step.Am i)).a j + (evalStep (Step.Ap i)).a j = x.1 j
        rw [evalStep_Am_a, evalStep_Ap_a]
        rw [Fin_add_assoc]
        rw [single_negFin_plus_single_one]
        exact Fin.add_zero _
      · funext j
        show x.2 j + (evalStep (Step.Am i)).c j + (evalStep (Step.Ap i)).c j = x.2 j
        rw [evalStep_Am_c, evalStep_Ap_c]
        show x.2 j + 0 + 0 = x.2 j
        rw [Fin.add_zero, Fin.add_zero]
    | CAxis i =>
      show torusStep (Step.Cp i) (torusStep (Step.Cm i) x) = x
      apply Prod.ext
      · funext j
        show x.1 j + (evalStep (Step.Cm i)).a j + (evalStep (Step.Cp i)).a j = x.1 j
        rw [evalStep_Cm_a, evalStep_Cp_a]
        show x.1 j + 0 + 0 = x.1 j
        rw [Fin.add_zero, Fin.add_zero]
      · funext j
        show x.2 j + (evalStep (Step.Cm i)).c j + (evalStep (Step.Cp i)).c j = x.2 j
        rw [evalStep_Cm_c, evalStep_Cp_c]
        rw [Fin_add_assoc]
        rw [single_negFin_plus_single_one]
        exact Fin.add_zero _

/-- **H1, reversed.** Stepping by `signedAxisStep (opposite d)` then by
`signedAxisStep d` returns to the start point.  Derived from
`torusStep_opposite_cancel` applied at `opposite d` with the involution
`opposite_opposite`. -/
theorem torusStep_opposite_cancel_rev {k n : Nat} [NeZero n]
    (d : SignedAxis k) (x : Torus k n) :
    torusStep (signedAxisStep d) (torusStep (signedAxisStep (opposite d)) x) = x := by
  have h := torusStep_opposite_cancel (opposite d) x
  rw [opposite_opposite] at h
  exact h

/-! ### Helper H2 — iter predecessor via opposite step -/

/-- **H2.**  Stepping back by `signedAxisStep (opposite d)` from the
`(r+1)`th iterate yields the `r`th iterate. -/
theorem torusStep_opposite_torusStepIter_succ {k n : Nat} [NeZero n]
    (d : SignedAxis k) (r : Nat) :
    torusStep (signedAxisStep (opposite d))
        (torusStepIter (signedAxisStep d) (r+1) (torusZero k n))
      = torusStepIter (signedAxisStep d) r (torusZero k n) := by
  -- `torusStepIter d (r+1) z = torusStep d (torusStepIter d r z)`, then apply H1.
  show torusStep (signedAxisStep (opposite d))
      (torusStep (signedAxisStep d) (torusStepIter (signedAxisStep d) r (torusZero k n)))
    = torusStepIter (signedAxisStep d) r (torusZero k n)
  exact torusStep_opposite_cancel d (torusStepIter (signedAxisStep d) r (torusZero k n))

/-! ### Helper H3 — local adjacency classification -/

/-- Inverse of `signedAxisStep`: every `Step k` arises from some
`SignedAxis k`. -/
def stepToSignedAxis {k : Nat} : Step k → SignedAxis k
  | Step.Ap i => (Sign.pos, Axis.AAxis i)
  | Step.Am i => (Sign.neg, Axis.AAxis i)
  | Step.Cp i => (Sign.pos, Axis.CAxis i)
  | Step.Cm i => (Sign.neg, Axis.CAxis i)

/-- `signedAxisStep ∘ stepToSignedAxis = id`. -/
@[simp] theorem signedAxisStep_stepToSignedAxis {k : Nat} (s : Step k) :
    signedAxisStep (stepToSignedAxis s) = s := by
  cases s <;> rfl

/-- **H3.**  Adjacency `torusAdj x y` is equivalent to the existence of a
signed axis `e` with `y = torusStep (signedAxisStep e) x`. -/
theorem torusAdj_iff_exists_signedAxis {k n : Nat} [NeZero n] (x y : Torus k n) :
    torusAdj x y ↔ ∃ e : SignedAxis k, y = torusStep (signedAxisStep e) x := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨stepToSignedAxis s, ?_⟩
    rw [signedAxisStep_stepToSignedAxis]; exact hs
  · rintro ⟨e, he⟩
    exact ⟨signedAxisStep e, he⟩

/-! ### Main targets — axis-iteration preservation and the `Fin n` corollary -/

/-- **T1 (core induction).** For a rooted `TorusAut F` and `n ≥ 5`, the
`r`th iterate of `signedAxisStep d` starting at `torusZero` is sent by `F`
to the corresponding iterate of `signedAxisStep (rootDirMap F hF hn d)`.

Proof.  Two-step induction.  The base cases (`r = 0` and `r = 1`) are
direct: `F torusZero = torusZero` (from `hF`); and `F (signedAxisPoint d) =
signedAxisPoint (rootDirMap d)` (from `rootDirMap_spec`).  The step (`r+2`)
uses the local opposite invariant `oppositeAt_torusStep_iff` together with
the helpers H1–H3 and `TorusAut.map_oppositeAt`. -/
theorem axis_iter_preservation {k n : Nat} [NeZero k] [NeZero n]
    (F : TorusAut k n) (hF : F.Rooted) (hn : 5 ≤ n)
    (d : SignedAxis k) (r : Nat) :
    F.toFun (torusStepIter (signedAxisStep d) r (torusZero k n))
      = torusStepIter (signedAxisStep (rootDirMap F hF hn d)) r (torusZero k n) := by
  -- Abbreviate the image direction.  We use a Lean `let` (in scope inside the
  -- subgoals); fold/unfold by definitional equality.
  let d' : SignedAxis k := rootDirMap F hF hn d
  -- Define the per-step proposition.
  let P : Nat → Prop := fun r =>
    F.toFun (torusStepIter (signedAxisStep d) r (torusZero k n))
      = torusStepIter (signedAxisStep d') r (torusZero k n)
  -- Base: `P 0`.
  have base0 : P 0 := by
    show F.toFun (torusZero k n) = torusZero k n
    exact hF
  -- Base: `P 1`.
  have base1 : P 1 := by
    -- LHS = F (torusStep d torusZero) = F (signedAxisPoint d) = signedAxisPoint d'.
    -- RHS = torusStep d' (torusStepIter d' 0 torusZero) = torusStep d' torusZero = signedAxisPoint d'.
    show F.toFun (torusStep (signedAxisStep d) (torusStepIter (signedAxisStep d) 0 (torusZero k n)))
      = torusStep (signedAxisStep d') (torusStepIter (signedAxisStep d') 0 (torusZero k n))
    show F.toFun (torusStep (signedAxisStep d) (torusZero k n))
      = torusStep (signedAxisStep d') (torusZero k n)
    -- `signedAxisPoint d = torusStep (signedAxisStep d) torusZero` by definition.
    have hpd : (signedAxisPoint d : Torus k n) = torusStep (signedAxisStep d) (torusZero k n) := rfl
    have hpd' : (signedAxisPoint d' : Torus k n) = torusStep (signedAxisStep d') (torusZero k n) := rfl
    rw [← hpd, ← hpd']
    -- Apply rootDirMap_spec.
    exact rootDirMap_spec F hF hn d
  -- Step: from `P r` and `P (r+1)`, derive `P (r+2)`.
  have step : ∀ r, P r → P (r+1) → P (r+2) := by
    intro r ihPrev ihCurr
    -- The current iterate and its predecessor (in the d-orbit) and successor.
    -- We work with `xCur = torusStepIter d (r+1) torusZero` everywhere; the
    -- predecessor `prev` and successor `nxt` are then equal to one-step
    -- back/forward at `xCur`.
    have hxCur :
        torusStepIter (signedAxisStep d) (r+1) (torusZero k n)
          = torusStep (signedAxisStep d) (torusStepIter (signedAxisStep d) r (torusZero k n)) := rfl
    have hxCur' :
        torusStepIter (signedAxisStep d') (r+1) (torusZero k n)
          = torusStep (signedAxisStep d') (torusStepIter (signedAxisStep d') r (torusZero k n)) := rfl
    -- Unfold `P (r+1)` (current IH) and `P r` (prev IH) into named hypotheses.
    have ihC : F.toFun (torusStepIter (signedAxisStep d) (r+1) (torusZero k n))
              = torusStepIter (signedAxisStep d') (r+1) (torusZero k n) := ihCurr
    have ihP : F.toFun (torusStepIter (signedAxisStep d) r (torusZero k n))
              = torusStepIter (signedAxisStep d') r (torusZero k n) := ihPrev
    -- Abbreviate the three iterates around xCur (using `have` for the equations).
    -- prev_eq: torusStepIter d r torusZero = torusStep (opposite d) (torusStepIter d (r+1) torusZero).
    have hprev_eq :
        torusStepIter (signedAxisStep d) r (torusZero k n)
          = torusStep (signedAxisStep (opposite d))
              (torusStepIter (signedAxisStep d) (r+1) (torusZero k n)) :=
      (torusStep_opposite_torusStepIter_succ d r).symm
    have hprev'_eq :
        torusStepIter (signedAxisStep d') r (torusZero k n)
          = torusStep (signedAxisStep (opposite d'))
              (torusStepIter (signedAxisStep d') (r+1) (torusZero k n)) :=
      (torusStep_opposite_torusStepIter_succ d' r).symm
    -- nxt_eq: torusStepIter d (r+2) torusZero = torusStep d (torusStepIter d (r+1) torusZero).
    have hnxt_eq :
        torusStepIter (signedAxisStep d) (r+2) (torusZero k n)
          = torusStep (signedAxisStep d)
              (torusStepIter (signedAxisStep d) (r+1) (torusZero k n)) := rfl
    have hnxt'_eq :
        torusStepIter (signedAxisStep d') (r+2) (torusZero k n)
          = torusStep (signedAxisStep d')
              (torusStepIter (signedAxisStep d') (r+1) (torusZero k n)) := rfl
    -- Local opposite predicate at xCur (= torusStepIter d (r+1) torusZero).
    have hopp_x :
        oppositeAt (torusStepIter (signedAxisStep d) (r+1) (torusZero k n))
            (torusStep (signedAxisStep (opposite d))
              (torusStepIter (signedAxisStep d) (r+1) (torusZero k n)))
            (torusStep (signedAxisStep d)
              (torusStepIter (signedAxisStep d) (r+1) (torusZero k n))) := by
      rw [oppositeAt_torusStep_iff hn
            (torusStepIter (signedAxisStep d) (r+1) (torusZero k n)) (opposite d) d]
      rw [opposite_opposite]
    -- Translate `hopp_x` into `oppositeAt xCur prev nxt`.
    have hopp :
        oppositeAt (torusStepIter (signedAxisStep d) (r+1) (torusZero k n))
            (torusStepIter (signedAxisStep d) r (torusZero k n))
            (torusStepIter (signedAxisStep d) (r+2) (torusZero k n)) := by
      rw [hprev_eq, hnxt_eq]; exact hopp_x
    -- Push along F.
    have hFopp :
        oppositeAt
          (F.toFun (torusStepIter (signedAxisStep d) (r+1) (torusZero k n)))
          (F.toFun (torusStepIter (signedAxisStep d) r (torusZero k n)))
          (F.toFun (torusStepIter (signedAxisStep d) (r+2) (torusZero k n))) :=
      F.map_oppositeAt hopp
    rw [ihC, ihP] at hFopp
    -- Adjacency to F nxt — extract a signed axis e.
    have hadj : torusAdj (torusStepIter (signedAxisStep d') (r+1) (torusZero k n))
                 (F.toFun (torusStepIter (signedAxisStep d) (r+2) (torusZero k n))) := hFopp.2.1
    rcases (torusAdj_iff_exists_signedAxis
              (torusStepIter (signedAxisStep d') (r+1) (torusZero k n))
              (F.toFun (torusStepIter (signedAxisStep d) (r+2) (torusZero k n)))).mp hadj
      with ⟨e, heq⟩
    -- Rewrite `F nxt = torusStep e xCur'` in hFopp; substitute `prev' = step (opp d') xCur'`.
    rw [heq, hprev'_eq] at hFopp
    -- Apply oppositeAt_torusStep_iff at xCur' to extract e = opposite (opposite d') = d'.
    have he_eq : e = opposite (opposite d') :=
      (oppositeAt_torusStep_iff hn
        (torusStepIter (signedAxisStep d') (r+1) (torusZero k n))
        (opposite d') e).mp hFopp
    rw [opposite_opposite] at he_eq
    -- Goal: `F nxt = nxt'`, i.e., `F (torusStepIter d (r+2) torusZero) =
    -- torusStepIter d' (r+2) torusZero`.
    show F.toFun (torusStepIter (signedAxisStep d) (r+2) (torusZero k n))
      = torusStepIter (signedAxisStep d') (r+2) (torusZero k n)
    rw [heq, he_eq, hnxt'_eq]
  -- Bundle: prove `∀ r, P r ∧ P (r+1)` by single-step induction on `r`.
  suffices h : ∀ r, P r ∧ P (r+1) from (h r).1
  intro r
  induction r with
  | zero => exact ⟨base0, base1⟩
  | succ r ih => exact ⟨ih.2, step r ih.1 ih.2⟩

/-- **T2 (Fin n corollary).**  Specialisation of `axis_iter_preservation` to
indices `m : Fin n`. -/
theorem axis_cycle_preservation {k n : Nat} [NeZero k] [NeZero n]
    (F : TorusAut k n) (hF : F.Rooted) (hn : 5 ≤ n)
    (d : SignedAxis k) (m : Fin n) :
    F.toFun (torusStepIter (signedAxisStep d) m.val (torusZero k n))
      = torusStepIter (signedAxisStep (rootDirMap F hF hn d)) m.val (torusZero k n) :=
  axis_iter_preservation F hF hn d m.val

/-! ## Stage 8 — diagonal preservation (packet 8e-3)

For non-opposite distinct signed axes `d, e`, the *diagonal point*
`torusDiagonal d e := torusStep (signedAxisStep e) (signedAxisPoint d)` is the
unique non-origin common `torusAdj`-neighbour of `signedAxisPoint d` and
`signedAxisPoint e` (Stage 3a gave its existence; this stage gives uniqueness).
Then a rooted `TorusAut` sends the source-side diagonal to the image-side
diagonal: `F (torusDiagonal d e) = torusDiagonal (rootDirMap d) (rootDirMap e)`. -/

/-- The diagonal point for two signed axes: step from `signedAxisPoint d` along
`signedAxisStep e`.  By `torusStep_comm` this also equals stepping from
`signedAxisPoint e` along `signedAxisStep d` (`torusDiagonal_symm`). -/
def torusDiagonal {k n : Nat} [NeZero n] (d e : SignedAxis k) : Torus k n :=
  torusStep (signedAxisStep e) (signedAxisPoint d)

/-- `torusDiagonal d e` is `torusAdj`-adjacent to `signedAxisPoint d`. -/
theorem torusAdj_signedAxisPoint_torusDiagonal {k n : Nat} [NeZero n]
    (d e : SignedAxis k) :
    torusAdj (signedAxisPoint d : Torus k n) (torusDiagonal d e) :=
  ⟨signedAxisStep e, rfl⟩

/-- `torusDiagonal d e` is `torusAdj`-adjacent to `signedAxisPoint e`. -/
theorem torusAdj_signedAxisPoint_torusDiagonal' {k n : Nat} [NeZero n]
    (d e : SignedAxis k) :
    torusAdj (signedAxisPoint e : Torus k n) (torusDiagonal d e) := by
  refine ⟨signedAxisStep d, ?_⟩
  show torusDiagonal d e = torusStep (signedAxisStep d) (signedAxisPoint e)
  unfold torusDiagonal signedAxisPoint
  exact torusStep_comm _ _ _

/-- For `d ≠ e` and `e ≠ opposite d`, the diagonal is not the origin.  This
inlines the AAxis/CAxis kind case-split that already lives in
`common_neighbour_of_not_opposite` (which witnesses with `torusDiagonal d e`). -/
theorem torusDiagonal_ne_torusZero {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    {d e : SignedAxis k} (hde : d ≠ e) (hne : e ≠ opposite d) :
    (torusDiagonal d e : Torus k n) ≠ torusZero k n := by
  -- Re-prove inline; `common_neighbour_of_not_opposite`'s witness is `torusDiagonal`.
  have hne_ax : d.2 ≠ e.2 := by
    intro h
    rcases sameAxis_cases d e h with h1 | h2
    · exact hde h1
    · exact hne h2
  unfold torusDiagonal
  rcases d with ⟨sd, axd⟩
  rcases e with ⟨se, axe⟩
  intro hwz
  cases axd with
  | AAxis id =>
    cases axe with
    | AAxis ie =>
      have hii : id ≠ ie := fun h => hne_ax (by rw [h])
      have hw1 := congrArg Prod.fst hwz
      have hw1_at_ie := congrFun hw1 ie
      show False
      rw [show ((torusStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k))
                   (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k)) : Torus k n).1 ie)
                = signVal n se from ?_] at hw1_at_ie
      · have : (torusZero k n : Torus k n).1 ie = (0 : Fin n) := rfl
        rw [this] at hw1_at_ie
        exact (signVal_ne_zero hn se) hw1_at_ie
      · show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).1 ie +
               (evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)) : X k n).a ie =
             signVal n se
        rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_AAxis]
        rw [single_at_ne (signVal n sd) (fun h => hii h.symm)]
        rw [single_at_self]
        exact Fin.zero_add _
    | CAxis ie =>
      have hw1 := congrArg Prod.fst hwz
      have hw1_at_id := congrFun hw1 id
      show False
      rw [show ((torusStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k))
                   (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k)) : Torus k n).1 id)
                = signVal n sd from ?_] at hw1_at_id
      · have : (torusZero k n : Torus k n).1 id = (0 : Fin n) := rfl
        rw [this] at hw1_at_id
        exact (signVal_ne_zero hn sd) hw1_at_id
      · show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).1 id +
               (evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)) : X k n).a id =
             signVal n sd
        rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_CAxis]
        rw [single_at_self]
        show signVal n sd + 0 = signVal n sd
        exact Fin.add_zero _
  | CAxis id =>
    cases axe with
    | AAxis ie =>
      have hw2 := congrArg Prod.snd hwz
      have hw2_at_id := congrFun hw2 id
      show False
      rw [show ((torusStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k))
                   (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k)) : Torus k n).2 id)
                = signVal n sd from ?_] at hw2_at_id
      · have : (torusZero k n : Torus k n).2 id = (0 : Fin n) := rfl
        rw [this] at hw2_at_id
        exact (signVal_ne_zero hn sd) hw2_at_id
      · show (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 id +
               (evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)) : X k n).c id =
             signVal n sd
        rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_AAxis]
        rw [single_at_self]
        show signVal n sd + 0 = signVal n sd
        exact Fin.add_zero _
    | CAxis ie =>
      have hii : id ≠ ie := fun h => hne_ax (by rw [h])
      have hw2 := congrArg Prod.snd hwz
      have hw2_at_ie := congrFun hw2 ie
      show False
      rw [show ((torusStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k))
                   (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k)) : Torus k n).2 ie)
                = signVal n se from ?_] at hw2_at_ie
      · have : (torusZero k n : Torus k n).2 ie = (0 : Fin n) := rfl
        rw [this] at hw2_at_ie
        exact (signVal_ne_zero hn se) hw2_at_ie
      · show (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 ie +
               (evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)) : X k n).c ie =
             signVal n se
        rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_CAxis]
        rw [single_at_ne (signVal n sd) (fun h => hii h.symm)]
        rw [single_at_self]
        exact Fin.zero_add _

/-! ### Sign-arithmetic helpers used by the uniqueness proof -/

/-- `signVal n s` injection: at `n ≥ 5`, `signVal n s = signVal n t` iff `s = t`. -/
private theorem signVal_eq_iff {n : Nat} [NeZero n] (hn : 5 ≤ n) (s t : Sign) :
    signVal n s = signVal n t ↔ s = t := by
  cases s <;> cases t
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (one_ne_negFin_of_nge5 n hn), fun h => Sign.noConfusion h⟩
  · exact ⟨fun h => absurd h.symm (one_ne_negFin_of_nge5 n hn), fun h => Sign.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- If `signVal n s + signVal n t = 0` at `n ≥ 5`, then `t` is the opposite sign of `s`. -/
private theorem add_signVal_eq_zero_imp_opp {n : Nat} [NeZero n] (hn : 5 ≤ n) (s t : Sign)
    (h : signVal n s + signVal n t = 0) :
    (s = Sign.pos ∧ t = Sign.neg) ∨ (s = Sign.neg ∧ t = Sign.pos) := by
  cases s <;> cases t
  · exact absurd h (one_add_one_ne_zero_in_Fin n hn)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd h (negFin_add_negFin_ne_zero_in_Fin n hn)

/-- If `signVal n s = signVal n t + signVal n r` (at `n ≥ 5`), then by enumeration
the only solutions are: `s = pos, t = pos, r = ?` (impossible at n≥5, since `1 + 1 = 2 ≠ 1`)…
Actually no solutions exist.  This shows that adding two signVals cannot equal a third signVal. -/
private theorem signVal_ne_add {n : Nat} [NeZero n] (hn : 5 ≤ n) (s t r : Sign) :
    signVal n t + signVal n r ≠ signVal n s := by
  cases s <;> cases t <;> cases r
  · -- 1 + 1 = 1?
    exact one_add_one_ne_one_in_Fin n hn
  · -- 1 + negFin = 1?  But 1 + negFin = 0, so = 1 iff 0 = 1, false at n ≥ 5.
    intro h
    have : (1 : Fin n) + negFin n = (1 : Fin n) := h
    rw [one_add_negFin_zero n (by have := pos_of_neZero n; omega)] at this
    exact (one_ne_zero_of_nge5 n hn) this.symm
  · -- negFin + 1 = 1?
    intro h
    have : negFin n + (1 : Fin n) = (1 : Fin n) := h
    rw [negFin_add_one_zero n (by have := pos_of_neZero n; omega)] at this
    exact (one_ne_zero_of_nge5 n hn) this.symm
  · -- negFin + negFin = 1?
    intro h
    exact (negFin_add_negFin_ne_one_in_Fin n hn) h
  · -- 1 + 1 = negFin?
    exact one_add_one_ne_negFin_in_Fin n hn
  · -- 1 + negFin = negFin?  But 1 + negFin = 0, so = negFin iff 0 = negFin, false at n ≥ 5.
    intro h
    have : (1 : Fin n) + negFin n = negFin n := h
    rw [one_add_negFin_zero n (by have := pos_of_neZero n; omega)] at this
    exact (negFin_ne_zero_of_nge5 n hn) this.symm
  · -- negFin + 1 = negFin?  But negFin + 1 = 0.
    intro h
    have : negFin n + (1 : Fin n) = negFin n := h
    rw [negFin_add_one_zero n (by have := pos_of_neZero n; omega)] at this
    exact (negFin_ne_zero_of_nge5 n hn) this.symm
  · -- negFin + negFin = negFin?
    exact negFin_add_negFin_ne_negFin_in_Fin n hn

/-! ### Common-neighbour uniqueness — main theorem

We use `torusAdj_iff_exists_signedAxis` to switch from `Step k` to `SignedAxis k`
representations of the adjacency witnesses, then case-split on `(d.2, e.2)` axis
kinds.  In each kind-pair, the analysis pins down both signed-axis witnesses
uniquely to the "diagonal" configuration (modulo the excluded "origin"
configuration ruled out by `hw0`).
-/

/-- **Coordinate equation for diagonal at index `j` of `.a`.**  Computing
`(torusDiagonal d e).1 j` from the definition. -/
private theorem torusDiagonal_a_at_AAxis_AAxis {k n : Nat} [NeZero n]
    (sd se : Sign) (id ie j : Fin k) :
    (torusDiagonal ((sd, Axis.AAxis id) : SignedAxis k)
                   ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).1 j =
      single id (signVal n sd) j + (if j = ie then signVal n se else 0) := by
  unfold torusDiagonal
  show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).1 j +
        (evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)) : X k n).a j =
        _
  rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_AAxis]
  rfl

/-- `(torusDiagonal d e).2 j` for AA case is zero. -/
private theorem torusDiagonal_c_at_AAxis_AAxis {k n : Nat} [NeZero n]
    (sd se : Sign) (id ie j : Fin k) :
    (torusDiagonal ((sd, Axis.AAxis id) : SignedAxis k)
                   ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).2 j = 0 := by
  unfold torusDiagonal
  show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).2 j +
        (evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)) : X k n).c j = 0
  rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_AAxis]
  exact Fin.zero_add _

/-- AC: `(torusDiagonal d e).1 j` for d = (sd, AAxis id), e = (se, CAxis ie). -/
private theorem torusDiagonal_a_at_AAxis_CAxis {k n : Nat} [NeZero n]
    (sd se : Sign) (id ie j : Fin k) :
    (torusDiagonal ((sd, Axis.AAxis id) : SignedAxis k)
                   ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).1 j =
      single id (signVal n sd) j := by
  unfold torusDiagonal
  show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).1 j +
        (evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)) : X k n).a j =
        single id (signVal n sd) j
  rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_CAxis]
  exact Fin.add_zero _

/-- AC: `(torusDiagonal d e).2 j`. -/
private theorem torusDiagonal_c_at_AAxis_CAxis {k n : Nat} [NeZero n]
    (sd se : Sign) (id ie j : Fin k) :
    (torusDiagonal ((sd, Axis.AAxis id) : SignedAxis k)
                   ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).2 j =
      single ie (signVal n se) j := by
  unfold torusDiagonal
  show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).2 j +
        (evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)) : X k n).c j =
        single ie (signVal n se) j
  rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_CAxis]
  exact Fin.zero_add _

/-- CA: `(torusDiagonal d e).1 j` for d = (sd, CAxis id), e = (se, AAxis ie). -/
private theorem torusDiagonal_a_at_CAxis_AAxis {k n : Nat} [NeZero n]
    (sd se : Sign) (id ie j : Fin k) :
    (torusDiagonal ((sd, Axis.CAxis id) : SignedAxis k)
                   ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).1 j =
      single ie (signVal n se) j := by
  unfold torusDiagonal
  show (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).1 j +
        (evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)) : X k n).a j =
        single ie (signVal n se) j
  rw [signedAxisPoint_a_CAxis, evalStep_signedAxis_a_AAxis]
  exact Fin.zero_add _

/-- CA: `(torusDiagonal d e).2 j`. -/
private theorem torusDiagonal_c_at_CAxis_AAxis {k n : Nat} [NeZero n]
    (sd se : Sign) (id ie j : Fin k) :
    (torusDiagonal ((sd, Axis.CAxis id) : SignedAxis k)
                   ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).2 j =
      single id (signVal n sd) j := by
  unfold torusDiagonal
  show (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 j +
        (evalStep (signedAxisStep ((se, Axis.AAxis ie) : SignedAxis k)) : X k n).c j =
        single id (signVal n sd) j
  rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_AAxis]
  exact Fin.add_zero _

/-- CC: `(torusDiagonal d e).1 j`. -/
private theorem torusDiagonal_a_at_CAxis_CAxis {k n : Nat} [NeZero n]
    (sd se : Sign) (id ie j : Fin k) :
    (torusDiagonal ((sd, Axis.CAxis id) : SignedAxis k)
                   ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).1 j = 0 := by
  unfold torusDiagonal
  show (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).1 j +
        (evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)) : X k n).a j = 0
  rw [signedAxisPoint_a_CAxis, evalStep_signedAxis_a_CAxis]
  exact Fin.add_zero _

/-- CC: `(torusDiagonal d e).2 j`. -/
private theorem torusDiagonal_c_at_CAxis_CAxis {k n : Nat} [NeZero n]
    (sd se : Sign) (id ie j : Fin k) :
    (torusDiagonal ((sd, Axis.CAxis id) : SignedAxis k)
                   ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).2 j =
      single id (signVal n sd) j + (if j = ie then signVal n se else 0) := by
  unfold torusDiagonal
  show (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 j +
        (evalStep (signedAxisStep ((se, Axis.CAxis ie) : SignedAxis k)) : X k n).c j =
        _
  rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_CAxis]
  rfl

/-! ### `signVal`-based equality on `Fin n` -/

/-- `signVal s + signVal s = 0` ⟹ false at n ≥ 5. -/
private theorem signVal_self_add_ne_zero {n : Nat} [NeZero n] (hn : 5 ≤ n) (s : Sign) :
    signVal n s + signVal n s ≠ 0 := by
  cases s
  · exact one_add_one_ne_zero_in_Fin n hn
  · exact negFin_add_negFin_ne_zero_in_Fin n hn

/-- `signVal s + signVal s = signVal t` ⟹ false at n ≥ 5. -/
private theorem signVal_self_add_ne_signVal {n : Nat} [NeZero n] (hn : 5 ≤ n) (s t : Sign) :
    signVal n s + signVal n s ≠ signVal n t := by
  cases s <;> cases t
  · exact one_add_one_ne_one_in_Fin n hn
  · exact one_add_one_ne_negFin_in_Fin n hn
  · exact negFin_add_negFin_ne_one_in_Fin n hn
  · exact negFin_add_negFin_ne_negFin_in_Fin n hn

/-- Inverse sign at the symbol level (proof-of-opposite tooling). -/
private def oppSign : Sign → Sign
  | Sign.pos => Sign.neg
  | Sign.neg => Sign.pos

/-- `signVal (oppSign s) + signVal s = 0`. -/
private theorem oppSign_add_signVal_zero {n : Nat} [NeZero n] (s : Sign) :
    signVal n (oppSign s) + signVal n s = 0 := by
  have hn : 1 ≤ n := pos_of_neZero n
  cases s
  · show negFin n + (1 : Fin n) = 0; exact negFin_add_one_zero n hn
  · show (1 : Fin n) + negFin n = 0; exact one_add_negFin_zero n hn

/-- `signVal s + signVal (oppSign s) = 0`. -/
private theorem signVal_add_oppSign_zero {n : Nat} [NeZero n] (s : Sign) :
    signVal n s + signVal n (oppSign s) = 0 := by
  have hn : 1 ≤ n := pos_of_neZero n
  cases s
  · show (1 : Fin n) + negFin n = 0; exact one_add_negFin_zero n hn
  · show negFin n + (1 : Fin n) = 0; exact negFin_add_one_zero n hn

/-- For `t ≠ oppSign s`, `signVal s + signVal t ≠ 0` at `n ≥ 5`. -/
private theorem signVal_add_ne_zero_of_not_oppSign {n : Nat} [NeZero n] (hn : 5 ≤ n)
    (s t : Sign) (h : t ≠ oppSign s) : signVal n s + signVal n t ≠ 0 := by
  cases s <;> cases t
  · -- (pos, pos): signVal pos + signVal pos = 1 + 1 ≠ 0 at n ≥ 5.
    exact one_add_one_ne_zero_in_Fin n hn
  · -- (pos, neg): t = neg = oppSign pos, contradiction.
    exact absurd rfl h
  · -- (neg, pos): t = pos = oppSign neg, contradiction.
    exact absurd rfl h
  · -- (neg, neg): negFin + negFin ≠ 0 at n ≥ 5.
    exact negFin_add_negFin_ne_zero_in_Fin n hn

/-- `signVal s + signVal t = signVal r` is impossible at n ≥ 5 for any choice
of signs `s, t, r`. -/
private theorem signVal_add_signVal_ne_signVal {n : Nat} [NeZero n] (hn : 5 ≤ n)
    (s t r : Sign) : signVal n s + signVal n t ≠ signVal n r := by
  -- Enumerate the eight (s, t, r) sign combinations.
  cases s <;> cases t <;> cases r
  · exact one_add_one_ne_one_in_Fin n hn
  · exact one_add_one_ne_negFin_in_Fin n hn
  · -- 1 + negFin = 1?  But 1 + negFin = 0 ≠ 1.
    intro h
    have h1 : (1 : Fin n) + negFin n = (1 : Fin n) := h
    rw [one_add_negFin_zero n (by omega)] at h1
    exact (one_ne_zero_of_nge5 n hn) h1.symm
  · -- 1 + negFin = negFin?  But 1 + negFin = 0 ≠ negFin.
    intro h
    have h1 : (1 : Fin n) + negFin n = negFin n := h
    rw [one_add_negFin_zero n (by omega)] at h1
    exact (negFin_ne_zero_of_nge5 n hn) h1.symm
  · -- negFin + 1 = 1?  But negFin + 1 = 0 ≠ 1.
    intro h
    have h1 : negFin n + (1 : Fin n) = (1 : Fin n) := h
    rw [negFin_add_one_zero n (by omega)] at h1
    exact (one_ne_zero_of_nge5 n hn) h1.symm
  · -- negFin + 1 = negFin?  But negFin + 1 = 0 ≠ negFin.
    intro h
    have h1 : negFin n + (1 : Fin n) = negFin n := h
    rw [negFin_add_one_zero n (by omega)] at h1
    exact (negFin_ne_zero_of_nge5 n hn) h1.symm
  · -- negFin + negFin = 1?
    exact fun h => (negFin_add_negFin_ne_one_in_Fin n hn) h
  · exact negFin_add_negFin_ne_negFin_in_Fin n hn

/-! ### Subcase lemmas — for each axis-kind pair (id ≠ ie, or ⟨A, C⟩-mixed) -/

/-- **Coordinate-eq → match** for AA subcase.

If two single-coordinate vectors `single id (signVal sd) + single j1 (signVal sigma1)`
and `single ie (signVal se) + single j2 (signVal sigma2)` are equal (at every
index) and the "origin" configuration `(sigma1 = opp sd, j1 = id, sigma2 = opp se,
j2 = ie)` is excluded, then `(sigma1, j1) = (se, ie)` and `(sigma2, j2) = (sd, id)`. -/
private theorem AA_match_or_origin {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    {sd se sigma1 sigma2 : Sign} {id ie j1 j2 : Fin k} (hii : id ≠ ie)
    (ha : ∀ j, single id (signVal n sd) j + single j1 (signVal n sigma1) j
            = single ie (signVal n se) j + single j2 (signVal n sigma2) j)
    (hnotO : ¬(sigma1 = oppSign sd ∧ j1 = id ∧ sigma2 = oppSign se ∧ j2 = ie)) :
    sigma1 = se ∧ j1 = ie ∧ sigma2 = sd ∧ j2 = id := by
  -- Helper: evaluate `single i v j` to the case-split form.
  have single_at_helper : ∀ (i j : Fin k) (v : Fin n),
      single i v j = if j = i then v else 0 := fun _ _ _ => rfl
  -- Evaluate `ha` at j = ie.
  have ha_ie := ha ie
  rw [single_at_helper id ie (signVal n sd), single_at_helper j1 ie (signVal n sigma1),
      single_at_helper ie ie (signVal n se), single_at_helper j2 ie (signVal n sigma2)] at ha_ie
  rw [if_neg (fun h => hii h.symm), Fin.zero_add, if_pos rfl] at ha_ie
  -- ha_ie: (if ie = j1 then signVal sigma1 else 0) = signVal se + (if ie = j2 then signVal sigma2 else 0).
  -- Evaluate `ha` at j = id.
  have ha_id := ha id
  rw [single_at_helper id id (signVal n sd), single_at_helper j1 id (signVal n sigma1),
      single_at_helper ie id (signVal n se), single_at_helper j2 id (signVal n sigma2)] at ha_id
  rw [if_pos rfl, if_neg hii, Fin.zero_add] at ha_id
  -- ha_id: signVal sd + (if id = j1 then signVal sigma1 else 0) = (if id = j2 then signVal sigma2 else 0).
  by_cases hj1 : ie = j1
  · rw [if_pos hj1] at ha_ie
    by_cases hj2 : id = j2
    · rw [if_pos hj2] at ha_id
      have hidj1 : id ≠ j1 := fun h => hii (h.trans hj1.symm)
      rw [if_neg hidj1, Fin.add_zero] at ha_id
      have hsigma2 : sigma2 = sd := ((signVal_eq_iff hn sigma2 sd).mp ha_id.symm)
      have hiej2 : ie ≠ j2 := fun h => hii (hj2.trans h.symm)
      rw [if_neg hiej2, Fin.add_zero] at ha_ie
      have hsigma1 : sigma1 = se := (signVal_eq_iff hn sigma1 se).mp ha_ie
      exact ⟨hsigma1, hj1.symm, hsigma2, hj2.symm⟩
    · rw [if_neg hj2] at ha_id
      by_cases hidj1 : id = j1
      · exfalso; exact hii (hidj1.trans hj1.symm)
      · rw [if_neg hidj1, Fin.add_zero] at ha_id
        exact absurd ha_id (signVal_ne_zero hn sd)
  · rw [if_neg hj1] at ha_ie
    -- ha_ie : (0 : Fin n) = signVal n se + if ie = j2 then signVal n sigma2 else 0
    by_cases hj2 : ie = j2
    · rw [if_pos hj2] at ha_ie
      have h0 : signVal n se + signVal n sigma2 = 0 := ha_ie.symm
      -- Identify sigma2 = oppSign se via the helper, by classical case-splitting on signs.
      have hsigma2 : sigma2 = oppSign se := by
        cases hsg : sigma2
        all_goals (cases hse : se)
        all_goals (try rfl)
        all_goals (simp [oppSign])
        all_goals (try
          { exfalso
            subst hsg; subst hse
            exact (signVal_add_ne_zero_of_not_oppSign hn _ _ (by decide)) h0 })
        all_goals (first | rfl | (exfalso; subst hsg; subst hse;
                                  exact absurd h0
                                    (signVal_self_add_ne_zero hn _)))
      by_cases hidj2 : id = j2
      · exfalso; exact hii (hidj2.trans hj2.symm)
      · rw [if_neg hidj2] at ha_id
        by_cases hidj1 : id = j1
        · rw [if_pos hidj1] at ha_id
          have hsigma1 : sigma1 = oppSign sd := by
            cases hsg : sigma1
            all_goals (cases hsd : sd)
            all_goals (try rfl)
            all_goals (simp [oppSign])
            all_goals (try
              { exfalso
                subst hsg; subst hsd
                exact (signVal_add_ne_zero_of_not_oppSign hn _ _ (by decide)) ha_id })
            all_goals (first | rfl | (exfalso; subst hsg; subst hsd;
                                      exact absurd ha_id
                                        (signVal_self_add_ne_zero hn _)))
          exfalso; apply hnotO
          exact ⟨hsigma1, hidj1.symm, hsigma2, hj2.symm⟩
        · rw [if_neg hidj1, Fin.add_zero] at ha_id
          exact absurd ha_id (signVal_ne_zero hn sd)
    · rw [if_neg hj2, Fin.add_zero] at ha_ie
      exact absurd ha_ie.symm (signVal_ne_zero hn se)

/-- **CC analogue** of `AA_match_or_origin`.  Identical statement (the
coordinate equation is the same form, just on the c-coordinate). -/
private theorem CC_match_or_origin {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n)
    {sd se sigma1 sigma2 : Sign} {id ie j1 j2 : Fin k} (hii : id ≠ ie)
    (hc : ∀ j, single id (signVal n sd) j + single j1 (signVal n sigma1) j
            = single ie (signVal n se) j + single j2 (signVal n sigma2) j)
    (hnotO : ¬(sigma1 = oppSign sd ∧ j1 = id ∧ sigma2 = oppSign se ∧ j2 = ie)) :
    sigma1 = se ∧ j1 = ie ∧ sigma2 = sd ∧ j2 = id :=
  AA_match_or_origin hn hii hc hnotO

/-! ### Origin-collapsing helpers -/

/-- Stepping by `signedAxisStep (opposite d)` from `signedAxisPoint d` is the
origin.  (`torusStep (opp d) (signedAxisPoint d) = torusZero`.) -/
private theorem torusStep_opposite_signedAxisPoint
    {k n : Nat} [NeZero n] (d : SignedAxis k) :
    torusStep (signedAxisStep (opposite d)) (signedAxisPoint d : Torus k n) = torusZero k n := by
  show torusStep (signedAxisStep (opposite d))
        (torusStep (signedAxisStep d) (torusZero k n)) = torusZero k n
  exact torusStep_opposite_cancel d (torusZero k n)

/-! ### Main uniqueness theorem -/

/-- **Target 2 — common-neighbour uniqueness.**  For non-opposite distinct
signed axes `d, e` (at `n ≥ 5`), the only non-origin common torus-adjacency
neighbour of `signedAxisPoint d` and `signedAxisPoint e` is `torusDiagonal d e`. -/
theorem common_neighbour_unique_of_not_opposite
    {k n : Nat} [NeZero k] [NeZero n] (hn : 5 ≤ n) {d e : SignedAxis k}
    (hde : d ≠ e) (hne : e ≠ opposite d) {w : Torus k n}
    (hw1 : torusAdj (signedAxisPoint d) w)
    (hw2 : torusAdj (signedAxisPoint e) w)
    (hw0 : w ≠ torusZero k n) :
    w = torusDiagonal d e := by
  -- Unpack adjacency: `w = torusStep (signedAxisStep f1) (signedAxisPoint d)` for some f1,
  -- and similarly for f2 from hw2.
  obtain ⟨f1, hf1⟩ := (torusAdj_iff_exists_signedAxis _ _).mp hw1
  obtain ⟨f2, hf2⟩ := (torusAdj_iff_exists_signedAxis _ _).mp hw2
  -- d.kind vs e.kind: case-split on axes.
  rcases d with ⟨sd, axd⟩
  rcases e with ⟨se, axe⟩
  rcases f1 with ⟨sigma1, axk1⟩
  rcases f2 with ⟨sigma2, axk2⟩
  -- Axis-kind pair dispatch.
  cases axd with
  | AAxis id =>
    cases axe with
    | AAxis ie =>
      -- AA: id ≠ ie (since d ≠ e ∧ e ≠ opposite d ∧ same kind).
      have hii : id ≠ ie := by
        intro h
        -- Same kind, same index, different signs ⟹ e = opposite d (excluded by hne).
        -- Or same sign ⟹ d = e (excluded by hde).
        cases h
        rcases sameAxis_cases ((sd, Axis.AAxis id) : SignedAxis k)
                              ((se, Axis.AAxis id) : SignedAxis k) rfl with heq | heop
        · exact hde heq
        · exact hne heop
      -- Sub-dispatch on f1.axis = axk1, f2.axis = axk2.
      cases axk1 with
      | AAxis j1 =>
        cases axk2 with
        | AAxis j2 =>
          -- (s1, s2) both A-type. Use AA_match_or_origin to deduce the diagonal match.
          -- First derive the coordinate eq from hf1, hf2.
          have hwa : ∀ j, single id (signVal n sd) j + single j1 (signVal n sigma1) j
                       = single ie (signVal n se) j + single j2 (signVal n sigma2) j := by
            intro j
            have hf1j : w.1 j =
                (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).1 j
                + (evalStep (signedAxisStep ((sigma1, Axis.AAxis j1) : SignedAxis k)) : X k n).a j := by
              rw [hf1]; rfl
            have hf2j : w.1 j =
                (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).1 j
                + (evalStep (signedAxisStep ((sigma2, Axis.AAxis j2) : SignedAxis k)) : X k n).a j := by
              rw [hf2]; rfl
            rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_AAxis] at hf1j
            rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_AAxis] at hf2j
            rw [← hf1j, hf2j]
          -- Rule out the "origin" config to apply AA_match_or_origin.
          have hnotO : ¬(sigma1 = oppSign sd ∧ j1 = id ∧ sigma2 = oppSign se ∧ j2 = ie) := by
            rintro ⟨hsigma1, hj1_id, hsigma2, hj2_ie⟩
            -- This config makes f1 = opposite d.  Then w = torusStep (opposite d) (signedAxisPoint d) = torusZero.
            apply hw0
            rw [hf1, hsigma1, hj1_id]
            have hopp_d : ((oppSign sd, Axis.AAxis id) : SignedAxis k)
                       = opposite ((sd, Axis.AAxis id) : SignedAxis k) := by
              cases sd <;> rfl
            rw [hopp_d]
            exact torusStep_opposite_signedAxisPoint _
          -- Apply AA_match_or_origin.
          obtain ⟨hs1, hj1, hs2, hj2⟩ := AA_match_or_origin hn hii hwa hnotO
          subst hs1; subst hj1; subst hs2; subst hj2
          -- Now hf1: w = torusStep (signedAxisStep (se, AAxis ie)) (signedAxisPoint (sd, AAxis id)).
          -- This is exactly torusDiagonal d e.
          rw [hf1]
          rfl
        | CAxis j2 =>
          -- s1 = (sigma1, AAxis j1), s2 = (sigma2, CAxis j2).
          -- w.c j2 = 0 + 0 (from s1=A) = 0 + signVal sigma2 (from s2=C at j2 = j2).
          -- ⟹ 0 = signVal sigma2.  Contradiction.
          have hf1c : w.2 j2 = (0 : Fin n) := by
            rw [hf1]
            show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).2 j2
                  + (evalStep (signedAxisStep ((sigma1, Axis.AAxis j1) : SignedAxis k)) : X k n).c j2
                = 0
            rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_AAxis]
            show (0 : Fin n) + 0 = 0
            exact Fin.add_zero _
          have hf2c : w.2 j2 = signVal n sigma2 := by
            rw [hf2]
            show (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).2 j2
                  + (evalStep (signedAxisStep ((sigma2, Axis.CAxis j2) : SignedAxis k)) : X k n).c j2
                = signVal n sigma2
            rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_CAxis]
            rw [single_at_self]
            exact Fin.zero_add _
          have heq : (0 : Fin n) = signVal n sigma2 := by rw [← hf1c]; exact hf2c
          exact absurd heq.symm (signVal_ne_zero hn sigma2)
      | CAxis j1 =>
        cases axk2 with
        | AAxis j2 =>
          -- s1 C, s2 A.  w.c j1 = 0 + signVal sigma1 (from s1) = 0 + 0 (from s2).
          -- ⟹ signVal sigma1 = 0.  Contradiction.
          have hf1c : w.2 j1 = signVal n sigma1 := by
            rw [hf1]
            show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).2 j1
                  + (evalStep (signedAxisStep ((sigma1, Axis.CAxis j1) : SignedAxis k)) : X k n).c j1
                = signVal n sigma1
            rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_CAxis]
            rw [single_at_self]
            exact Fin.zero_add _
          have hf2c : w.2 j1 = (0 : Fin n) := by
            rw [hf2]
            show (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).2 j1
                  + (evalStep (signedAxisStep ((sigma2, Axis.AAxis j2) : SignedAxis k)) : X k n).c j1
                = 0
            rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_AAxis]
            show (0 : Fin n) + 0 = 0
            exact Fin.add_zero _
          have heq : signVal n sigma1 = (0 : Fin n) := by rw [← hf1c]; exact hf2c
          exact absurd heq (signVal_ne_zero hn sigma1)
        | CAxis j2 =>
          -- Both C-type.  w.a id = signVal sd + 0 = 0 + 0.  Contradiction.
          have hf1a : w.1 id = signVal n sd := by
            rw [hf1]
            show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).1 id
                  + (evalStep (signedAxisStep ((sigma1, Axis.CAxis j1) : SignedAxis k)) : X k n).a id
                = signVal n sd
            rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_CAxis]
            rw [single_at_self]
            exact Fin.add_zero _
          have hf2a : w.1 id = (0 : Fin n) := by
            rw [hf2]
            show (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).1 id
                  + (evalStep (signedAxisStep ((sigma2, Axis.CAxis j2) : SignedAxis k)) : X k n).a id
                = 0
            rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_CAxis]
            rw [single_at_ne (signVal n se) hii]
            exact Fin.add_zero _
          have heq : signVal n sd = (0 : Fin n) := by rw [← hf1a]; exact hf2a
          exact absurd heq (signVal_ne_zero hn sd)
    | CAxis ie =>
      -- AC case: d = (sd, AAxis id), e = (se, CAxis ie).
      cases axk1 with
      | AAxis j1 =>
        cases axk2 with
        | AAxis j2 =>
          -- w.c ie: 0 + 0 (s1=A) = signVal se + 0 (s2=A).  Contradiction.
          have hf1c : w.2 ie = (0 : Fin n) := by
            rw [hf1]
            show (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).2 ie
                  + (evalStep (signedAxisStep ((sigma1, Axis.AAxis j1) : SignedAxis k)) : X k n).c ie
                = 0
            rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_AAxis]
            show (0 : Fin n) + 0 = 0
            exact Fin.add_zero _
          have hf2c : w.2 ie = signVal n se := by
            rw [hf2]
            show (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).2 ie
                  + (evalStep (signedAxisStep ((sigma2, Axis.AAxis j2) : SignedAxis k)) : X k n).c ie
                = signVal n se
            rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_AAxis]
            rw [single_at_self]
            exact Fin.add_zero _
          have heq : (0 : Fin n) = signVal n se := by rw [← hf1c]; exact hf2c
          exact absurd heq.symm (signVal_ne_zero hn se)
        | CAxis j2 =>
          -- s1 A-type, s2 C-type: this is the "origin or diagonal" case.
          -- w.c: 0 + 0 = single ie (signVal se) + single j2 (signVal sigma2).
          -- At each j: 0 = (j=ie? signVal se : 0) + (j=j2? signVal sigma2 : 0).
          --   At j = ie: signVal se + (ie=j2? signVal sigma2 : 0) = 0.
          --   At j = j2 (≠ ie): signVal sigma2 = 0. Contradiction unless j2 = ie.
          have hwc : ∀ j, (0 : Fin n) = single ie (signVal n se) j + single j2 (signVal n sigma2) j := by
            intro j
            have hf1cj : w.2 j =
                (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma1, Axis.AAxis j1) : SignedAxis k)) : X k n).c j := by
              rw [hf1]; rfl
            have hf2cj : w.2 j =
                (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma2, Axis.CAxis j2) : SignedAxis k)) : X k n).c j := by
              rw [hf2]; rfl
            rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_AAxis, Fin.zero_add] at hf1cj
            rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_CAxis] at hf2cj
            -- hf1cj: w.2 j = 0.  hf2cj: w.2 j = single ie (signVal se) j + single j2 (signVal sigma2) j.
            show (0 : Fin n) = single ie (signVal n se) j + single j2 (signVal n sigma2) j
            rw [show (single ie (signVal n se) j : Fin n) = (if j = ie then signVal n se else 0) from rfl,
                show (single j2 (signVal n sigma2) j : Fin n) = (if j = j2 then signVal n sigma2 else 0) from rfl] at *
            -- hf1cj already rewritten, hf2cj as above.  Now show 0 = LHS_hf2cj.
            have h1' : w.2 j = 0 := hf1cj
            -- We need 0 = (if j = ie then signVal n se else 0) + (if j = j2 then signVal n sigma2 else 0).
            -- From hf2cj: w.2 j = LHS.  So h1' ⟹ 0 = LHS.
            show (0 : Fin n) =
                (if j = ie then signVal n se else 0) + (if j = j2 then signVal n sigma2 else 0)
            -- We have hf2cj : w.2 j = (if j = ie ...) + (if j = j2 ...).
            -- Use h1' to convert.
            calc (0 : Fin n) = w.2 j := h1'.symm
              _ = _ := hf2cj
          -- Apply at j = ie and j = j2.
          have hwc_ie := hwc ie
          rw [show (single ie (signVal n se) ie : Fin n) = (if ie = ie then signVal n se else 0) from rfl,
              if_pos rfl,
              show (single j2 (signVal n sigma2) ie : Fin n) = (if ie = j2 then signVal n sigma2 else 0) from rfl
              ] at hwc_ie
          have hwc_j2 := hwc j2
          rw [show (single ie (signVal n se) j2 : Fin n) = (if j2 = ie then signVal n se else 0) from rfl,
              show (single j2 (signVal n sigma2) j2 : Fin n) = (if j2 = j2 then signVal n sigma2 else 0) from rfl,
              if_pos rfl
              ] at hwc_j2
          by_cases hiej2 : ie = j2
          · -- ie = j2.  hwc_ie: 0 = signVal se + signVal sigma2.  So sigma2 = oppSign se.
            rw [if_pos hiej2] at hwc_ie
            -- sigma2 = oppSign se by sign analysis.
            have hsig2 : sigma2 = oppSign se := by
              cases hse : se <;> cases hsg : sigma2
              · subst hse; subst hsg
                exact absurd hwc_ie.symm (signVal_self_add_ne_zero hn Sign.pos)
              · simp [oppSign]
              · simp [oppSign]
              · subst hse; subst hsg
                exact absurd hwc_ie.symm (signVal_self_add_ne_zero hn Sign.neg)
            -- Now w.a equation: at id, signVal sd + (if id = j1 then signVal sigma1 else 0)
            --                       = 0 + 0 (s2 = CAxis j2 ⟹ .a = 0).
            -- So at id: signVal sd + (id = j1? signVal sigma1 : 0) = 0.
            -- If id = j1: sigma1 = oppSign sd.  Then f1 = opposite d.  Then w = torusZero. Contradiction hw0.
            -- If id ≠ j1: signVal sd = 0. Contradiction.
            have hf1a_id : w.1 id =
                (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).1 id
                + (evalStep (signedAxisStep ((sigma1, Axis.AAxis j1) : SignedAxis k)) : X k n).a id := by
              rw [hf1]; rfl
            have hf2a_id : w.1 id =
                (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).1 id
                + (evalStep (signedAxisStep ((sigma2, Axis.CAxis j2) : SignedAxis k)) : X k n).a id := by
              rw [hf2]; rfl
            rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_AAxis] at hf1a_id
            rw [signedAxisPoint_a_CAxis, evalStep_signedAxis_a_CAxis, Fin.zero_add] at hf2a_id
            -- hf1a_id: w.1 id = single id (signVal sd) id + single j1 (signVal sigma1) id.
            -- hf2a_id: w.1 id = 0.
            have hwa_eq : single id (signVal n sd) id + single j1 (signVal n sigma1) id = (0 : Fin n) := by
              rw [← hf1a_id, hf2a_id]
            rw [single_at_self id (signVal n sd)] at hwa_eq
            by_cases hidj1 : id = j1
            · -- id = j1: single j1 _ id = signVal sigma1 (since id = j1).
              have hsingle : single j1 (signVal n sigma1) id = signVal n sigma1 := by
                rw [hidj1]; exact single_at_self j1 _
              rw [hsingle] at hwa_eq
              -- hwa_eq: signVal sd + signVal sigma1 = 0 ⟹ sigma1 = oppSign sd.
              have hsig1 : sigma1 = oppSign sd := by
                cases hsd : sd <;> cases hsg : sigma1
                · subst hsd; subst hsg
                  exact absurd hwa_eq (signVal_self_add_ne_zero hn Sign.pos)
                · simp [oppSign]
                · simp [oppSign]
                · subst hsd; subst hsg
                  exact absurd hwa_eq (signVal_self_add_ne_zero hn Sign.neg)
              -- f1 = (oppSign sd, AAxis id) = opposite (sd, AAxis id).  w = torusZero. Contradiction.
              exfalso
              apply hw0
              rw [hf1, hsig1, hidj1]
              have hopp_d : ((oppSign sd, Axis.AAxis j1) : SignedAxis k)
                          = opposite ((sd, Axis.AAxis j1) : SignedAxis k) := by
                cases sd <;> rfl
              -- Goal has `((sd, AAxis id) ...)` from signedAxisPoint d, with id, but we just did hidj1 : id = j1.
              -- After rw [hidj1], all `id`s become `j1`s.
              show torusStep (signedAxisStep ((oppSign sd, Axis.AAxis j1) : SignedAxis k))
                    (signedAxisPoint ((sd, Axis.AAxis j1) : SignedAxis k)) = torusZero k n
              rw [hopp_d]
              exact torusStep_opposite_signedAxisPoint _
            · have hsingle : single j1 (signVal n sigma1) id = 0 := single_at_ne _ hidj1
              rw [hsingle, Fin.add_zero] at hwa_eq
              exact absurd hwa_eq (signVal_ne_zero hn sd)
          · -- ie ≠ j2.  hwc_j2: 0 = (j2=ie? signVal se : 0) + signVal sigma2 = 0 + signVal sigma2 = signVal sigma2.
            -- Contradiction.
            have hj2ne : j2 ≠ ie := fun h => hiej2 h.symm
            rw [if_neg hj2ne, Fin.zero_add] at hwc_j2
            exact absurd hwc_j2.symm (signVal_ne_zero hn sigma2)
      | CAxis j1 =>
        cases axk2 with
        | AAxis j2 =>
          -- s1 = C-type, s2 = A-type.  Diagonal case!
          -- w.a: single id (signVal sd) + 0 = 0 + single j2 (signVal sigma2).
          -- ⟹ single id (signVal sd) = single j2 (signVal sigma2). At id: signVal sd = (id=j2? signVal sigma2 : 0).
          --   So id = j2 and sigma2 = sd.
          -- w.c: 0 + single j1 (signVal sigma1) = single ie (signVal se) + 0.
          -- ⟹ single j1 (signVal sigma1) = single ie (signVal se). At ie: (j1=ie? : sigma1)... wait
          -- At j1: signVal sigma1 = (j1=ie? signVal se : 0). So j1 = ie and sigma1 = se.
          have hwa : ∀ j, single id (signVal n sd) j = single j2 (signVal n sigma2) j := by
            intro j
            have hf1aj : w.1 j =
                (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).1 j
                + (evalStep (signedAxisStep ((sigma1, Axis.CAxis j1) : SignedAxis k)) : X k n).a j := by
              rw [hf1]; rfl
            have hf2aj : w.1 j =
                (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).1 j
                + (evalStep (signedAxisStep ((sigma2, Axis.AAxis j2) : SignedAxis k)) : X k n).a j := by
              rw [hf2]; rfl
            rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_CAxis, Fin.add_zero] at hf1aj
            rw [signedAxisPoint_a_CAxis, evalStep_signedAxis_a_AAxis, Fin.zero_add] at hf2aj
            rw [← hf1aj, hf2aj]
          have hwc : ∀ j, single j1 (signVal n sigma1) j = single ie (signVal n se) j := by
            intro j
            have hf1cj : w.2 j =
                (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma1, Axis.CAxis j1) : SignedAxis k)) : X k n).c j := by
              rw [hf1]; rfl
            have hf2cj : w.2 j =
                (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma2, Axis.AAxis j2) : SignedAxis k)) : X k n).c j := by
              rw [hf2]; rfl
            rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_CAxis, Fin.zero_add] at hf1cj
            rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_AAxis, Fin.add_zero] at hf2cj
            rw [← hf1cj, hf2cj]
          -- Pin down: id = j2, sigma2 = sd.
          have hwa_id := hwa id
          rw [single_at_self id] at hwa_id
          -- hwa_id : signVal n sd = single j2 (signVal n sigma2) id
          have hidj2 : id = j2 := by
            by_cases hne_idj2 : id = j2
            · exact hne_idj2
            · -- id ≠ j2 ⟹ single j2 _ id = 0 (since "id = j2" condition false).
              have : single j2 (signVal n sigma2) id = 0 := single_at_ne _ hne_idj2
              rw [this] at hwa_id
              exact absurd hwa_id (signVal_ne_zero hn sd)
          rw [hidj2, single_at_self] at hwa_id
          -- hwa_id : signVal n sd = signVal n sigma2
          have hsig2 : sigma2 = sd := (signVal_eq_iff hn sigma2 sd).mp hwa_id.symm
          subst hidj2; subst hsig2
          -- Pin down: j1 = ie, sigma1 = se.
          have hwc_j1 := hwc j1
          rw [single_at_self j1] at hwc_j1
          -- hwc_j1 : signVal n sigma1 = single ie (signVal n se) j1
          have hj1ie : j1 = ie := by
            by_cases hne_j1ie : j1 = ie
            · exact hne_j1ie
            · have : single ie (signVal n se) j1 = 0 := single_at_ne _ hne_j1ie
              rw [this] at hwc_j1
              exact absurd hwc_j1 (signVal_ne_zero hn sigma1)
          rw [hj1ie, single_at_self] at hwc_j1
          have hsig1 : sigma1 = se := (signVal_eq_iff hn sigma1 se).mp hwc_j1
          subst hj1ie; subst hsig1
          rw [hf1]; rfl
        | CAxis j2 =>
          -- Both s1, s2 C-type.  w.a: single id (signVal sd) + 0 = 0 + 0.
          -- At id: signVal sd = 0. Contradiction.
          have hf1a : w.1 id =
              (signedAxisPoint ((sd, Axis.AAxis id) : SignedAxis k) : Torus k n).1 id
              + (evalStep (signedAxisStep ((sigma1, Axis.CAxis j1) : SignedAxis k)) : X k n).a id := by
            rw [hf1]; rfl
          have hf2a : w.1 id =
              (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).1 id
              + (evalStep (signedAxisStep ((sigma2, Axis.CAxis j2) : SignedAxis k)) : X k n).a id := by
            rw [hf2]; rfl
          rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_CAxis, Fin.add_zero] at hf1a
          rw [signedAxisPoint_a_CAxis, evalStep_signedAxis_a_CAxis, Fin.zero_add] at hf2a
          have heq : single id (signVal n sd) id = (0 : Fin n) := by rw [← hf1a, hf2a]
          rw [single_at_self id (signVal n sd)] at heq
          exact absurd heq (signVal_ne_zero hn sd)
  | CAxis id =>
    cases axe with
    | AAxis ie =>
      -- CA case: symmetric to AC. s1 axis kind, s2 axis kind.
      cases axk1 with
      | AAxis j1 =>
        cases axk2 with
        | AAxis j2 =>
          -- Both A-type.  w.c at id (e's c-coord is 0): single id (signVal sd) + 0 = 0 + 0.
          -- At id: signVal sd = 0. Contradiction.  Wait, this is from .c of signedAxisPoint d = single id (signVal sd) (since d=CAxis).
          have hf1c : w.2 id =
              (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 id
              + (evalStep (signedAxisStep ((sigma1, Axis.AAxis j1) : SignedAxis k)) : X k n).c id := by
            rw [hf1]; rfl
          have hf2c : w.2 id =
              (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).2 id
              + (evalStep (signedAxisStep ((sigma2, Axis.AAxis j2) : SignedAxis k)) : X k n).c id := by
            rw [hf2]; rfl
          rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_AAxis, Fin.add_zero] at hf1c
          rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_AAxis, Fin.zero_add] at hf2c
          have heq : single id (signVal n sd) id = (0 : Fin n) := by rw [← hf1c, hf2c]
          rw [single_at_self id (signVal n sd)] at heq
          exact absurd heq (signVal_ne_zero hn sd)
        | CAxis j2 =>
          -- s1 = A, s2 = C.  Diagonal case!  Mirror image of AC's (C, A) subcase.
          -- w.c: single id (signVal sd) + 0 = 0 + single j2 (signVal sigma2).
          -- At id: signVal sd = (id=j2? signVal sigma2 : 0). So id = j2, sigma2 = sd.
          -- w.a: 0 + single j1 (signVal sigma1) = single ie (signVal se) + 0.
          -- At j1: signVal sigma1 = (j1=ie? signVal se : 0). So j1 = ie, sigma1 = se.
          have hwc : ∀ j, single id (signVal n sd) j = single j2 (signVal n sigma2) j := by
            intro j
            have hf1cj : w.2 j =
                (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma1, Axis.AAxis j1) : SignedAxis k)) : X k n).c j := by
              rw [hf1]; rfl
            have hf2cj : w.2 j =
                (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma2, Axis.CAxis j2) : SignedAxis k)) : X k n).c j := by
              rw [hf2]; rfl
            rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_AAxis, Fin.add_zero] at hf1cj
            rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_CAxis, Fin.zero_add] at hf2cj
            rw [← hf1cj, hf2cj]
          have hwa : ∀ j, single j1 (signVal n sigma1) j = single ie (signVal n se) j := by
            intro j
            have hf1aj : w.1 j =
                (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).1 j
                + (evalStep (signedAxisStep ((sigma1, Axis.AAxis j1) : SignedAxis k)) : X k n).a j := by
              rw [hf1]; rfl
            have hf2aj : w.1 j =
                (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).1 j
                + (evalStep (signedAxisStep ((sigma2, Axis.CAxis j2) : SignedAxis k)) : X k n).a j := by
              rw [hf2]; rfl
            rw [signedAxisPoint_a_CAxis, evalStep_signedAxis_a_AAxis, Fin.zero_add] at hf1aj
            rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_CAxis, Fin.add_zero] at hf2aj
            rw [← hf1aj, hf2aj]
          have hwc_id := hwc id
          rw [single_at_self id (signVal n sd)] at hwc_id
          have hidj2 : id = j2 := by
            by_cases h : id = j2
            · exact h
            · rw [single_at_ne (signVal n sigma2) h] at hwc_id
              exact absurd hwc_id (signVal_ne_zero hn sd)
          rw [hidj2, single_at_self] at hwc_id
          have hsig2 : sigma2 = sd := (signVal_eq_iff hn sigma2 sd).mp hwc_id.symm
          subst hidj2; subst hsig2
          have hwa_j1 := hwa j1
          rw [single_at_self j1 (signVal n sigma1)] at hwa_j1
          have hj1ie : j1 = ie := by
            by_cases h : j1 = ie
            · exact h
            · rw [single_at_ne (signVal n se) h] at hwa_j1
              exact absurd hwa_j1 (signVal_ne_zero hn sigma1)
          rw [hj1ie, single_at_self] at hwa_j1
          have hsig1 : sigma1 = se := (signVal_eq_iff hn sigma1 se).mp hwa_j1
          subst hj1ie; subst hsig1
          rw [hf1]; rfl
      | CAxis j1 =>
        cases axk2 with
        | AAxis j2 =>
          -- s1 C, s2 A.  Symmetric to AC's (A, C) "origin" subcase.
          -- w.a: 0 + 0 = single ie (signVal se) + single j2 (signVal sigma2).
          -- At each j: 0 = (j=ie? signVal se : 0) + (j=j2? signVal sigma2 : 0).
          -- Forces j2 = ie, sigma2 = oppSign se. Then w.c forces j1 = id, sigma1 = oppSign sd, ⟹ w = torusZero.
          have hwa : ∀ j, (0 : Fin n) = single ie (signVal n se) j + single j2 (signVal n sigma2) j := by
            intro j
            have hf1aj : w.1 j =
                (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).1 j
                + (evalStep (signedAxisStep ((sigma1, Axis.CAxis j1) : SignedAxis k)) : X k n).a j := by
              rw [hf1]; rfl
            have hf2aj : w.1 j =
                (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).1 j
                + (evalStep (signedAxisStep ((sigma2, Axis.AAxis j2) : SignedAxis k)) : X k n).a j := by
              rw [hf2]; rfl
            rw [signedAxisPoint_a_CAxis, evalStep_signedAxis_a_CAxis, Fin.add_zero] at hf1aj
            rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_AAxis] at hf2aj
            have h0 : w.1 j = 0 := hf1aj
            show (0 : Fin n) = single ie (signVal n se) j + single j2 (signVal n sigma2) j
            calc (0 : Fin n) = w.1 j := h0.symm
              _ = _ := hf2aj
          have hwa_j2 := hwa j2
          rw [single_at_self j2 (signVal n sigma2)] at hwa_j2
          -- hwa_j2 : 0 = single ie (signVal n se) j2 + signVal n sigma2
          by_cases hj2ie : j2 = ie
          · rw [hj2ie, single_at_self] at hwa_j2
            have hsig2 : sigma2 = oppSign se := by
              cases hse : se <;> cases hsg : sigma2
              · subst hse; subst hsg
                exact absurd hwa_j2.symm (signVal_self_add_ne_zero hn Sign.pos)
              · simp [oppSign]
              · simp [oppSign]
              · subst hse; subst hsg
                exact absurd hwa_j2.symm (signVal_self_add_ne_zero hn Sign.neg)
            -- Now look at w.c equation at id.
            have hf1c_id : w.2 id =
                (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 id
                + (evalStep (signedAxisStep ((sigma1, Axis.CAxis j1) : SignedAxis k)) : X k n).c id := by
              rw [hf1]; rfl
            have hf2c_id : w.2 id =
                (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).2 id
                + (evalStep (signedAxisStep ((sigma2, Axis.AAxis j2) : SignedAxis k)) : X k n).c id := by
              rw [hf2]; rfl
            rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_CAxis] at hf1c_id
            rw [signedAxisPoint_c_AAxis, evalStep_signedAxis_c_AAxis, Fin.zero_add] at hf2c_id
            have heqc : single id (signVal n sd) id + single j1 (signVal n sigma1) id = (0 : Fin n) := by
              rw [← hf1c_id, hf2c_id]
            rw [single_at_self id (signVal n sd)] at heqc
            by_cases hidj1 : id = j1
            · have hsingle : single j1 (signVal n sigma1) id = signVal n sigma1 := by
                rw [hidj1]; exact single_at_self _ _
              rw [hsingle] at heqc
              have hsig1 : sigma1 = oppSign sd := by
                cases hsd : sd <;> cases hsg : sigma1
                · subst hsd; subst hsg
                  exact absurd heqc (signVal_self_add_ne_zero hn Sign.pos)
                · simp [oppSign]
                · simp [oppSign]
                · subst hsd; subst hsg
                  exact absurd heqc (signVal_self_add_ne_zero hn Sign.neg)
              exfalso
              apply hw0
              rw [hf1, hsig1, hidj1]
              have hopp_d : ((oppSign sd, Axis.CAxis j1) : SignedAxis k)
                          = opposite ((sd, Axis.CAxis j1) : SignedAxis k) := by
                cases sd <;> rfl
              show torusStep (signedAxisStep ((oppSign sd, Axis.CAxis j1) : SignedAxis k))
                    (signedAxisPoint ((sd, Axis.CAxis j1) : SignedAxis k)) = torusZero k n
              rw [hopp_d]
              exact torusStep_opposite_signedAxisPoint _
            · have hsingle : single j1 (signVal n sigma1) id = 0 := single_at_ne _ hidj1
              rw [hsingle, Fin.add_zero] at heqc
              exact absurd heqc (signVal_ne_zero hn sd)
          · -- j2 ≠ ie.  single ie _ j2 = 0.  Then hwa_j2: 0 = 0 + signVal sigma2 = signVal sigma2.
            have hsingle : single ie (signVal n se) j2 = 0 := single_at_ne _ hj2ie
            rw [hsingle, Fin.zero_add] at hwa_j2
            exact absurd hwa_j2.symm (signVal_ne_zero hn sigma2)
        | CAxis j2 =>
          -- d=CAxis id, e=AAxis ie, s1=CAxis j1, s2=CAxis j2.
          -- w.a: 0 + 0 = signVal se (at ie) + 0.  Contradiction.
          have hf1a : w.1 ie = (0 : Fin n) := by
            rw [hf1]
            show (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).1 ie
                  + (evalStep (signedAxisStep ((sigma1, Axis.CAxis j1) : SignedAxis k)) : X k n).a ie
                = 0
            rw [signedAxisPoint_a_CAxis, evalStep_signedAxis_a_CAxis]
            show (0 : Fin n) + 0 = 0
            exact Fin.add_zero _
          have hf2a : w.1 ie = signVal n se := by
            rw [hf2]
            show (signedAxisPoint ((se, Axis.AAxis ie) : SignedAxis k) : Torus k n).1 ie
                  + (evalStep (signedAxisStep ((sigma2, Axis.CAxis j2) : SignedAxis k)) : X k n).a ie
                = signVal n se
            rw [signedAxisPoint_a_AAxis, evalStep_signedAxis_a_CAxis]
            rw [single_at_self]
            exact Fin.add_zero _
          have heq : (0 : Fin n) = signVal n se := by rw [← hf1a]; exact hf2a
          exact absurd heq.symm (signVal_ne_zero hn se)
    | CAxis ie =>
      -- CC case: id ≠ ie.
      have hii : id ≠ ie := by
        intro h
        cases h
        rcases sameAxis_cases ((sd, Axis.CAxis id) : SignedAxis k)
                              ((se, Axis.CAxis id) : SignedAxis k) rfl with heq | heop
        · exact hde heq
        · exact hne heop
      cases axk1 with
      | AAxis j1 =>
        cases axk2 with
        | AAxis j2 =>
          -- Both s1, s2 A-type.  w.c: single id (signVal sd) + 0 = single ie (signVal se) + 0.
          -- At id: signVal sd = (id=ie? : signVal se) + 0 = 0 (since id ≠ ie). Contradiction.
          have hf1c : w.2 id =
              (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 id
              + (evalStep (signedAxisStep ((sigma1, Axis.AAxis j1) : SignedAxis k)) : X k n).c id := by
            rw [hf1]; rfl
          have hf2c : w.2 id =
              (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).2 id
              + (evalStep (signedAxisStep ((sigma2, Axis.AAxis j2) : SignedAxis k)) : X k n).c id := by
            rw [hf2]; rfl
          rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_AAxis, Fin.add_zero] at hf1c
          rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_AAxis, Fin.add_zero] at hf2c
          have heq : single id (signVal n sd) id = single ie (signVal n se) id := by
            rw [← hf1c, hf2c]
          rw [single_at_self id (signVal n sd),
              single_at_ne (signVal n se) hii] at heq
          exact absurd heq (signVal_ne_zero hn sd)
        | CAxis j2 =>
          -- CC case, s1 = AAxis, s2 = CAxis.
          -- w.c j = single id (signVal sd) j = single ie (signVal se) j + single j2 (signVal sigma2) j.
          -- Evaluating at ie and j2 forces a contradiction (no consistent solution at id ≠ ie).
          have hwc : ∀ j, single id (signVal n sd) j
                       = single ie (signVal n se) j + single j2 (signVal n sigma2) j := by
            intro j
            have hf1cj : w.2 j =
                (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma1, Axis.AAxis j1) : SignedAxis k)) : X k n).c j := by
              rw [hf1]; rfl
            have hf2cj : w.2 j =
                (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma2, Axis.CAxis j2) : SignedAxis k)) : X k n).c j := by
              rw [hf2]; rfl
            rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_AAxis, Fin.add_zero] at hf1cj
            rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_CAxis] at hf2cj
            rw [← hf1cj, hf2cj]
          have hwc_ie := hwc ie
          rw [single_at_ne (signVal n sd) (fun h => hii h.symm),
              single_at_self ie (signVal n se)] at hwc_ie
          -- hwc_ie : 0 = signVal n se + single j2 (signVal n sigma2) ie
          by_cases hiej2 : ie = j2
          · have hsingle : single j2 (signVal n sigma2) ie = signVal n sigma2 := by
              rw [hiej2]; exact single_at_self _ _
            rw [hsingle] at hwc_ie
            -- hwc_ie : 0 = signVal n se + signVal n sigma2
            have h0 : signVal n se + signVal n sigma2 = 0 := hwc_ie.symm
            have hsig2 : sigma2 = oppSign se := by
              cases hse : se <;> cases hsg : sigma2
              · subst hse; subst hsg
                exact absurd h0 (signVal_self_add_ne_zero hn Sign.pos)
              · simp [oppSign]
              · simp [oppSign]
              · subst hse; subst hsg
                exact absurd h0 (signVal_self_add_ne_zero hn Sign.neg)
            -- Now check c-eq at id.
            have hwc_id := hwc id
            rw [single_at_self id (signVal n sd),
                single_at_ne (signVal n se) hii, Fin.zero_add] at hwc_id
            -- hwc_id : signVal n sd = single j2 (signVal n sigma2) id
            by_cases hidj2 : id = j2
            · -- id = j2. But hiej2: ie = j2 ⟹ id = ie. Contradiction.
              exfalso; exact hii (hidj2.trans hiej2.symm)
            · have hsingle : single j2 (signVal n sigma2) id = 0 := single_at_ne _ hidj2
              rw [hsingle] at hwc_id
              exact absurd hwc_id (signVal_ne_zero hn sd)
          · have hsingle : single j2 (signVal n sigma2) ie = 0 := single_at_ne _ hiej2
            rw [hsingle, Fin.add_zero] at hwc_ie
            exact absurd hwc_ie.symm (signVal_ne_zero hn se)
      | CAxis j1 =>
        cases axk2 with
        | AAxis j2 =>
          -- s1 C, s2 A.  Mirror.
          have hwc : ∀ j, single id (signVal n sd) j + single j1 (signVal n sigma1) j
                       = single ie (signVal n se) j := by
            intro j
            have hf1cj : w.2 j =
                (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma1, Axis.CAxis j1) : SignedAxis k)) : X k n).c j := by
              rw [hf1]; rfl
            have hf2cj : w.2 j =
                (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma2, Axis.AAxis j2) : SignedAxis k)) : X k n).c j := by
              rw [hf2]; rfl
            rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_CAxis] at hf1cj
            rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_AAxis, Fin.add_zero] at hf2cj
            rw [← hf1cj, hf2cj]
          have hwc_id := hwc id
          rw [single_at_self id (signVal n sd),
              single_at_ne (signVal n se) hii] at hwc_id
          -- hwc_id : signVal n sd + single j1 (signVal n sigma1) id = 0
          by_cases hidj1 : id = j1
          · have hsingle : single j1 (signVal n sigma1) id = signVal n sigma1 := by
              rw [hidj1]; exact single_at_self _ _
            rw [hsingle] at hwc_id
            have h0 : signVal n sd + signVal n sigma1 = 0 := hwc_id
            have hsig1 : sigma1 = oppSign sd := by
              cases hsd : sd <;> cases hsg : sigma1
              · subst hsd; subst hsg
                exact absurd h0 (signVal_self_add_ne_zero hn Sign.pos)
              · simp [oppSign]
              · simp [oppSign]
              · subst hsd; subst hsg
                exact absurd h0 (signVal_self_add_ne_zero hn Sign.neg)
            have hwc_ie := hwc ie
            rw [single_at_ne (signVal n sd) (fun h => hii h.symm),
                single_at_self ie (signVal n se), Fin.zero_add] at hwc_ie
            -- hwc_ie : single j1 (signVal n sigma1) ie = signVal n se
            by_cases hiej1 : ie = j1
            · exfalso; exact hii (hidj1.trans hiej1.symm)
            · have hsingle : single j1 (signVal n sigma1) ie = 0 := single_at_ne _ hiej1
              rw [hsingle] at hwc_ie
              exact absurd hwc_ie.symm (signVal_ne_zero hn se)
          · have hsingle : single j1 (signVal n sigma1) id = 0 := single_at_ne _ hidj1
            rw [hsingle, Fin.add_zero] at hwc_id
            exact absurd hwc_id (signVal_ne_zero hn sd)
        | CAxis j2 =>
          -- Both C-type.  This is the CC "main" case.
          have hwc : ∀ j, single id (signVal n sd) j + single j1 (signVal n sigma1) j
                       = single ie (signVal n se) j + single j2 (signVal n sigma2) j := by
            intro j
            have hf1cj : w.2 j =
                (signedAxisPoint ((sd, Axis.CAxis id) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma1, Axis.CAxis j1) : SignedAxis k)) : X k n).c j := by
              rw [hf1]; rfl
            have hf2cj : w.2 j =
                (signedAxisPoint ((se, Axis.CAxis ie) : SignedAxis k) : Torus k n).2 j
                + (evalStep (signedAxisStep ((sigma2, Axis.CAxis j2) : SignedAxis k)) : X k n).c j := by
              rw [hf2]; rfl
            rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_CAxis] at hf1cj
            rw [signedAxisPoint_c_CAxis, evalStep_signedAxis_c_CAxis] at hf2cj
            rw [← hf1cj, hf2cj]
          have hnotO : ¬(sigma1 = oppSign sd ∧ j1 = id ∧ sigma2 = oppSign se ∧ j2 = ie) := by
            rintro ⟨hsigma1, hj1_id, _hsigma2, _hj2_ie⟩
            apply hw0
            rw [hf1, hsigma1, hj1_id]
            have hopp_d : ((oppSign sd, Axis.CAxis id) : SignedAxis k)
                       = opposite ((sd, Axis.CAxis id) : SignedAxis k) := by
              cases sd <;> rfl
            rw [hopp_d]
            exact torusStep_opposite_signedAxisPoint _
          obtain ⟨hs1, hj1, hs2, hj2⟩ := CC_match_or_origin hn hii hwc hnotO
          subst hs1; subst hj1; subst hs2; subst hj2
          rw [hf1]; rfl

/-! ### Target 3 — diagonal preservation under a rooted TorusAut -/

/-- **Target 3 — diagonal preservation.**  For a rooted `TorusAut F` at `n ≥ 5`,
`F (torusDiagonal d e) = torusDiagonal (rootDirMap F d) (rootDirMap F e)`, for
any non-opposite distinct signed axes `d, e`.

Plan:
1. `torusDiagonal d e` is the non-origin common neighbour of
   `signedAxisPoint d` and `signedAxisPoint e` (Target 2 plus existence).
2. `F` maps `signedAxisPoint d → signedAxisPoint (rootDirMap d)` (`rootDirMap_spec`).
3. `F` preserves adjacency (`F.map_adj`), so `F (torusDiagonal d e)` is a common
   neighbour of `signedAxisPoint (rootDirMap d)` and `signedAxisPoint (rootDirMap e)`.
4. `F (torusDiagonal d e) ≠ torusZero` (use `F.injective` and `F.Rooted`).
5. `rootDirMap` is injective and commutes with `opposite`, so `rootDirMap d ≠ rootDirMap e`
   and `rootDirMap e ≠ opposite (rootDirMap d)`.
6. Apply Target 2 to identify `F (torusDiagonal d e)` with
   `torusDiagonal (rootDirMap d) (rootDirMap e)`. -/
theorem torusMap_diagonal {k n : Nat} [NeZero k] [NeZero n]
    (F : TorusAut k n) (hF : F.Rooted) (hn : 5 ≤ n)
    {d e : SignedAxis k} (hde : d ≠ e) (hne : e ≠ opposite d) :
    F.toFun (torusDiagonal d e) =
      torusDiagonal (rootDirMap F hF hn d) (rootDirMap F hF hn e) := by
  -- Step 5: rootDirMap d ≠ rootDirMap e.
  have hde' : rootDirMap F hF hn d ≠ rootDirMap F hF hn e := by
    intro h
    exact hde (rootDirMap_injective F hF hn h)
  -- rootDirMap e ≠ opposite (rootDirMap d).
  have hne' : rootDirMap F hF hn e ≠ opposite (rootDirMap F hF hn d) := by
    intro h
    -- h : rootDirMap e = opposite (rootDirMap d) = rootDirMap (opposite d).
    have hopp_comm : opposite (rootDirMap F hF hn d) = rootDirMap F hF hn (opposite d) :=
      (rootDirMap_preserves_opposite F hF hn d).symm
    rw [hopp_comm] at h
    exact hne (rootDirMap_injective F hF hn h)
  -- Step 3: F (torusDiagonal d e) is adjacent to F (signedAxisPoint d) and F (signedAxisPoint e).
  have hadj1 : torusAdj (F.toFun (signedAxisPoint d)) (F.toFun (torusDiagonal d e)) := by
    exact F.map_adj.mp (torusAdj_signedAxisPoint_torusDiagonal d e)
  have hadj2 : torusAdj (F.toFun (signedAxisPoint e)) (F.toFun (torusDiagonal d e)) := by
    exact F.map_adj.mp (torusAdj_signedAxisPoint_torusDiagonal' d e)
  -- Rewrite using rootDirMap_spec.
  rw [rootDirMap_spec F hF hn d] at hadj1
  rw [rootDirMap_spec F hF hn e] at hadj2
  -- Step 4: F (torusDiagonal d e) ≠ torusZero.
  have hne_zero : F.toFun (torusDiagonal d e) ≠ torusZero k n := by
    intro hFdiag
    have : torusDiagonal d e = torusZero k n := by
      have hFzero : F.toFun (torusZero k n) = torusZero k n := hF
      have hFeq : F.toFun (torusDiagonal d e) = F.toFun (torusZero k n) := by
        rw [hFdiag, hFzero]
      exact F.injective hFeq
    exact (torusDiagonal_ne_torusZero hn hde hne) this
  -- Step 6: apply Target 2.
  exact common_neighbour_unique_of_not_opposite hn hde' hne' hadj1 hadj2 hne_zero

end Extraspecial
