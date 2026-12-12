/-
# Heisenberg.Reduce — reduction map `H → Q n` and the eval bridge

Self-contained.  No Mathlib.  Core Lean 4 only.

Defines `reduce n : H → Q n` and proves it intertwines word evaluation:
`Q.evalWord w = reduce n (H.evalWord w)`.

The reduction formula (authorized; verified on aⁿ↦z, cⁿ↦z⁻¹, z↦z, the Ap-step):

    reduce n (i,j,k) = ( i emod n , j emod n , (k + i.ediv n - j.ediv n) emod n )

as `Fin n` coordinates.
-/

import Heisenberg.Q
import Heisenberg.WordMetric

namespace Heisenberg

namespace Q

variable {n : Nat}

/-! ### `Int → Fin n` helper -/

/-- Send an integer into `Fin n` via Euclidean remainder (`emod`, which is
nonnegative for `n > 0`). -/
def intToFin (n : Nat) [NeZero n] (m : Int) : Fin n :=
  ⟨(m.emod n).toNat, by
    have hn : (0 : Int) < n := by exact_mod_cast pos_of_neZero n
    have hne : (n : Int) ≠ 0 := by exact_mod_cast (NeZero.ne n)
    have h0 : 0 ≤ m.emod n := Int.emod_nonneg m hne
    have hlt : m.emod n < n := Int.emod_lt_of_pos m hn
    exact (Int.toNat_lt h0).mpr hlt⟩

@[simp] theorem intToFin_val (n : Nat) [NeZero n] (m : Int) :
    (intToFin n m).val = (m.emod n).toNat := rfl

/-- The `.val` of `intToFin`, cast back to `Int`, is exactly `m emod n`. -/
theorem intToFin_val_int (n : Nat) [NeZero n] (m : Int) :
    ((intToFin n m).val : Int) = m.emod n := by
  have hne : (n : Int) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have h0 : 0 ≤ m.emod n := Int.emod_nonneg m hne
  rw [intToFin_val, Int.toNat_of_nonneg h0]

/-! ### The reduction map -/

/-- Reduce an integer Heisenberg element to the finite quotient `Q n`. -/
def reduce (n : Nat) [NeZero n] (x : H) : Q n :=
  ⟨intToFin n x.i, intToFin n x.j, intToFin n (x.k + x.i.ediv n - x.j.ediv n)⟩

@[simp] theorem reduce_i (n : Nat) [NeZero n] (x : H) :
    (reduce n x).i = intToFin n x.i := rfl
@[simp] theorem reduce_j (n : Nat) [NeZero n] (x : H) :
    (reduce n x).j = intToFin n x.j := rfl
@[simp] theorem reduce_k (n : Nat) [NeZero n] (x : H) :
    (reduce n x).k = intToFin n (x.k + x.i.ediv n - x.j.ediv n) := rfl

/-- `intToFin n 0 = 0`. -/
theorem intToFin_zero (n : Nat) [NeZero n] : intToFin n 0 = (0 : Fin n) :=
  rfl

/-- `reduce` sends the identity to the identity. -/
theorem reduce_one (n : Nat) [NeZero n] : reduce n (1 : H) = one n := by
  have hk : ((1 : H).k + (1 : H).i.ediv (n : Int) - (1 : H).j.ediv (n : Int)) = (0 : Int) := by
    rw [H.one_i, H.one_j, H.one_k, Int.zero_add, Int.sub_self]
  show reduce n 1 = one n
  unfold reduce one
  rw [hk, H.one_i, H.one_j, intToFin_zero]

/-! ### `reduce` is a homomorphism -/

/-- Coordinate-wise extensionality for `Q n` (no derived `@[ext]`). -/
theorem Q_ext {p q : Q n} (hi : p.i = q.i) (hj : p.j = q.j) (hk : p.k = q.k) : p = q := by
  cases p; cases q; cases hi; cases hj; cases hk; rfl

/-- To show `(intToFin n m).val = q` (a `Nat`), it suffices that `m emod n = q`. -/
theorem intToFin_val_eq_of_emod (n : Nat) [NeZero n] {m : Int} {q : Nat}
    (h : m.emod n = (q : Int)) : (intToFin n m).val = q := by
  have : ((intToFin n m).val : Int) = (q : Int) := by rw [intToFin_val_int, h]
  exact_mod_cast this

/-- Carry split for `ediv`:
`(a + b) / n = a / n + b / n + (a % n + b % n) / n`. -/
theorem ediv_add_split (n : Nat) [NeZero n] (a b : Int) :
    (a + b) / n = a / n + b / n + (a % n + b % n) / n := by
  have hne : (n : Int) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hdecomp : a + b = (a % n + b % n) + (n : Int) * (a / n + b / n) := by
    have ha := Int.emod_add_mul_ediv a n
    have hb := Int.emod_add_mul_ediv b n
    rw [Int.mul_add]; omega
  rw [hdecomp, Int.add_mul_ediv_left _ _ hne]; omega

/-- The carry of two reduced coordinates is `≤ n` (in fact `≤ 1`). -/
theorem carry_le (n : Nat) [NeZero n] (a b : Int) :
    ((intToFin n a).val + (intToFin n b).val) / n ≤ n := by
  have ha : (intToFin n a).val < n := (intToFin n a).isLt
  have hb : (intToFin n b).val < n := (intToFin n b).isLt
  have hn : 0 < n := pos_of_neZero n
  have hq : ((intToFin n a).val + (intToFin n b).val) / n < 2 := by
    apply Nat.div_lt_of_lt_mul; omega
  omega

/-- `reduce` is multiplicative: `reduce n (x * y) = reduce n x * reduce n y`. -/
theorem reduce_mul (n : Nat) [NeZero n] (x y : H) :
    reduce n (x * y) = reduce n x * reduce n y := by
  refine Q_ext ?_ ?_ ?_
  · -- i-coordinate
    apply Fin.ext
    show (intToFin n (x.i + y.i)).val
      = ((intToFin n x.i).val + (intToFin n y.i).val) % n
    apply intToFin_val_eq_of_emod
    push_cast [intToFin_val_int]
    exact Int.add_emod x.i y.i n
  · -- j-coordinate
    apply Fin.ext
    show (intToFin n (x.j + y.j)).val
      = ((intToFin n x.j).val + (intToFin n y.j).val) % n
    apply intToFin_val_eq_of_emod
    push_cast [intToFin_val_int]
    exact Int.add_emod x.j y.j n
  · -- k-coordinate (the crux)
    apply Fin.ext
    show (intToFin n ((x * y).k + (x * y).i.ediv n - (x * y).j.ediv n)).val
      = ((intToFin n (x.k + x.i.ediv n - x.j.ediv n)).val
         + (intToFin n (y.k + y.i.ediv n - y.j.ediv n)).val
         + (intToFin n x.i).val * (intToFin n y.j).val
         + ((intToFin n x.i).val + (intToFin n y.i).val) / n + n
         - ((intToFin n x.j).val + (intToFin n y.j).val) / n) % n
    apply intToFin_val_eq_of_emod
    -- Pull out the Nat subtraction using `carry_le`.
    have hcle : (((intToFin n x.j).val + (intToFin n y.j).val) / n : Nat)
        ≤ ((intToFin n (x.k + x.i.ediv n - x.j.ediv n)).val
          + (intToFin n (y.k + y.i.ediv n - y.j.ediv n)).val
          + (intToFin n x.i).val * (intToFin n y.j).val
          + ((intToFin n x.i).val + (intToFin n y.i).val) / n + n : Nat) :=
      Nat.le_trans (carry_le n x.j y.j) (Nat.le_add_left n _)
    rw [Int.natCast_emod, Int.natCast_sub hcle]
    push_cast [intToFin_val_int]
    -- Now a pure Int `emod` identity.  Expand `(x*y)` coordinates and convert
    -- `.emod`/`.ediv` to `%`/`/` (defeq) so the library lemmas apply.
    show ((x.k + y.k + x.i * y.j) + (x.i + y.i) / n - (x.j + y.j) / n) % n
      = ((x.k + x.i / n - x.j / n) % n + (y.k + y.i / n - y.j / n) % n
         + x.i % n * (y.j % n)
         + (x.i % n + y.i % n) / n + n
         - (x.j % n + y.j % n) / n) % n
    rw [ediv_add_split n x.i y.i, ediv_add_split n x.j y.j]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    generalize hCi : (x.i % n + y.i % n) / n = Ci
    generalize hCj : (x.j % n + y.j % n) / n = Cj
    rw [Int.emod_def (x.k + x.i / n - x.j / n) n, Int.emod_def (y.k + y.i / n - y.j / n) n,
        Int.emod_def x.i n, Int.emod_def y.j n]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    generalize x.i / (n : Int) = di
    generalize y.j / (n : Int) = ej
    generalize y.i / (n : Int) = ei
    generalize x.j / (n : Int) = dj
    generalize (x.k + di - dj) / (n : Int) = q1
    generalize (y.k + ei - ej) / (n : Int) = q2
    generalize hw : x.i * y.j = w
    have hfac : (x.k + y.k + w + (di + ei + Ci) - (dj + ej + Cj) -
          (x.k + di - dj - (n : Int) * q1 + (y.k + ei - ej - (n : Int) * q2) +
            (w - x.i * ((n : Int) * ej)
              - ((n : Int) * di * y.j - (n : Int) * di * ((n : Int) * ej))) + Ci + (n : Int) - Cj))
        = (n : Int) * (q1 + q2 + x.i * ej + di * y.j - (n : Int) * (di * ej) - 1) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one]
      rw [show x.i * ((n : Int) * ej) = (n : Int) * (x.i * ej) by rw [Int.mul_left_comm]]
      rw [show (n : Int) * di * y.j = (n : Int) * (di * y.j) by rw [Int.mul_assoc]]
      rw [show (n : Int) * di * ((n : Int) * ej) = (n : Int) * ((n : Int) * (di * ej)) by
            rw [Int.mul_assoc, Int.mul_left_comm di]]
      omega
    rw [hfac, Int.mul_emod_right]

/-! ### `reduce` on the generators -/

/-- `intToFin n 1 = 1`. -/
theorem intToFin_one (n : Nat) [NeZero n] : intToFin n 1 = (1 : Fin n) := by
  apply Fin.ext
  apply intToFin_val_eq_of_emod
  show (1 : Int).emod n = ((1 : Fin n).val : Int)
  have h1 : (1 : Fin n).val = 1 % n := rfl
  rw [h1]
  norm_cast

/-- `intToFin n (1 / n) = 0` (the `1/n` is `0` for `n ≥ 2`, and `1` for `n = 1`,
either way reducing to `0` mod `n`). -/
theorem intToFin_one_ediv (n : Nat) [NeZero n] : intToFin n ((1 : Int) / n) = (0 : Fin n) := by
  have hn : 0 < n := pos_of_neZero n
  have hnat : (1 : Nat) / n % n = 0 := by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have : n = 1 := by omega
      subst this; rfl
    · have h0 : (1 : Nat) / n = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0, Nat.zero_mod]
  apply Fin.ext
  apply intToFin_val_eq_of_emod
  show ((1 : Int) / n).emod n = ((0 : Fin n).val : Int)
  have hcast : ((1 : Int) / n).emod n = (((1 : Nat) / n % n : Nat)) := by
    rw [show (1 : Int) = ((1 : Nat) : Int) from rfl]; norm_cast
  rw [hcast, hnat]; rfl

/-- `intToFin n (-(1 / n)) = 0`. -/
theorem intToFin_neg_one_ediv (n : Nat) [NeZero n] :
    intToFin n (-((1 : Int) / n)) = (0 : Fin n) := by
  have hn : 0 < n := pos_of_neZero n
  have hnat : (1 : Nat) / n = 0 ∨ n = 1 := by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · right; omega
    · left; exact Nat.div_eq_of_lt (by omega)
  apply Fin.ext
  apply intToFin_val_eq_of_emod
  show (-((1 : Int) / n)).emod n = ((0 : Fin n).val : Int)
  rcases hnat with h | h
  · rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, ← Int.natCast_ediv, h]; rfl
  · subst h; rfl

/-- `reduce n A = a n`. -/
theorem reduce_A (n : Nat) [NeZero n] : reduce n H.A = a n := by
  refine Q_ext ?_ ?_ ?_
  · show intToFin n H.A.i = (a n).i
    rw [H.A_i]; exact intToFin_one n
  · show intToFin n H.A.j = (a n).j
    rw [H.A_j]; rfl
  · show intToFin n (H.A.k + H.A.i / n - H.A.j / n) = (a n).k
    rw [H.A_i, H.A_j, H.A_k, Int.zero_add]
    show intToFin n ((1 : Int) / n - (0 : Int) / n) = (0 : Fin n)
    rw [show ((0 : Int) / n) = 0 from by rw [Int.zero_ediv], Int.sub_zero]
    exact intToFin_one_ediv n

/-- `reduce n C = c n`. -/
theorem reduce_C (n : Nat) [NeZero n] : reduce n H.C = c n := by
  refine Q_ext ?_ ?_ ?_
  · show intToFin n H.C.i = (c n).i
    rw [H.C_i]; rfl
  · show intToFin n H.C.j = (c n).j
    rw [H.C_j]; exact intToFin_one n
  · show intToFin n (H.C.k + H.C.i / n - H.C.j / n) = (c n).k
    rw [H.C_i, H.C_j, H.C_k, Int.zero_add, show ((0 : Int) / n) = 0 from by rw [Int.zero_ediv],
        Int.zero_sub]
    exact intToFin_neg_one_ediv n

/-! ### Inverses of `a n` and `c n` via left cancellation

The `Q.evalStep` map sends `Am ↦ inv (a n)` and `Cm ↦ inv (c n)`, where `inv`
is the search-based inverse in `Q.lean`.  To bridge it we show the search result
equals `reduce` of the corresponding `H` inverse.  Since `Q n` is not yet known
to be associative for general `n`, we instead prove *left cancellation* by the
concrete generators `a n` and `c n`, which suffices to pin the inverse down. -/

/-- `Nat` mod-add left cancellation: `(k + u) % n = (k + v) % n → u = v` for
`u, v < n`. -/
theorem mod_add_cancel (n : Nat) [NeZero n] (k u v : Nat) (hu : u < n) (hv : v < n)
    (h : (k + u) % n = (k + v) % n) : u = v := by
  have hi : ((k : Int) + u) % n = ((k : Int) + v) % n := by
    have := congrArg (fun (t : Nat) => (t : Int)) h
    push_cast [Int.natCast_emod] at this; exact this
  rw [Int.emod_add_cancel_left] at hi
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg u) (by exact_mod_cast hu),
      Int.emod_eq_of_lt (Int.natCast_nonneg v) (by exact_mod_cast hv)] at hi
  exact_mod_cast hi

/-- Left cancellation by `a n`. -/
theorem a_left_cancel (n : Nat) [NeZero n] (z z' : Q n) (h : a n * z = a n * z') :
    z = z' := by
  have hn := pos_of_neZero n
  have ei : (a n * z).i.val = (a n * z').i.val := by rw [h]
  have ej : (a n * z).j.val = (a n * z').j.val := by rw [h]
  have ek : (a n * z).k.val = (a n * z').k.val := by rw [h]
  simp only [mul_i, mul_j, mul_k] at ei ej ek
  have hAi : (a n).i.val = 1 % n := rfl
  have hAj : (a n).j.val = 0 := rfl
  have hAk : (a n).k.val = 0 := rfl
  simp only [hAi, hAj, hAk] at ei ej ek
  have hzi : z.i.val = z'.i.val := mod_add_cancel n _ _ _ z.i.isLt z'.i.isLt ei
  have hzj : z.j.val = z'.j.val := mod_add_cancel n _ _ _ z.j.isLt z'.j.isLt ej
  refine Q_ext (Fin.ext hzi) (Fin.ext hzj) (Fin.ext ?_)
  rw [hzi, hzj] at ek
  rw [Nat.div_eq_of_lt (show (0 + z'.j.val) < n by omega)] at ek
  generalize (1 % n) * z'.j.val = P at ek
  generalize (1 % n + z'.i.val) / n = Qd at ek
  have hL : (0 + z.k.val + P + Qd + n - 0) = (P + Qd + n) + z.k.val := by omega
  have hR : (0 + z'.k.val + P + Qd + n - 0) = (P + Qd + n) + z'.k.val := by omega
  rw [hL, hR] at ek
  exact mod_add_cancel n _ _ _ z.k.isLt z'.k.isLt ek

/-- Left cancellation by `c n`. -/
theorem c_left_cancel (n : Nat) [NeZero n] (z z' : Q n) (h : c n * z = c n * z') :
    z = z' := by
  have hn := pos_of_neZero n
  have ei : (c n * z).i.val = (c n * z').i.val := by rw [h]
  have ej : (c n * z).j.val = (c n * z').j.val := by rw [h]
  have ek : (c n * z).k.val = (c n * z').k.val := by rw [h]
  simp only [mul_i, mul_j, mul_k] at ei ej ek
  have hCi : (c n).i.val = 0 := rfl
  have hCj : (c n).j.val = 1 % n := rfl
  have hCk : (c n).k.val = 0 := rfl
  simp only [hCi, hCj, hCk] at ei ej ek
  have hzi : z.i.val = z'.i.val := mod_add_cancel n _ _ _ z.i.isLt z'.i.isLt ei
  have hzj : z.j.val = z'.j.val := mod_add_cancel n _ _ _ z.j.isLt z'.j.isLt ej
  refine Q_ext (Fin.ext hzi) (Fin.ext hzj) (Fin.ext ?_)
  rw [hzi, hzj] at ek
  rw [Nat.div_eq_of_lt (show (0 + z'.i.val) < n by omega)] at ek
  have hW3 : (1 % n + z'.j.val) / n ≤ n := by
    have : (1 % n + z'.j.val) / n < 2 := by
      apply Nat.div_lt_of_lt_mul
      have : 1 % n < n := Nat.mod_lt _ hn
      omega
    omega
  generalize (1 % n + z'.j.val) / n = W3 at ek hW3
  rw [Nat.zero_mul] at ek
  have hL : (0 + z.k.val + 0 + 0 + n - W3) = (n - W3) + z.k.val := by omega
  have hR : (0 + z'.k.val + 0 + 0 + n - W3) = (n - W3) + z'.k.val := by omega
  rw [hL, hR] at ek
  exact mod_add_cancel n _ _ _ z.k.isLt z'.k.isLt ek

/-- Every triple is enumerated by `allQ n`. -/
theorem mem_allQ (n : Nat) [NeZero n] (q : Q n) : q ∈ allQ n := by
  unfold allQ
  rw [List.mem_flatMap]
  refine ⟨q.i, List.mem_finRange q.i, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨q.j, List.mem_finRange q.j, ?_⟩
  rw [List.mem_map]
  exact ⟨q.k, List.mem_finRange q.k, rfl⟩

/-- `reduce n A⁻¹` is the search-computed inverse `inv (a n)`. -/
theorem reduce_Ainv (n : Nat) [NeZero n] : reduce n H.A⁻¹ = inv (a n) := by
  have hright : a n * reduce n H.A⁻¹ = one n := by
    rw [← reduce_A, ← reduce_mul, H.mul_inv_self', reduce_one]
  have hbeq : (a n * reduce n H.A⁻¹ == one n) = true := by
    simp only [BEq.beq]; rw [hright]; exact decide_eq_true rfl
  have hne : inv? (a n) ≠ none := by
    intro hnone
    unfold inv? at hnone
    rw [List.find?_eq_none] at hnone
    exact absurd hbeq (by have := hnone _ (mem_allQ n (reduce n H.A⁻¹)); simp_all)
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hne
  have hpred : (a n * r == one n) = true := by
    unfold inv? at hr
    exact List.find?_some (p := fun x => a n * x == one n) (l := allQ n) hr
  have hr_eq : a n * r = one n := by
    have := hpred; simp only [BEq.beq] at this; exact of_decide_eq_true this
  have hinv : inv (a n) = r := by unfold inv; rw [hr]; rfl
  rw [hinv]
  apply a_left_cancel n
  rw [hright, hr_eq]

/-- `reduce n C⁻¹` is the search-computed inverse `inv (c n)`. -/
theorem reduce_Cinv (n : Nat) [NeZero n] : reduce n H.C⁻¹ = inv (c n) := by
  have hright : c n * reduce n H.C⁻¹ = one n := by
    rw [← reduce_C, ← reduce_mul, H.mul_inv_self', reduce_one]
  have hbeq : (c n * reduce n H.C⁻¹ == one n) = true := by
    simp only [BEq.beq]; rw [hright]; exact decide_eq_true rfl
  have hne : inv? (c n) ≠ none := by
    intro hnone
    unfold inv? at hnone
    rw [List.find?_eq_none] at hnone
    exact absurd hbeq (by have := hnone _ (mem_allQ n (reduce n H.C⁻¹)); simp_all)
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hne
  have hpred : (c n * r == one n) = true := by
    unfold inv? at hr
    exact List.find?_some (p := fun x => c n * x == one n) (l := allQ n) hr
  have hr_eq : c n * r = one n := by
    have := hpred; simp only [BEq.beq] at this; exact of_decide_eq_true this
  have hinv : inv (c n) = r := by unfold inv; rw [hr]; rfl
  rw [hinv]
  apply c_left_cancel n
  rw [hright, hr_eq]

/-! ### The eval bridge -/

/-- The crux step lemma: reducing a left multiplication by a step generator
intertwines with `Q.evalStep`. -/
theorem reduce_step_mul (n : Nat) [NeZero n] (s : H.Step) (x : H) :
    reduce n (H.Step.eval s * x) = Q.evalStep s * reduce n x := by
  cases s with
  | Ap =>
    show reduce n (H.A * x) = a n * reduce n x
    rw [reduce_mul, reduce_A]
  | Am =>
    show reduce n (H.A⁻¹ * x) = inv (a n) * reduce n x
    rw [reduce_mul, reduce_Ainv]
  | Cp =>
    show reduce n (H.C * x) = c n * reduce n x
    rw [reduce_mul, reduce_C]
  | Cm =>
    show reduce n (H.C⁻¹ * x) = inv (c n) * reduce n x
    rw [reduce_mul, reduce_Cinv]

/-- Word evaluation in `Q n` equals `reduce` of word evaluation in `H`. -/
theorem reduce_evalWord (n : Nat) [NeZero n] (w : H.Word) :
    Q.evalWord w = reduce n (H.evalWord w) := by
  induction w with
  | nil =>
    show one n = reduce n (1 : H)
    rw [reduce_one]
  | cons s ss ih =>
    show Q.evalStep s * Q.evalWord ss = reduce n (H.Step.eval s * H.evalWord ss)
    rw [ih, reduce_step_mul]

end Q

end Heisenberg
