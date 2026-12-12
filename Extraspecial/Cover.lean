/-
# Extraspecial.Cover — integer cover `H k`, reduction `reduce`, section `lift`

Self-contained.  No Mathlib (core Lean 4 only).

This packet supplies the rank-`k` analogue of the rank-1 `Heisenberg.Reduce`
bridge.  It defines:

  * the integer cover `H k` (the infinite, carry-free `k`-fold Heisenberg),
    with `One`/`Mul` instances and the distinguished elements `Z`, `A i`, `C i`;
  * a self-contained `intToFin n : Int → Fin n` with the basic helper lemmas;
  * the reduction map `reduce k n : H k → X k n` and its section
    `lift : X k n → H k`;
  * the EASY reduction lemmas `reduce_one`, `reduce_lift`, `reduce_Z`,
    `reduce_A`, `reduce_C` (multiplicativity `reduce_mul` is deferred).

The reduction formula mirrors the rank-1 precedent coordinatewise: each
horizontal coordinate reduces by `emod n`, and the central coordinate absorbs
the per-block `a`-carries minus the per-block `c`-carries.
-/

import Extraspecial.Basic

namespace Extraspecial

/-! ### The integer cover `H k` -/

/-- The integer cover of `X k n`: the infinite, carry-free `k`-fold Heisenberg
group with horizontal coordinates `a i`, `c i` (`i : Fin k`) in `Int` and one
central coordinate `z : Int`. -/
structure H (k : Nat) where
  a : Fin k → Int
  c : Fin k → Int
  z : Int

/-- Coordinatewise extensionality for `H k`. -/
@[ext] theorem H.ext {k : Nat} {x y : H k}
    (ha : x.a = y.a) (hc : x.c = y.c) (hz : x.z = y.z) : x = y := by
  cases x; cases y; cases ha; cases hc; cases hz; rfl

/-- Sum of `f i` over `i : Fin k` (fold over `List.finRange k`; no Mathlib),
`Int`-valued analogue of `Extraspecial.sumFin`. -/
def sumFinInt (k : Nat) (f : Fin k → Int) : Int :=
  ((List.finRange k).map f).foldr (· + ·) 0

/-- `Int`-valued coordinate vector that is `v` at index `i` and `0` elsewhere. -/
def singleI {k : Nat} (i : Fin k) (v : Int) : Fin k → Int :=
  fun j => if j = i then v else 0

/-- Identity element `(0, 0, 0)`. -/
def H.one (k : Nat) : H k := ⟨fun _ => 0, fun _ => 0, 0⟩

instance (k : Nat) : One (H k) := ⟨H.one k⟩

/-- Multiplication: horizontal coordinates add (no reduction); the central
coordinate accumulates the symplectic pairing `Σ_i a_i · c'_i`. -/
def H.mul {k : Nat} (x y : H k) : H k :=
  ⟨fun i => x.a i + y.a i, fun i => x.c i + y.c i,
   x.z + y.z + sumFinInt k (fun i => x.a i * y.c i)⟩

instance (k : Nat) : Mul (H k) := ⟨H.mul⟩

/-- Central generator `z = (0, 0, 1)`. -/
def H.Z (k : Nat) : H k := ⟨fun _ => 0, fun _ => 0, 1⟩

/-- Positive `a`-generator in block `i`: `a_i = (e_i, 0, 0)`. -/
def H.A {k : Nat} (i : Fin k) : H k := ⟨singleI i 1, fun _ => 0, 0⟩

/-- Positive `c`-generator in block `i`: `c_i = (0, e_i, 0)`. -/
def H.C {k : Nat} (i : Fin k) : H k := ⟨fun _ => 0, singleI i 1, 0⟩

/-! ### `sumFinInt` helpers -/

/-- The sum of the all-zero function is `0`. -/
theorem sumFinInt_zero (k : Nat) : sumFinInt k (fun _ => (0 : Int)) = 0 := by
  unfold sumFinInt
  induction (List.finRange k) with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih, Int.add_zero]

/-- If `f i = 0` for every `i`, then `sumFinInt k f = 0`. -/
theorem sumFinInt_eq_zero {k : Nat} {f : Fin k → Int} (h : ∀ i, f i = 0) :
    sumFinInt k f = 0 := by
  have : f = (fun _ => (0 : Int)) := funext h
  rw [this, sumFinInt_zero]

/-! ### `Int → Fin n` helper (self-contained mirror of rank-1 `intToFin`) -/

/-- `0 < n` from `NeZero n`. -/
theorem pos_of_neZero (n : Nat) [NeZero n] : 0 < n :=
  Nat.pos_of_ne_zero (NeZero.ne n)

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

/-- `intToFin n 0 = 0`. -/
theorem intToFin_zero (n : Nat) [NeZero n] : intToFin n 0 = (0 : Fin n) :=
  rfl

/-- To show `(intToFin n m).val = q` (a `Nat`), it suffices that `m emod n = q`. -/
theorem intToFin_val_eq_of_emod (n : Nat) [NeZero n] {m : Int} {q : Nat}
    (h : m.emod n = (q : Int)) : (intToFin n m).val = q := by
  have : ((intToFin n m).val : Int) = (q : Int) := by rw [intToFin_val_int, h]
  exact_mod_cast this

/-- `intToFin n 1 = 1`. -/
theorem intToFin_one (n : Nat) [NeZero n] : intToFin n 1 = (1 : Fin n) := by
  apply Fin.ext
  apply intToFin_val_eq_of_emod
  show (1 : Int).emod n = ((1 : Fin n).val : Int)
  have h1 : (1 : Fin n).val = 1 % n := rfl
  rw [h1]
  norm_cast

/-- For `v : Fin n`, the `Int`-cast of `v.val` reduces back to `v`
(since `0 ≤ v.val < n`). -/
theorem intToFin_coe_val (n : Nat) [NeZero n] (v : Fin n) :
    intToFin n ((v.val : Int)) = v := by
  apply Fin.ext
  apply intToFin_val_eq_of_emod
  exact Int.emod_eq_of_lt (Int.natCast_nonneg v.val) (by exact_mod_cast v.isLt)

/-- For `v : Fin n`, the `Int`-cast of `v.val` has `ediv n = 0`
(since `0 ≤ v.val < n`). -/
theorem natCast_val_ediv (n : Nat) [NeZero n] (v : Fin n) :
    ((v.val : Int)).ediv (n : Int) = 0 := by
  apply Int.ediv_eq_zero_of_lt (Int.natCast_nonneg v.val)
  exact_mod_cast v.isLt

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

/-- For `n = 1`, `Fin 1` is a singleton, so `intToFin 1 m = 0` for every `m`. -/
theorem intToFin_eq_zero_of_n_eq_one (m : Int) : intToFin 1 m = (0 : Fin 1) := by
  apply Fin.ext
  have h : (intToFin 1 m).val < 1 := (intToFin 1 m).isLt
  have h0 : (0 : Fin 1).val = 0 := rfl
  rw [h0]; omega

/-- For `2 ≤ n`, `(1 : Int).ediv n = 0` (the integer division `1 / n` is `0`). -/
theorem one_ediv_eq_zero_of_two_le {n : Nat} (h2 : 2 ≤ n) : (1 : Int).ediv (n : Int) = 0 := by
  apply Int.ediv_eq_zero_of_lt
  · exact Int.one_nonneg
  · exact_mod_cast (by omega : (1 : Nat) < n)

/-- For `2 ≤ n`, every `singleI i 1`-carry vanishes, so the carry sum is `0`. -/
theorem sumFinInt_singleI_one_ediv_eq_zero {k n : Nat} (i : Fin k) (h2 : 2 ≤ n) :
    sumFinInt k (fun j => (singleI i 1 j).ediv (n : Int)) = 0 := by
  apply sumFinInt_eq_zero
  intro j
  unfold singleI
  by_cases hj : j = i
  · rw [if_pos hj]; exact one_ediv_eq_zero_of_two_le h2
  · rw [if_neg hj]; exact Int.zero_ediv _

/-! ### The reduction map and its section -/

/-- Reduce an integer cover element to the finite quotient `X k n`.  Each
horizontal coordinate reduces by `emod n`; the central coordinate absorbs the
per-block `a`-carries minus the per-block `c`-carries. -/
def reduce (k n : Nat) [NeZero n] (x : H k) : X k n :=
  ⟨fun i => intToFin n (x.a i), fun i => intToFin n (x.c i),
   intToFin n (x.z + sumFinInt k (fun i => (x.a i).ediv n) - sumFinInt k (fun i => (x.c i).ediv n))⟩

/-- The canonical section `lift : X k n → H k`: cast each coordinate. -/
def lift {k n : Nat} (x : X k n) : H k :=
  ⟨fun i => ((x.a i).val : Int), fun i => ((x.c i).val : Int), (x.z.val : Int)⟩

/-! ### The EASY reduction lemmas -/

/-- `reduce` sends the identity to the identity. -/
theorem reduce_one (k n : Nat) [NeZero n] : reduce k n (1 : H k) = (1 : X k n) := by
  show reduce k n (H.one k) = one k n
  apply X.ext
  · funext i
    show intToFin n (0 : Int) = (0 : Fin n)
    exact intToFin_zero n
  · funext i
    show intToFin n (0 : Int) = (0 : Fin n)
    exact intToFin_zero n
  · show intToFin n ((0 : Int) + sumFinInt k (fun _ => (0 : Int).ediv n)
        - sumFinInt k (fun _ => (0 : Int).ediv n)) = (0 : Fin n)
    have hz0 : sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun _ => Int.zero_ediv _)
    rw [hz0, Int.add_zero, Int.sub_zero]
    exact intToFin_zero n

/-- `reduce` recovers the original element from its lift. -/
theorem reduce_lift (k n : Nat) [NeZero n] (x : X k n) : reduce k n (lift x) = x := by
  apply X.ext
  · funext i
    show intToFin n ((x.a i).val : Int) = x.a i
    exact intToFin_coe_val n (x.a i)
  · funext i
    show intToFin n ((x.c i).val : Int) = x.c i
    exact intToFin_coe_val n (x.c i)
  · show intToFin n ((x.z.val : Int)
        + sumFinInt k (fun i => ((x.a i).val : Int).ediv (n : Int))
        - sumFinInt k (fun i => ((x.c i).val : Int).ediv (n : Int))) = x.z
    have hza : sumFinInt k (fun i => ((x.a i).val : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun i => natCast_val_ediv n (x.a i))
    have hzc : sumFinInt k (fun i => ((x.c i).val : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun i => natCast_val_ediv n (x.c i))
    rw [hza, hzc, Int.add_zero, Int.sub_zero]
    exact intToFin_coe_val n x.z

/-- `reduce` sends the central generator to `Z`. -/
theorem reduce_Z (k n : Nat) [NeZero n] : reduce k n (H.Z k) = Z k n := by
  show reduce k n (H.Z k) = Z k n
  apply X.ext
  · funext i
    show intToFin n (0 : Int) = (0 : Fin n)
    exact intToFin_zero n
  · funext i
    show intToFin n (0 : Int) = (0 : Fin n)
    exact intToFin_zero n
  · show intToFin n ((1 : Int) + sumFinInt k (fun _ => (0 : Int).ediv n)
        - sumFinInt k (fun _ => (0 : Int).ediv n)) = (1 : Fin n)
    have hz0 : sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun _ => Int.zero_ediv _)
    rw [hz0, Int.add_zero, Int.sub_zero]
    exact intToFin_one n

/-- `reduce` sends the `a`-generator to `A i`. -/
theorem reduce_A (k n : Nat) [NeZero n] (i : Fin k) : reduce k n (H.A i) = A i := by
  show reduce k n (H.A i) = A i
  apply X.ext
  · -- a-coordinate: `fun j => intToFin n (singleI i 1 j) = single i 1`
    funext j
    show intToFin n (singleI i 1 j) = single i (1 : Fin n) j
    unfold singleI single
    by_cases hj : j = i
    · rw [if_pos hj, if_pos hj]; exact intToFin_one n
    · rw [if_neg hj, if_neg hj]; exact intToFin_zero n
  · funext j
    show intToFin n (0 : Int) = (0 : Fin n)
    exact intToFin_zero n
  · -- z-coordinate: the a-carry sum is `Σ_j (singleI i 1 j).ediv n`, the c-carry
    -- sum is `0`.  For `n ≥ 2` every `singleI`-carry vanishes; for `n = 1` the
    -- whole `Fin 1` target collapses.
    show intToFin n ((0 : Int) + sumFinInt k (fun j => (singleI i 1 j).ediv n)
        - sumFinInt k (fun _ => (0 : Int).ediv n)) = (0 : Fin n)
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · -- n = 1: `Fin 1` is a singleton.
      have hn1 : n = 1 := by have := pos_of_neZero n; omega
      subst hn1
      exact intToFin_eq_zero_of_n_eq_one _
    · -- n ≥ 2: both carry sums are `0`.
      have hz0 : sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv (n : Int)) = 0 :=
        sumFinInt_eq_zero (fun _ => Int.zero_ediv _)
      rw [hz0, sumFinInt_singleI_one_ediv_eq_zero i h2, Int.add_zero, Int.sub_zero]
      exact intToFin_zero n

/-- `reduce` sends the `c`-generator to `C i`. -/
theorem reduce_C (k n : Nat) [NeZero n] (i : Fin k) : reduce k n (H.C i) = C i := by
  show reduce k n (H.C i) = C i
  apply X.ext
  · funext j
    show intToFin n (0 : Int) = (0 : Fin n)
    exact intToFin_zero n
  · -- c-coordinate: `fun j => intToFin n (singleI i 1 j) = single i 1`
    funext j
    show intToFin n (singleI i 1 j) = single i (1 : Fin n) j
    unfold singleI single
    by_cases hj : j = i
    · rw [if_pos hj, if_pos hj]; exact intToFin_one n
    · rw [if_neg hj, if_neg hj]; exact intToFin_zero n
  · -- z-coordinate: the a-carry sum is `0`, the c-carry sum is
    -- `Σ_j (singleI i 1 j).ediv n`.  For `n ≥ 2` it vanishes; for `n = 1` the
    -- whole `Fin 1` target collapses.
    show intToFin n ((0 : Int) + sumFinInt k (fun _ => (0 : Int).ediv n)
        - sumFinInt k (fun j => (singleI i 1 j).ediv n)) = (0 : Fin n)
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · -- n = 1: `Fin 1` is a singleton.
      have hn1 : n = 1 := by have := pos_of_neZero n; omega
      subst hn1
      exact intToFin_eq_zero_of_n_eq_one _
    · -- n ≥ 2: both carry sums are `0`.
      have hz0 : sumFinInt k (fun (_ : Fin k) => (0 : Int).ediv (n : Int)) = 0 :=
        sumFinInt_eq_zero (fun _ => Int.zero_ediv _)
      rw [hz0, sumFinInt_singleI_one_ediv_eq_zero i h2, Int.add_zero, Int.sub_zero]
      exact intToFin_zero n

/-! ### Multiplicativity of `reduce` (the carry-convention audit) -/

universe u

/-- Foldr linearity (addition) over an arbitrary list. -/
theorem foldr_map_add {α : Type u} (l : List α) (f g : α → Int) :
    (l.map (fun i => f i + g i)).foldr (· + ·) 0
      = (l.map f).foldr (· + ·) 0 + (l.map g).foldr (· + ·) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih]; omega

/-- Foldr linearity (subtraction) over an arbitrary list. -/
theorem foldr_map_sub {α : Type u} (l : List α) (f g : α → Int) :
    (l.map (fun i => f i - g i)).foldr (· + ·) 0
      = (l.map f).foldr (· + ·) 0 - (l.map g).foldr (· + ·) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih]; omega

/-- `sumFinInt` respects pointwise equality. -/
theorem sumFinInt_congr (k : Nat) {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    sumFinInt k f = sumFinInt k g := by
  have : f = g := funext h; rw [this]

/-- `sumFinInt` is additive. -/
theorem sumFinInt_add (k : Nat) (f g : Fin k → Int) :
    sumFinInt k (fun i => f i + g i) = sumFinInt k f + sumFinInt k g := by
  unfold sumFinInt; exact foldr_map_add (List.finRange k) f g

/-- `sumFinInt` is subtractive. -/
theorem sumFinInt_sub (k : Nat) (f g : Fin k → Int) :
    sumFinInt k (fun i => f i - g i) = sumFinInt k f - sumFinInt k g := by
  unfold sumFinInt; exact foldr_map_sub (List.finRange k) f g

/-- Mod-distribution through a foldr sum. -/
theorem foldr_map_emod (n : Nat) {α : Type u} (l : List α) (f : α → Int) :
    ((l.map f).foldr (· + ·) 0) % (n : Int)
      = ((l.map (fun i => (f i) % n)).foldr (· + ·) 0) % (n : Int) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [Int.add_emod (f x % n), Int.emod_emod_of_dvd (f x) (Int.dvd_refl _), ← ih,
        ← Int.add_emod (f x)]

/-- Mod distributes through `sumFinInt`. -/
theorem sumFinInt_emod (k n : Nat) (f : Fin k → Int) :
    (sumFinInt k f) % (n : Int) = (sumFinInt k (fun i => (f i) % n)) % (n : Int) := by
  unfold sumFinInt; exact foldr_map_emod n (List.finRange k) f

/-- Nat→Int bridge for `sumFin`/`sumFinInt`. -/
theorem foldr_natCast {α : Type u} (l : List α) (f : α → Nat) :
    ((l.map (fun i => (f i : Int))).foldr (· + ·) 0)
      = (((l.map f).foldr (· + ·) 0 : Nat) : Int) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih]; push_cast; omega

/-- `sumFinInt` of a `Nat`-cast equals the `Int`-cast of the `Nat` `sumFin`. -/
theorem sumFinInt_natCast (k : Nat) (f : Fin k → Nat) :
    sumFinInt k (fun i => (f i : Int)) = ((sumFin k f : Nat) : Int) := by
  unfold sumFinInt sumFin; exact foldr_natCast (List.finRange k) f

/-- Foldr of a `≤ 1` function is bounded by the list length. -/
theorem foldr_le_length {α : Type u} (l : List α) (f : α → Nat) (h : ∀ x, f x ≤ 1) :
    (l.map f).foldr (· + ·) 0 ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, List.length_cons]; have := h x; omega

/-- A `sumFin` of a `≤ 1` function is bounded by `k`. -/
theorem sumFin_le (k : Nat) (f : Fin k → Nat) (h : ∀ i, f i ≤ 1) : sumFin k f ≤ k := by
  unfold sumFin
  have := foldr_le_length (List.finRange k) f h
  rwa [List.length_finRange] at this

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

/-- The per-index carry congruence — the rank-`k` carry-convention audit.
With `A, B, C, D` standing for `x.aᵢ, y.aᵢ, x.cᵢ, y.cᵢ`, the per-block contribution
to the central coordinate before reduction equals (mod `n`) the contribution
computed from the reduced coordinates plus the per-coordinate `ediv` leaks.  This
lemma closes only because the cross term `A·D`, the `a`-carry `(A+B)/n`, and the
`c`-carry `(C+D)/n` each factor with the *same* sign convention as rank-1; the
difference is exactly `n · (A·(D/n) + (A/n)·D − n·(A/n)·(D/n))`. -/
theorem per_index_carry (n : Nat) (hn : 0 < n) (A B C D : Int) :
    (A * D + (A + B) / n - (C + D) / n) % n
  = (A / n + B / n - C / n - D / n
      + (A % n) * (D % n)
      + (A % n + B % n) / n
      - (C % n + D % n) / n) % n := by
  haveI : NeZero n := ⟨by omega⟩
  rw [ediv_add_split n A B, ediv_add_split n C D, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  generalize hCi : (A % n + B % n) / n = Ci
  generalize hCj : (C % n + D % n) / n = Cj
  have hA : A % n = A - (n:Int) * (A / n) := by have := Int.emod_add_mul_ediv A n; omega
  have hD : D % n = D - (n:Int) * (D / n) := by have := Int.emod_add_mul_ediv D n; omega
  rw [hA, hD, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [show A * ((n:Int) * (D / n)) = (n:Int) * (A * (D / n)) by rw [Int.mul_left_comm]]
  rw [show ((n:Int) * (A / n)) * D = (n:Int) * ((A / n) * D) by rw [Int.mul_assoc]]
  rw [show ((n:Int) * (A / n)) * ((n:Int) * (D / n))
        = (n:Int) * ((n:Int) * ((A / n) * (D / n))) by
        rw [Int.mul_assoc, Int.mul_left_comm (A/n)]]
  generalize A * D = AD
  generalize A * (D / (n:Int)) = AqD
  generalize (A / (n:Int)) * D = qAD
  generalize (A / (n:Int)) * (D / (n:Int)) = qAqD
  generalize A / (n:Int) = qA
  generalize B / (n:Int) = qB
  generalize C / (n:Int) = qC
  generalize D / (n:Int) = qD
  have hgoal :
      (AD + (qA + qB + Ci) - (qC + qD + Cj)
        - (qA + qB - qC - qD + (AD - (n:Int) * AqD - ((n:Int) * qAD - (n:Int) * ((n:Int) * qAqD))) + Ci - Cj))
      = (n:Int) * (AqD + qAD - (n:Int) * qAqD) := by
    rw [Int.mul_sub, Int.mul_add]; omega
  rw [hgoal, Int.mul_emod_right]

/-- `reduce` is multiplicative: `reduce k n (x * y) = reduce k n x * reduce k n y`. -/
theorem reduce_mul (k n : Nat) [NeZero n] (x y : H k) :
    reduce k n (x * y) = reduce k n x * reduce k n y := by
  have hn : 0 < n := pos_of_neZero n
  apply X.ext
  · -- a-coordinate
    funext i
    apply Fin.ext
    show (intToFin n (x.a i + y.a i)).val
        = ((intToFin n (x.a i)).val + (intToFin n (y.a i)).val) % n
    apply intToFin_val_eq_of_emod
    push_cast [intToFin_val_int]
    exact Int.add_emod (x.a i) (y.a i) n
  · -- c-coordinate
    funext i
    apply Fin.ext
    show (intToFin n (x.c i + y.c i)).val
        = ((intToFin n (x.c i)).val + (intToFin n (y.c i)).val) % n
    apply intToFin_val_eq_of_emod
    push_cast [intToFin_val_int]
    exact Int.add_emod (x.c i) (y.c i) n
  · -- z-coordinate (the crux)
    apply Fin.ext
    apply intToFin_val_eq_of_emod
    -- Step A: convert the RHS Nat z-value to an Int `% n` expression.
    have hcle : sumFin k (fun i => (((reduce k n x).c i).val + ((reduce k n y).c i).val) / n)
        ≤ ((reduce k n x).z.val + (reduce k n y).z.val
            + sumFin k (fun i => ((reduce k n x).a i).val * ((reduce k n y).c i).val)
            + sumFin k (fun i => (((reduce k n x).a i).val + ((reduce k n y).a i).val) / n)
            + k * n) := by
      have hb : sumFin k (fun i => (((reduce k n x).c i).val + ((reduce k n y).c i).val) / n) ≤ k := by
        apply sumFin_le; intro i
        have hu := ((reduce k n x).c i).isLt; have hv := ((reduce k n y).c i).isLt
        have : (((reduce k n x).c i).val + ((reduce k n y).c i).val) / n < 2 := by
          apply Nat.div_lt_of_lt_mul; omega
        omega
      have : k ≤ k * n := Nat.le_mul_of_pos_right k hn
      omega
    have hzval : (reduce k n x * reduce k n y).z.val
        = ((reduce k n x).z.val + (reduce k n y).z.val
            + sumFin k (fun i => ((reduce k n x).a i).val * ((reduce k n y).c i).val)
            + sumFin k (fun i => (((reduce k n x).a i).val + ((reduce k n y).a i).val) / n)
            + k * n - sumFin k (fun i => (((reduce k n x).c i).val + ((reduce k n y).c i).val) / n)) % n := rfl
    have hRHS : (((reduce k n x * reduce k n y).z.val : Nat) : Int)
        = (((reduce k n x).z.val : Int) + ((reduce k n y).z.val : Int)
            + (sumFin k (fun i => ((reduce k n x).a i).val * ((reduce k n y).c i).val) : Int)
            + (sumFin k (fun i => (((reduce k n x).a i).val + ((reduce k n y).a i).val) / n) : Int)
            + (k:Int) * (n:Int)
            - (sumFin k (fun i => (((reduce k n x).c i).val + ((reduce k n y).c i).val) / n) : Int)) % (n:Int) := by
      rw [hzval, Int.natCast_emod, Int.natCast_sub hcle]; push_cast; omega
    rw [hRHS]
    -- Step B: convert the rz-values and the three Nat carry sums to Int `emod` forms.
    have hrzx : ((reduce k n x).z.val : Int)
        = (x.z + sumFinInt k (fun i => (x.a i).ediv n) - sumFinInt k (fun i => (x.c i).ediv n)) % n :=
      intToFin_val_int n _
    have hrzy : ((reduce k n y).z.val : Int)
        = (y.z + sumFinInt k (fun i => (y.a i).ediv n) - sumFinInt k (fun i => (y.c i).ediv n)) % n :=
      intToFin_val_int n _
    have hcross : ((sumFin k (fun i => ((reduce k n x).a i).val * ((reduce k n y).c i).val) : Nat) : Int)
        = sumFinInt k (fun i => (x.a i % (n:Int)) * (y.c i % (n:Int))) := by
      rw [← sumFinInt_natCast k (fun i => ((reduce k n x).a i).val * ((reduce k n y).c i).val)]
      apply sumFinInt_congr; intro i
      have hax : (((reduce k n x).a i).val : Int) = x.a i % n := intToFin_val_int n (x.a i)
      have hcy : (((reduce k n y).c i).val : Int) = y.c i % n := intToFin_val_int n (y.c i)
      push_cast; rw [hax, hcy]
    have hcarryA : ((sumFin k (fun i => (((reduce k n x).a i).val + ((reduce k n y).a i).val) / n) : Nat) : Int)
        = sumFinInt k (fun i => (x.a i % (n:Int) + y.a i % (n:Int)) / (n:Int)) := by
      rw [← sumFinInt_natCast k (fun i => (((reduce k n x).a i).val + ((reduce k n y).a i).val) / n)]
      apply sumFinInt_congr; intro i
      have hax : (((reduce k n x).a i).val : Int) = x.a i % n := intToFin_val_int n (x.a i)
      have hay : (((reduce k n y).a i).val : Int) = y.a i % n := intToFin_val_int n (y.a i)
      rw [Int.natCast_ediv]; push_cast; rw [hax, hay]
    have hcarryC : ((sumFin k (fun i => (((reduce k n x).c i).val + ((reduce k n y).c i).val) / n) : Nat) : Int)
        = sumFinInt k (fun i => (x.c i % (n:Int) + y.c i % (n:Int)) / (n:Int)) := by
      rw [← sumFinInt_natCast k (fun i => (((reduce k n x).c i).val + ((reduce k n y).c i).val) / n)]
      apply sumFinInt_congr; intro i
      have hcx : (((reduce k n x).c i).val : Int) = x.c i % n := intToFin_val_int n (x.c i)
      have hcy : (((reduce k n y).c i).val : Int) = y.c i % n := intToFin_val_int n (y.c i)
      rw [Int.natCast_ediv]; push_cast; rw [hcx, hcy]
    rw [hrzx, hrzy, hcross, hcarryA, hcarryC]
    -- Step C: the pure Int `% n` identity.
    -- LHS = (x.z+y.z) + sumFinInt LHSperindex.
    have hLHS : (((x * y).z + sumFinInt k (fun i => ((x * y).a i).ediv (n:Int))) - sumFinInt k (fun i => ((x * y).c i).ediv (n:Int)))
        = (x.z + y.z) + sumFinInt k (fun i => x.a i * y.c i + (x.a i + y.a i) / n - (x.c i + y.c i) / n) := by
      have hz : (x * y).z = x.z + y.z + sumFinInt k (fun i => x.a i * y.c i) := rfl
      have hae : sumFinInt k (fun i => ((x * y).a i).ediv (n:Int)) = sumFinInt k (fun i => (x.a i + y.a i) / n) := rfl
      have hce : sumFinInt k (fun i => ((x * y).c i).ediv (n:Int)) = sumFinInt k (fun i => (x.c i + y.c i) / n) := rfl
      rw [hz, hae, hce]
      rw [show (fun i => x.a i * y.c i + (x.a i + y.a i) / n - (x.c i + y.c i) / n)
            = (fun i => (x.a i * y.c i + (x.a i + y.a i) / n) - (x.c i + y.c i) / n) from rfl]
      rw [sumFinInt_sub k (fun i => x.a i * y.c i + (x.a i + y.a i) / n) (fun i => (x.c i + y.c i) / n)]
      rw [sumFinInt_add k (fun i => x.a i * y.c i) (fun i => (x.a i + y.a i) / n)]
      omega
    -- RHS combine: per-coordinate ediv leaks + reduced sums = sumFinInt RHSperindex.
    have hcomb : sumFinInt k (fun i => (x.a i).ediv (n:Int)) + sumFinInt k (fun i => (y.a i).ediv (n:Int))
          - sumFinInt k (fun i => (x.c i).ediv (n:Int)) - sumFinInt k (fun i => (y.c i).ediv (n:Int))
          + sumFinInt k (fun i => x.a i % (n:Int) * (y.c i % (n:Int)))
          + sumFinInt k (fun i => (x.a i % (n:Int) + y.a i % (n:Int)) / (n:Int))
          - sumFinInt k (fun i => (x.c i % (n:Int) + y.c i % (n:Int)) / (n:Int))
        = sumFinInt k (fun i => (x.a i)/n + (y.a i)/n - (x.c i)/n - (y.c i)/n
            + x.a i % n * (y.c i % n) + (x.a i % n + y.a i % n)/n - (x.c i % n + y.c i % n)/n) := by
      rw [show (fun i => (x.a i)/n + (y.a i)/n - (x.c i)/n - (y.c i)/n + x.a i % n * (y.c i % n) + (x.a i % n + y.a i % n)/n - (x.c i % n + y.c i % n)/n)
            = (fun i => ((((((x.a i)/n + (y.a i)/n) - (x.c i)/n) - (y.c i)/n) + x.a i % n * (y.c i % n)) + (x.a i % n + y.a i % n)/n) - (x.c i % n + y.c i % n)/n) from rfl]
      rw [sumFinInt_sub k _ (fun i => (x.c i % n + y.c i % n)/n)]
      rw [sumFinInt_add k _ (fun i => (x.a i % n + y.a i % n)/n)]
      rw [sumFinInt_add k _ (fun i => x.a i % n * (y.c i % n))]
      rw [sumFinInt_sub k _ (fun i => (y.c i)/n)]
      rw [sumFinInt_sub k _ (fun i => (x.c i)/n)]
      rw [sumFinInt_add k (fun i => (x.a i)/n) (fun i => (y.a i)/n)]
      rfl
    rw [hLHS]
    generalize hSxa : sumFinInt k (fun i => (x.a i).ediv (n:Int)) = Sxa
    generalize hSxc : sumFinInt k (fun i => (x.c i).ediv (n:Int)) = Sxc
    generalize hSya : sumFinInt k (fun i => (y.a i).ediv (n:Int)) = Sya
    generalize hSyc : sumFinInt k (fun i => (y.c i).ediv (n:Int)) = Syc
    rw [hSxa, hSxc, hSya, hSyc] at hcomb
    -- clean RHS: drop the inner `% n` and the `k*n`.
    rw [show (((((x.z + Sxa - Sxc) % (n:Int) + (y.z + Sya - Syc) % (n:Int)
                  + sumFinInt k (fun i => x.a i % (n:Int) * (y.c i % (n:Int))))
                + sumFinInt k (fun i => (x.a i % (n:Int) + y.a i % (n:Int)) / (n:Int)))
              + (k:Int) * (n:Int)
              - sumFinInt k (fun i => (x.c i % (n:Int) + y.c i % (n:Int)) / (n:Int))) % (n:Int))
          = ((x.z + Sxa - Sxc) + (y.z + Sya - Syc)
              + sumFinInt k (fun i => x.a i % (n:Int) * (y.c i % (n:Int)))
              + sumFinInt k (fun i => (x.a i % (n:Int) + y.a i % (n:Int)) / (n:Int))
              - sumFinInt k (fun i => (x.c i % (n:Int) + y.c i % (n:Int)) / (n:Int))) % (n:Int) from by
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
          have hAd : (x.z + Sxa - Sxc) % (n:Int) = (x.z + Sxa - Sxc) - (n:Int) * ((x.z + Sxa - Sxc) / n) := by
            have := Int.emod_add_mul_ediv (x.z + Sxa - Sxc) n; omega
          have hBd : (y.z + Sya - Syc) % (n:Int) = (y.z + Sya - Syc) - (n:Int) * ((y.z + Sya - Syc) / n) := by
            have := Int.emod_add_mul_ediv (y.z + Sya - Syc) n; omega
          rw [hAd, hBd, Int.mul_comm (k:Int) (n:Int)]
          rw [show ((((x.z + Sxa - Sxc) - (n:Int) * ((x.z + Sxa - Sxc) / n)
                    + ((y.z + Sya - Syc) - (n:Int) * ((y.z + Sya - Syc) / n))
                    + sumFinInt k (fun i => x.a i % (n:Int) * (y.c i % (n:Int))))
                  + sumFinInt k (fun i => (x.a i % (n:Int) + y.a i % (n:Int)) / (n:Int)))
                + (n:Int) * (k:Int)
                - sumFinInt k (fun i => (x.c i % (n:Int) + y.c i % (n:Int)) / (n:Int)))
              - ((x.z + Sxa - Sxc) + (y.z + Sya - Syc)
                  + sumFinInt k (fun i => x.a i % (n:Int) * (y.c i % (n:Int)))
                  + sumFinInt k (fun i => (x.a i % (n:Int) + y.a i % (n:Int)) / (n:Int))
                  - sumFinInt k (fun i => (x.c i % (n:Int) + y.c i % (n:Int)) / (n:Int)))
              = (n:Int) * ((k:Int) - (x.z + Sxa - Sxc) / n - (y.z + Sya - Syc) / n) by
                rw [Int.mul_sub, Int.mul_sub]; omega]
          exact Int.mul_emod_right _ _]
    rw [show ((x.z + Sxa - Sxc) + (y.z + Sya - Syc)
              + sumFinInt k (fun i => x.a i % (n:Int) * (y.c i % (n:Int)))
              + sumFinInt k (fun i => (x.a i % (n:Int) + y.a i % (n:Int)) / (n:Int))
              - sumFinInt k (fun i => (x.c i % (n:Int) + y.c i % (n:Int)) / (n:Int)))
          = (x.z + y.z) + (Sxa + Sya - Sxc - Syc
              + sumFinInt k (fun i => x.a i % (n:Int) * (y.c i % (n:Int)))
              + sumFinInt k (fun i => (x.a i % (n:Int) + y.a i % (n:Int)) / (n:Int))
              - sumFinInt k (fun i => (x.c i % (n:Int) + y.c i % (n:Int)) / (n:Int))) by omega]
    rw [hcomb]
    show ((x.z + y.z) + sumFinInt k (fun i => x.a i * y.c i + (x.a i + y.a i) / n - (x.c i + y.c i) / n)) % (n:Int)
        = ((x.z + y.z) + sumFinInt k (fun i => (x.a i)/n + (y.a i)/n - (x.c i)/n - (y.c i)/n
            + x.a i % n * (y.c i % n) + (x.a i % n + y.a i % n)/n - (x.c i % n + y.c i % n)/n)) % (n:Int)
    rw [Int.add_emod (x.z + y.z) (sumFinInt k (fun i => x.a i * y.c i + (x.a i + y.a i) / n - (x.c i + y.c i) / n)),
        Int.add_emod (x.z + y.z) (sumFinInt k (fun i => (x.a i)/n + (y.a i)/n - (x.c i)/n - (y.c i)/n + x.a i % n * (y.c i % n) + (x.a i % n + y.a i % n)/n - (x.c i % n + y.c i % n)/n))]
    congr 2
    rw [sumFinInt_emod k n (fun i => x.a i * y.c i + (x.a i + y.a i) / n - (x.c i + y.c i) / n)]
    rw [sumFinInt_emod k n (fun i => (x.a i)/n + (y.a i)/n - (x.c i)/n - (y.c i)/n + x.a i % n * (y.c i % n) + (x.a i % n + y.a i % n)/n - (x.c i % n + y.c i % n)/n)]
    congr 1
    apply sumFinInt_congr
    intro i
    exact per_index_carry n hn (x.a i) (y.a i) (x.c i) (y.c i)

/-! ### Group laws for the integer cover `H k`

These are the rank-`k` analogues of the rank-1 `Heisenberg.H` group-law lemmas
(`one_mul'`, `mul_one'`, `mul_assoc'`, `inv_mul_self'`, `mul_inv_self'`).  Each
is proved coordinatewise by `H.ext`: the two horizontal coordinates are pure
`Int` identities (`funext` then `Int.add_assoc`/cancellation), and the central
coordinate reduces, after splitting the bilinear sums with `sumFinInt_add`, to a
linear `Int` identity in the three (now-generalized) symplectic sums. -/

/-- Negation distributes through `sumFinInt`. -/
theorem sumFinInt_neg (k : Nat) (f : Fin k → Int) :
    sumFinInt k (fun i => - f i) = - sumFinInt k f := by
  have h : (fun i => - f i) = (fun i => (0 : Int) - f i) := by
    funext i; rw [Int.zero_sub]
  rw [h, sumFinInt_sub k (fun _ => (0 : Int)) f, sumFinInt_zero, Int.zero_sub]

/-- Left identity for the integer cover. -/
theorem H.one_mul {k : Nat} (x : H k) : (1 : H k) * x = x := by
  apply H.ext
  · funext i
    show (0 : Int) + x.a i = x.a i
    exact Int.zero_add _
  · funext i
    show (0 : Int) + x.c i = x.c i
    exact Int.zero_add _
  · show (0 : Int) + x.z + sumFinInt k (fun i => (0 : Int) * x.c i) = x.z
    have hsum : sumFinInt k (fun i => (0 : Int) * x.c i) = 0 :=
      sumFinInt_eq_zero (fun i => Int.zero_mul _)
    rw [hsum, Int.add_zero, Int.zero_add]

/-- Right identity for the integer cover. -/
theorem H.mul_one {k : Nat} (x : H k) : x * (1 : H k) = x := by
  apply H.ext
  · funext i
    show x.a i + (0 : Int) = x.a i
    exact Int.add_zero _
  · funext i
    show x.c i + (0 : Int) = x.c i
    exact Int.add_zero _
  · show x.z + (0 : Int) + sumFinInt k (fun i => x.a i * (0 : Int)) = x.z
    have hsum : sumFinInt k (fun i => x.a i * (0 : Int)) = 0 :=
      sumFinInt_eq_zero (fun i => Int.mul_zero _)
    rw [hsum, Int.add_zero, Int.add_zero]

/-- Associativity for the integer cover (the cocycle identity). -/
theorem H.mul_assoc {k : Nat} (x y w : H k) : (x * y) * w = x * (y * w) := by
  apply H.ext
  · funext i
    show (x.a i + y.a i) + w.a i = x.a i + (y.a i + w.a i)
    exact Int.add_assoc _ _ _
  · funext i
    show (x.c i + y.c i) + w.c i = x.c i + (y.c i + w.c i)
    exact Int.add_assoc _ _ _
  · -- z-coordinate: the cocycle.  Split the two "combined" symplectic sums.
    show (x.z + y.z + sumFinInt k (fun i => x.a i * y.c i)) + w.z
          + sumFinInt k (fun i => (x.a i + y.a i) * w.c i)
        = x.z + (y.z + w.z + sumFinInt k (fun i => y.a i * w.c i))
          + sumFinInt k (fun i => x.a i * (y.c i + w.c i))
    -- LHS combined sum: (x.aᵢ + y.aᵢ)·w.cᵢ = x.aᵢ·w.cᵢ + y.aᵢ·w.cᵢ.
    have hL : sumFinInt k (fun i => (x.a i + y.a i) * w.c i)
        = sumFinInt k (fun i => x.a i * w.c i) + sumFinInt k (fun i => y.a i * w.c i) := by
      rw [← sumFinInt_add k (fun i => x.a i * w.c i) (fun i => y.a i * w.c i)]
      apply sumFinInt_congr; intro i; exact Int.add_mul _ _ _
    -- RHS combined sum: x.aᵢ·(y.cᵢ + w.cᵢ) = x.aᵢ·y.cᵢ + x.aᵢ·w.cᵢ.
    have hR : sumFinInt k (fun i => x.a i * (y.c i + w.c i))
        = sumFinInt k (fun i => x.a i * y.c i) + sumFinInt k (fun i => x.a i * w.c i) := by
      rw [← sumFinInt_add k (fun i => x.a i * y.c i) (fun i => x.a i * w.c i)]
      apply sumFinInt_congr; intro i; exact Int.mul_add _ _ _
    rw [hL, hR]
    generalize sumFinInt k (fun i => x.a i * y.c i) = S1
    generalize sumFinInt k (fun i => x.a i * w.c i) = S2
    generalize sumFinInt k (fun i => y.a i * w.c i) = S3
    omega

/-- Inverse for the integer cover. -/
def H.inv {k : Nat} (x : H k) : H k :=
  ⟨fun i => - x.a i, fun i => - x.c i, - x.z + sumFinInt k (fun i => x.a i * x.c i)⟩

/-- Left inverse: `x⁻¹ · x = 1`. -/
theorem H.inv_mul_self {k : Nat} (x : H k) : H.inv x * x = 1 := by
  apply H.ext
  · funext i
    show (- x.a i) + x.a i = (0 : Int)
    exact Int.add_left_neg _
  · funext i
    show (- x.c i) + x.c i = (0 : Int)
    exact Int.add_left_neg _
  · -- z-coordinate: (-x.z + S) + x.z + Σ (-x.aᵢ)·x.cᵢ = 0, where S = Σ x.aᵢ·x.cᵢ.
    show (- x.z + sumFinInt k (fun i => x.a i * x.c i)) + x.z
          + sumFinInt k (fun i => (- x.a i) * x.c i) = (0 : Int)
    have hneg : sumFinInt k (fun i => (- x.a i) * x.c i)
        = - sumFinInt k (fun i => x.a i * x.c i) := by
      rw [← sumFinInt_neg k (fun i => x.a i * x.c i)]
      apply sumFinInt_congr; intro i; exact Int.neg_mul _ _
    rw [hneg]
    generalize sumFinInt k (fun i => x.a i * x.c i) = S
    omega

/-- Right inverse: `x · x⁻¹ = 1`. -/
theorem H.mul_inv_self {k : Nat} (x : H k) : x * H.inv x = 1 := by
  apply H.ext
  · funext i
    show x.a i + (- x.a i) = (0 : Int)
    exact Int.add_right_neg _
  · funext i
    show x.c i + (- x.c i) = (0 : Int)
    exact Int.add_right_neg _
  · -- z-coordinate: x.z + (-x.z + S) + Σ x.aᵢ·(-x.cᵢ) = 0, where S = Σ x.aᵢ·x.cᵢ.
    show x.z + (- x.z + sumFinInt k (fun i => x.a i * x.c i))
          + sumFinInt k (fun i => x.a i * (- x.c i)) = (0 : Int)
    have hneg : sumFinInt k (fun i => x.a i * (- x.c i))
        = - sumFinInt k (fun i => x.a i * x.c i) := by
      rw [← sumFinInt_neg k (fun i => x.a i * x.c i)]
      apply sumFinInt_congr; intro i; exact Int.mul_neg _ _
    rw [hneg]
    generalize sumFinInt k (fun i => x.a i * x.c i) = S
    omega

end Extraspecial
