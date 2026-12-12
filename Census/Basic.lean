/-
# Census.Basic — the census quotient type `QC` (packet P1, milestone 1)

Self-contained over `Heisenberg.Heisenberg` (no Mathlib, no `Fintype`,
no kernel-evaluation tactic).  Implements the G1-APPROVED spec
`notes/P1_QC_SPEC.md` (consult `20260611-p1-qc-spec-g1-*`): the finite
quotient of the integer Heisenberg group `H` by a census lattice

    N(e11,e12,e22; m; t1,t2) = ⟨(e11,e12,t1), (0,e22,t2), z^m⟩,
    0 ≤ e12 < e22,  m ∣ e11, m ∣ e12, m ∣ e22   (H-normality),

with carrier the HNF box `Fin e11 × Fin e22 × Fin m` (one element per
left coset `N·g`) and multiplication `g * h := reduceC (liftC g *
liftC h)`.  Reduction (normality makes the central correction a
character; the quadratic cocycle terms vanish mod `m`, see the spec):

    k1 = i / e11           x = i  emod e11
    k2 = (j − k1·e12)/e22  y = (j − k1·e12) emod e22
                           t = (k − k1·t1 − k2·t2) emod m

This file: milestone 1 — `Shape`, `QC`, `liftC`/`reduceC`,
`One`/`Mul`, the section law `reduceC_liftC`, unit laws; milestone 2 —
the coset bridge (`memN`, closure, conjugation, `cosetWitness`,
`reduceC_left_coset`), `reduceC_mul`, and the remaining group laws.
Deferred per the G1-approved re-sequencing (consult
`20260611-p2-words-g1-*`): the closed Nat-safe carry val-formulas
(P4-prep; numerically validated by scripts/probe_qc_formula.py),
`allQC` + cardinality (P7-prep), and the `Q n` agreement file
(validation anchor; route recorded in the consult log — it imports
`Heisenberg.Q`, whose `native_decide` certificates stay out of the
`Census` path).

`intToFinP` mirrors the frozen `Heisenberg.Q.intToFin`
(`Heisenberg/Reduce.lean`); it is re-declared here because importing
`Heisenberg.Reduce` would pull the `native_decide`-bearing
`Heisenberg.Q`/`WordMetric` chain into every `Census` build, and
Heisenberg/ is frozen (no refactor of the original).
-/

import Heisenberg.Heisenberg

namespace Census

open Heisenberg

/-! ### Census lattice parameters -/

/-- Parameters of a census lattice `N(e11,e12,e22; m; t1,t2)` in HNF
coordinates, bundled with the domain facts every proof consumes:
positivity, the HNF bound `e12 < e22`, twist bounds, and H-normality
as the three divisibilities `m ∣ e11`, `m ∣ e12`, `m ∣ e22`
(equivalent to `m ∣ gcd`). -/
structure Shape where
  e11 : Nat
  e12 : Nat
  e22 : Nat
  m   : Nat
  t1  : Nat
  t2  : Nat
  pos11  : 0 < e11
  pos22  : 0 < e22
  posm   : 0 < m
  e12_lt : e12 < e22
  t1_lt  : t1 < m
  t2_lt  : t2 < m
  dvd11  : m ∣ e11
  dvd12  : m ∣ e12
  dvd22  : m ∣ e22

instance (P : Shape) : NeZero P.e11 := ⟨by have := P.pos11; omega⟩
instance (P : Shape) : NeZero P.e22 := ⟨by have := P.pos22; omega⟩
instance (P : Shape) : NeZero P.m   := ⟨by have := P.posm; omega⟩

/-! ### The carrier: HNF box -/

/-- The census quotient carrier: the HNF box.  Exactly one element per
left coset `N·g`, so `|QC P| = P.e11 * P.e22 * P.m` by construction. -/
@[ext]
structure QC (P : Shape) where
  x : Fin P.e11
  y : Fin P.e22
  t : Fin P.m
deriving DecidableEq, Repr

namespace QC

variable {P : Shape}

/-! ### `Int → Fin n` helper (mirrors `Q.intToFin`, Reduce.lean) -/

/-- Send an integer into `Fin n` via Euclidean remainder (`emod`,
nonnegative for `n > 0`). -/
def intToFinP (n : Nat) [NeZero n] (a : Int) : Fin n :=
  ⟨(a.emod n).toNat, by
    have hn : (0 : Int) < n := by
      have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      exact_mod_cast this
    have hne : (n : Int) ≠ 0 := by exact_mod_cast (NeZero.ne n)
    have h0 : 0 ≤ a.emod n := Int.emod_nonneg a hne
    have hlt : a.emod n < n := Int.emod_lt_of_pos a hn
    exact (Int.toNat_lt h0).mpr hlt⟩

@[simp] theorem intToFinP_val (n : Nat) [NeZero n] (a : Int) :
    (intToFinP n a).val = (a.emod n).toNat := rfl

/-- The `.val` of `intToFinP`, cast back to `Int`, is exactly `a emod n`. -/
theorem intToFinP_val_int (n : Nat) [NeZero n] (a : Int) :
    ((intToFinP n a).val : Int) = a.emod n := by
  have hne : (n : Int) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have h0 : 0 ≤ a.emod n := Int.emod_nonneg a hne
  rw [intToFinP_val, Int.toNat_of_nonneg h0]

/-- To show `(intToFinP n a).val = q` (a `Nat`), it suffices that
`a emod n = q`. -/
theorem intToFinP_val_eq_of_emod (n : Nat) [NeZero n] {a : Int} {q : Nat}
    (h : a.emod n = (q : Int)) : (intToFinP n a).val = q := by
  have : ((intToFinP n a).val : Int) = (q : Int) := by
    rw [intToFinP_val_int, h]
  exact_mod_cast this

/-- `intToFinP` is a retraction of the `Fin`-value cast. -/
theorem intToFinP_natCast (n : Nat) [NeZero n] (v : Fin n) :
    intToFinP n (v.val : Int) = v := by
  apply Fin.ext
  apply intToFinP_val_eq_of_emod
  exact Int.emod_eq_of_lt (Int.natCast_nonneg v.val) (by exact_mod_cast v.isLt)

/-! ### Lift and reduction -/

/-- Canonical section `QC P → H`: coordinate inclusion of the box. -/
def liftC (g : QC P) : H :=
  ⟨(g.x.val : Int), (g.y.val : Int), (g.t.val : Int)⟩

@[simp] theorem liftC_i (g : QC P) : (liftC g).i = (g.x.val : Int) := rfl
@[simp] theorem liftC_j (g : QC P) : (liftC g).j = (g.y.val : Int) := rfl
@[simp] theorem liftC_k (g : QC P) : (liftC g).k = (g.t.val : Int) := rfl

/-- First HNF carry: copies of row₁ `(e11, e12, t1)` to strip. -/
def carry1 (P : Shape) (e : H) : Int := e.i / (P.e11 : Int)

/-- The y-coordinate after stripping `carry1` copies of row₁. -/
def yShift (P : Shape) (e : H) : Int :=
  e.j - carry1 P e * (P.e12 : Int)

/-- Second HNF carry: copies of row₂ `(0, e22, t2)` to strip. -/
def carry2 (P : Shape) (e : H) : Int := yShift P e / (P.e22 : Int)

/-- Canonical (HNF-box) representative of the left coset `N·e`.
Normality makes the central correction the character
`−carry1·t1 − carry2·t2` (spec §1: every other term vanishes mod `m`). -/
def reduceC (P : Shape) (e : H) : QC P :=
  ⟨intToFinP P.e11 e.i,
   intToFinP P.e22 (yShift P e),
   intToFinP P.m (e.k - carry1 P e * (P.t1 : Int) - carry2 P e * (P.t2 : Int))⟩

@[simp] theorem reduceC_x (P : Shape) (e : H) :
    (reduceC P e).x = intToFinP P.e11 e.i := rfl
@[simp] theorem reduceC_y (P : Shape) (e : H) :
    (reduceC P e).y = intToFinP P.e22 (yShift P e) := rfl
@[simp] theorem reduceC_t (P : Shape) (e : H) :
    (reduceC P e).t
      = intToFinP P.m
          (e.k - carry1 P e * (P.t1 : Int) - carry2 P e * (P.t2 : Int)) := rfl

/-! ### Group structure (multiplication via the reduce/lift bridge) -/

instance : One (QC P) := ⟨⟨⟨0, P.pos11⟩, ⟨0, P.pos22⟩, ⟨0, P.posm⟩⟩⟩

@[simp] theorem one_x : (1 : QC P).x = ⟨0, P.pos11⟩ := rfl
@[simp] theorem one_y : (1 : QC P).y = ⟨0, P.pos22⟩ := rfl
@[simp] theorem one_t : (1 : QC P).t = ⟨0, P.posm⟩ := rfl

instance : Mul (QC P) := ⟨fun g h => reduceC P (liftC g * liftC h)⟩

theorem mul_def (g h : QC P) : g * h = reduceC P (liftC g * liftC h) := rfl

/-- `liftC` sends the identity of `QC P` to the identity of `H`. -/
theorem liftC_one : liftC (1 : QC P) = (1 : H) := rfl

/-! ### The section law and the unit laws -/

/-- On a box element, the first carry vanishes. -/
theorem carry1_liftC (g : QC P) : carry1 P (liftC g) = 0 := by
  show ((g.x.val : Int)) / (P.e11 : Int) = 0
  exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
    (by exact_mod_cast g.x.isLt)

/-- On a box element, the shifted y-coordinate is the y-coordinate. -/
theorem yShift_liftC (g : QC P) : yShift P (liftC g) = (g.y.val : Int) := by
  unfold yShift
  rw [carry1_liftC, Int.zero_mul, Int.sub_zero, liftC_j]

/-- On a box element, the second carry vanishes. -/
theorem carry2_liftC (g : QC P) : carry2 P (liftC g) = 0 := by
  unfold carry2
  rw [yShift_liftC]
  exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
    (by exact_mod_cast g.y.isLt)

/-- **`reduceC` is a retraction of `liftC`**: the box element is its own
canonical representative. -/
theorem reduceC_liftC (g : QC P) : reduceC P (liftC g) = g := by
  refine QC.ext ?_ ?_ ?_
  · -- x-coordinate
    rw [reduceC_x, liftC_i]
    exact intToFinP_natCast P.e11 g.x
  · -- y-coordinate
    rw [reduceC_y, yShift_liftC]
    exact intToFinP_natCast P.e22 g.y
  · -- t-coordinate
    rw [reduceC_t, carry1_liftC, carry2_liftC, Int.zero_mul, Int.zero_mul,
        Int.sub_zero, Int.sub_zero, liftC_k]
    exact intToFinP_natCast P.m g.t

/-- Left unit law. -/
theorem one_mul' (g : QC P) : 1 * g = g := by
  rw [mul_def, liftC_one, H.one_mul', reduceC_liftC]

/-- Right unit law. -/
theorem mul_one' (g : QC P) : g * 1 = g := by
  rw [mul_def, liftC_one, H.mul_one', reduceC_liftC]

/-! ### Distinguished elements -/

/-- The image of `a`. -/
def aC (P : Shape) : QC P := reduceC P H.A
/-- The image of `c`. -/
def cC (P : Shape) : QC P := reduceC P H.C
/-- The image of the central `z`. -/
def zC (P : Shape) : QC P := reduceC P H.Z

/-! ## Milestone 2 — the coset bridge and the group laws

Per the G1-approved chain (consults `20260611-p1-qc-spec-g1-*` and
`20260611-targets-m3-m5-g1-*`): the census membership predicate
`memN`, its closure under multiplication and conjugation, the
explicit coset witness `e = w · liftC (reduceC e)`, invariance of
`reduceC` under left `N`-translation (box-rep uniqueness per coset),
the homomorphism property `reduceC_mul`, and the remaining group laws
transported from `H`.  Every bilinear identity is isolated in a
linear lemma over plain `Int` variables (products enter only as
instantiations), so `omega` never sees a product. -/

/-! ### Arithmetic helpers -/

/-- If `m ∣ e` then `m ∣ a * e`. -/
theorem dvd_mul_left' {m e : Int} (h : m ∣ e) (a : Int) : m ∣ a * e := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨a * c, by rw [Int.mul_left_comm]⟩

/-- If `m ∣ e` then `m ∣ e * b`. -/
theorem dvd_mul_right' {m e : Int} (h : m ∣ e) (b : Int) : m ∣ e * b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c * b, by rw [Int.mul_assoc]⟩

/-- `x − x emod n` is the stripped multiple `x/n * n`. -/
theorem sub_emod_eq' (x n : Int) : x - x.emod n = x / n * n := by
  have h : x / n * n + x.emod n = x := by
    have := Int.mul_ediv_add_emod x n
    rw [Int.mul_comm] at this
    exact this
  calc x - x.emod n = (x / n * n + x.emod n) - x.emod n := by rw [h]
    _ = x / n * n := Int.add_sub_cancel _ _

/-- Adding `a * n` does not change `intToFinP n`. -/
theorem intToFinP_add_mul' (n : Nat) [NeZero n] (a X : Int) :
    intToFinP n (a * (n : Int) + X) = intToFinP n X := by
  apply Fin.ext
  rw [intToFinP_val, intToFinP_val]
  congr 1
  rw [Int.add_comm, Int.mul_comm a (n : Int)]
  exact Int.add_mul_emod_self_left X (n : Int) a

/-- Adding `a * n` shifts the Euclidean quotient by `a`. -/
theorem ediv_add_mul' {n : Int} (hn : n ≠ 0) (a X : Int) :
    (a * n + X) / n = a + X / n := by
  rw [Int.add_comm, Int.add_mul_ediv_right X a hn]
  exact Int.add_comm _ _

/-- `intToFinP` is constant on residue classes. -/
theorem intToFinP_eq_of_dvd_sub (n : Nat) [NeZero n] {A B : Int}
    (h : (n : Int) ∣ (A - B)) : intToFinP n A = intToFinP n B := by
  obtain ⟨c, hc⟩ := h
  have hA : A = c * (n : Int) + B := by
    rw [Int.mul_comm c (n : Int), ← hc]; omega
  rw [hA]
  exact intToFinP_add_mul' n c B

/-- The normality divisibilities, cast to `Int`. -/
theorem dvdI_e11 (P : Shape) : (P.m : Int) ∣ (P.e11 : Int) :=
  Int.natCast_dvd_natCast.mpr P.dvd11
theorem dvdI_e12 (P : Shape) : (P.m : Int) ∣ (P.e12 : Int) :=
  Int.natCast_dvd_natCast.mpr P.dvd12
theorem dvdI_e22 (P : Shape) : (P.m : Int) ∣ (P.e22 : Int) :=
  Int.natCast_dvd_natCast.mpr P.dvd22

theorem ne11I (P : Shape) : (P.e11 : Int) ≠ 0 := by
  have : P.e11 ≠ 0 := NeZero.ne _
  exact_mod_cast this
theorem ne22I (P : Shape) : (P.e22 : Int) ≠ 0 := by
  have : P.e22 ≠ 0 := NeZero.ne _
  exact_mod_cast this

/-! ### Linear micro-lemmas (plain `Int` variables; products enter
only as instantiations, so `omega` stays linear) -/

private theorem lin_swap (A B C D : Int) :
    (A + B) + (C + D) = (A + C) + (B + D) := by omega

private theorem lin_split3 (vk wk VW A1 A2 B1 B2 : Int) :
    vk + wk + VW - ((A1 + A2) + (B1 + B2))
      = (vk - (A1 + B1)) + (wk - (A2 + B2)) + VW := by omega

private theorem lin_conj (nk T1 T2 GN NG : Int) :
    nk + GN - NG - (T1 + T2) = (nk - (T1 + T2)) + GN - NG := by omega

private theorem lin_yshift (A B ej C : Int) :
    (A + B) + ej - (A + C) = B + (ej - C) := by omega

private theorem lin_tshift (nk ek NE A1 C1 B1 C2 : Int) :
    nk + ek + NE - (A1 + C1) - (B1 + C2) - (ek - C1 - C2)
      = (nk - (A1 + B1)) + NE := by omega

private theorem lin_kwit (ek rk W C1 C2 : Int) :
    ek - rk - W - (C1 + C2) = (ek - C1 - C2 - rk) - W := by omega

private theorem lin_jsplit (ej Y R : Int) :
    ej - R = (ej - Y) + (Y - R) := by omega

private theorem lin_subsub (a b : Int) : a - (a - b) = b := by omega

/-! ### The census lattice membership -/

/-- Membership in `N(e11,e12,e22; m; t1,t2)`: the closed (character)
form, valid by normality.  Witnesses `a, b` are the row coordinates. -/
def memN (P : Shape) (v : H) : Prop :=
  ∃ a b : Int,
    v.i = a * (P.e11 : Int) ∧
    v.j = a * (P.e12 : Int) + b * (P.e22 : Int) ∧
    (P.m : Int) ∣ (v.k - (a * (P.t1 : Int) + b * (P.t2 : Int)))

/-- `memN` is closed under multiplication (witnesses add; the cocycle
cross term `v.i * w.j` is divisible by `m` through `m ∣ e11`). -/
theorem memN_mul {P : Shape} {v w : H} (hv : memN P v) (hw : memN P w) :
    memN P (v * w) := by
  obtain ⟨a₁, b₁, hi₁, hj₁, hk₁⟩ := hv
  obtain ⟨a₂, b₂, hi₂, hj₂, hk₂⟩ := hw
  refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_, ?_⟩
  · rw [H.mul_i, hi₁, hi₂]
    exact (Int.add_mul a₁ a₂ _).symm
  · rw [H.mul_j, hj₁, hj₂, Int.add_mul, Int.add_mul]
    exact lin_swap _ _ _ _
  · rw [H.mul_k, Int.add_mul, Int.add_mul]
    rw [lin_split3 v.k w.k (v.i * w.j) (a₁ * (P.t1 : Int)) (a₂ * (P.t1 : Int))
      (b₁ * (P.t2 : Int)) (b₂ * (P.t2 : Int))]
    refine Int.dvd_add (Int.dvd_add hk₁ hk₂) ?_
    rw [hi₁]
    exact dvd_mul_right' (dvd_mul_left' (dvdI_e11 P) a₁) w.j

/-! ### Conjugation fixes the plane and shifts `k` bilinearly -/

theorem conj_i (g n : H) : (g * n * g⁻¹).i = n.i := by
  show g.i + n.i + -g.i = n.i
  omega

theorem conj_j (g n : H) : (g * n * g⁻¹).j = n.j := by
  show g.j + n.j + -g.j = n.j
  omega

theorem conj_k (g n : H) :
    (g * n * g⁻¹).k = n.k + g.i * n.j - n.i * g.j := by
  show (g.k + n.k + g.i * n.j) + (-g.k + g.i * g.j)
      + (g.i + n.i) * -g.j = n.k + g.i * n.j - n.i * g.j
  rw [Int.mul_neg, Int.add_mul]
  generalize g.i * n.j = p
  generalize g.i * g.j = q
  generalize n.i * g.j = r
  omega

/-- `memN` is stable under conjugation — H-normality, consuming all
three divisibilities. -/
theorem memN_conj {P : Shape} {n : H} (hn : memN P n) (g : H) :
    memN P (g * n * g⁻¹) := by
  obtain ⟨a, b, hi, hj, hk⟩ := hn
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [conj_i, hi]
  · rw [conj_j, hj]
  · rw [conj_k]
    rw [lin_conj n.k (a * (P.t1 : Int)) (b * (P.t2 : Int))
      (g.i * n.j) (n.i * g.j)]
    refine Int.dvd_sub (Int.dvd_add hk ?_) ?_
    · rw [hj, Int.mul_add]
      refine Int.dvd_add ?_ ?_
      · exact dvd_mul_left' (dvd_mul_left' (dvdI_e12 P) a) g.i
      · exact dvd_mul_left' (dvd_mul_left' (dvdI_e22 P) b) g.i
    · rw [hi]
      exact dvd_mul_right' (dvd_mul_left' (dvdI_e11 P) a) g.j

/-! ### The coset witness: `e = w · liftC (reduceC e)` -/

/-- The element of `N` connecting `e` to its canonical representative:
`cosetWitness P e * liftC (reduceC P e) = e`. -/
def cosetWitness (P : Shape) (e : H) : H :=
  ⟨e.i - (liftC (reduceC P e)).i,
   e.j - (liftC (reduceC P e)).j,
   e.k - (liftC (reduceC P e)).k
     - (e.i - (liftC (reduceC P e)).i) * (liftC (reduceC P e)).j⟩

theorem cosetWitness_mul (P : Shape) (e : H) :
    cosetWitness P e * liftC (reduceC P e) = e := by
  ext
  · show (e.i - (liftC (reduceC P e)).i) + (liftC (reduceC P e)).i = e.i
    omega
  · show (e.j - (liftC (reduceC P e)).j) + (liftC (reduceC P e)).j = e.j
    omega
  · show (e.k - (liftC (reduceC P e)).k
        - (e.i - (liftC (reduceC P e)).i) * (liftC (reduceC P e)).j)
      + (liftC (reduceC P e)).k
      + (e.i - (liftC (reduceC P e)).i) * (liftC (reduceC P e)).j = e.k
    generalize (e.i - (liftC (reduceC P e)).i) * (liftC (reduceC P e)).j = W
    omega

theorem memN_cosetWitness (P : Shape) (e : H) : memN P (cosetWitness P e) := by
  -- the stripped i-component is the carry multiple
  have hI : e.i - (liftC (reduceC P e)).i = carry1 P e * (P.e11 : Int) := by
    rw [liftC_i, reduceC_x, intToFinP_val_int]
    exact sub_emod_eq' e.i (P.e11 : Int)
  refine ⟨carry1 P e, carry2 P e, hI, ?_, ?_⟩
  · -- j-component
    show e.j - (liftC (reduceC P e)).j
        = carry1 P e * (P.e12 : Int) + carry2 P e * (P.e22 : Int)
    rw [liftC_j, reduceC_y, intToFinP_val_int]
    rw [lin_jsplit e.j (yShift P e) ((yShift P e).emod (P.e22 : Int))]
    congr 1
    · exact lin_subsub e.j (carry1 P e * (P.e12 : Int))
    · exact sub_emod_eq' (yShift P e) (P.e22 : Int)
  · -- k-component
    show (P.m : Int) ∣ (e.k - (liftC (reduceC P e)).k
        - (e.i - (liftC (reduceC P e)).i) * (liftC (reduceC P e)).j
        - (carry1 P e * (P.t1 : Int) + carry2 P e * (P.t2 : Int)))
    rw [lin_kwit e.k ((liftC (reduceC P e)).k)
      ((e.i - (liftC (reduceC P e)).i) * (liftC (reduceC P e)).j)
      (carry1 P e * (P.t1 : Int)) (carry2 P e * (P.t2 : Int))]
    refine Int.dvd_sub ?_ ?_
    · -- the stripped central part: targ − targ.emod m
      rw [liftC_k, reduceC_t, intToFinP_val_int, sub_emod_eq']
      exact Int.dvd_mul_left _ _
    · -- the bilinear correction: (carry1·e11)·r.j
      rw [hI]
      exact dvd_mul_right' (dvd_mul_left' (dvdI_e11 P) (carry1 P e)) _

/-! ### `reduceC` is constant on left `N`-cosets -/

/-- Box-representative uniqueness per coset: left-translating by an
element of `N` does not change the canonical representative. -/
theorem reduceC_left_coset (P : Shape) {n : H} (hn : memN P n) (e : H) :
    reduceC P (n * e) = reduceC P e := by
  obtain ⟨a, b, hi, hj, hk⟩ := hn
  have hc1 : carry1 P (n * e) = a + carry1 P e := by
    show (n * e).i / (P.e11 : Int) = a + e.i / (P.e11 : Int)
    rw [H.mul_i, hi]
    exact ediv_add_mul' (ne11I P) a e.i
  have hyS : yShift P (n * e) = b * (P.e22 : Int) + yShift P e := by
    show (n * e).j - carry1 P (n * e) * (P.e12 : Int)
        = b * (P.e22 : Int) + yShift P e
    rw [H.mul_j, hj, hc1, Int.add_mul]
    exact lin_yshift (a * (P.e12 : Int)) (b * (P.e22 : Int)) e.j
      (carry1 P e * (P.e12 : Int))
  have hc2 : carry2 P (n * e) = b + carry2 P e := by
    show yShift P (n * e) / (P.e22 : Int) = b + yShift P e / (P.e22 : Int)
    rw [hyS]
    exact ediv_add_mul' (ne22I P) b (yShift P e)
  refine QC.ext ?_ ?_ ?_
  · show intToFinP P.e11 (n * e).i = intToFinP P.e11 e.i
    rw [H.mul_i, hi]
    exact intToFinP_add_mul' P.e11 a e.i
  · show intToFinP P.e22 (yShift P (n * e)) = intToFinP P.e22 (yShift P e)
    rw [hyS]
    exact intToFinP_add_mul' P.e22 b (yShift P e)
  · show intToFinP P.m
        ((n * e).k - carry1 P (n * e) * (P.t1 : Int)
          - carry2 P (n * e) * (P.t2 : Int))
      = intToFinP P.m
        (e.k - carry1 P e * (P.t1 : Int) - carry2 P e * (P.t2 : Int))
    rw [H.mul_k, hc1, hc2, Int.add_mul, Int.add_mul]
    apply intToFinP_eq_of_dvd_sub
    rw [lin_tshift n.k e.k (n.i * e.j) (a * (P.t1 : Int))
      (carry1 P e * (P.t1 : Int)) (b * (P.t2 : Int))
      (carry2 P e * (P.t2 : Int))]
    refine Int.dvd_add hk ?_
    rw [hi]
    exact dvd_mul_right' (dvd_mul_left' (dvdI_e11 P) a) e.j

/-! ### The homomorphism property -/

/-- The conjugation regrouping in `H`:
`(n₁·r) · (n₂·s) = (n₁ · (r·n₂·r⁻¹)) · (r·s)`. -/
theorem H_regroup (n₁ r n₂ s : H) :
    (n₁ * r) * (n₂ * s) = (n₁ * (r * n₂ * r⁻¹)) * (r * s) := by
  have hc : (r * n₂ * r⁻¹) * r = r * n₂ := by
    rw [H.mul_assoc' (r * n₂) r⁻¹ r, H.inv_mul_self', H.mul_one']
  calc (n₁ * r) * (n₂ * s)
      = n₁ * (r * (n₂ * s)) := H.mul_assoc' _ _ _
    _ = n₁ * ((r * n₂) * s) := by rw [H.mul_assoc' r n₂ s]
    _ = n₁ * (((r * n₂ * r⁻¹) * r) * s) := by rw [hc]
    _ = n₁ * ((r * n₂ * r⁻¹) * (r * s)) := by
        rw [H.mul_assoc' (r * n₂ * r⁻¹) r s]
    _ = (n₁ * (r * n₂ * r⁻¹)) * (r * s) := (H.mul_assoc' _ _ _).symm

/-- **`reduceC` is multiplicative.**  The two coset witnesses regroup
into a single left `N`-translation of `g·h`, which `reduceC` ignores. -/
theorem reduceC_mul (P : Shape) (g h : H) :
    reduceC P (g * h) = reduceC P g * reduceC P h := by
  have key : g * h
      = (cosetWitness P g
          * (liftC (reduceC P g) * cosetWitness P h * (liftC (reduceC P g))⁻¹))
        * (liftC (reduceC P g) * liftC (reduceC P h)) := by
    calc g * h
        = (cosetWitness P g * liftC (reduceC P g))
          * (cosetWitness P h * liftC (reduceC P h)) := by
          rw [cosetWitness_mul P g, cosetWitness_mul P h]
      _ = _ := H_regroup _ _ _ _
  have hN : memN P (cosetWitness P g
      * (liftC (reduceC P g) * cosetWitness P h * (liftC (reduceC P g))⁻¹)) :=
    memN_mul (memN_cosetWitness P g)
      (memN_conj (memN_cosetWitness P h) (liftC (reduceC P g)))
  rw [key,
    reduceC_left_coset P hN (liftC (reduceC P g) * liftC (reduceC P h)),
    mul_def]

/-! ### Remaining group laws (transported from `H`) -/

theorem reduceC_one (P : Shape) : reduceC P (1 : H) = 1 := by
  have hc1 : carry1 P (1 : H) = 0 := by
    show (1 : H).i / (P.e11 : Int) = 0
    rw [H.one_i]
    exact Int.zero_ediv _
  have hy : yShift P (1 : H) = 0 := by
    show (1 : H).j - carry1 P (1 : H) * (P.e12 : Int) = 0
    rw [H.one_j, hc1, Int.zero_mul, Int.sub_zero]
  have hc2 : carry2 P (1 : H) = 0 := by
    show yShift P (1 : H) / (P.e22 : Int) = 0
    rw [hy]
    exact Int.zero_ediv _
  have h11 : (0 : Int).emod (P.e11 : Int) = 0 := Int.zero_emod _
  have h22 : (0 : Int).emod (P.e22 : Int) = 0 := Int.zero_emod _
  have hmm : (0 : Int).emod (P.m : Int) = 0 := Int.zero_emod _
  refine QC.ext ?_ ?_ ?_
  · show intToFinP P.e11 (1 : H).i = (1 : QC P).x
    rw [H.one_i, one_x]
    apply Fin.ext
    rw [intToFinP_val, h11]
    rfl
  · show intToFinP P.e22 (yShift P (1 : H)) = (1 : QC P).y
    rw [hy, one_y]
    apply Fin.ext
    rw [intToFinP_val, h22]
    rfl
  · show intToFinP P.m
        ((1 : H).k - carry1 P (1 : H) * (P.t1 : Int)
          - carry2 P (1 : H) * (P.t2 : Int))
      = (1 : QC P).t
    rw [H.one_k, hc1, hc2, Int.zero_mul, Int.zero_mul, Int.sub_zero,
      Int.sub_zero, one_t]
    apply Fin.ext
    rw [intToFinP_val, hmm]
    rfl

/-- Associativity, by the reduce/lift bridge (QAlgebra shape). -/
theorem mul_assoc' (g h k : QC P) : g * h * k = g * (h * k) := by
  calc g * h * k
      = (reduceC P (liftC g) * reduceC P (liftC h)) * reduceC P (liftC k) := by
        rw [reduceC_liftC, reduceC_liftC, reduceC_liftC]
    _ = reduceC P ((liftC g * liftC h) * liftC k) := by
        rw [← reduceC_mul P (liftC g) (liftC h),
          ← reduceC_mul P (liftC g * liftC h) (liftC k)]
    _ = reduceC P (liftC g * (liftC h * liftC k)) := by rw [H.mul_assoc']
    _ = reduceC P (liftC g) * (reduceC P (liftC h) * reduceC P (liftC k)) := by
        rw [← reduceC_mul P (liftC h) (liftC k),
          ← reduceC_mul P (liftC g) (liftC h * liftC k)]
    _ = g * (h * k) := by rw [reduceC_liftC, reduceC_liftC, reduceC_liftC]

/-- The inverse: reduce the `H`-inverse of the lift. -/
def invC (g : QC P) : QC P := reduceC P (liftC g)⁻¹

theorem mul_invC (g : QC P) : g * invC g = 1 := by
  show g * reduceC P (liftC g)⁻¹ = 1
  have key : reduceC P (liftC g) * reduceC P ((liftC g)⁻¹) = 1 := by
    rw [← reduceC_mul, H.mul_inv_self', reduceC_one]
  rwa [reduceC_liftC] at key

theorem invC_mul (g : QC P) : invC g * g = 1 := by
  show reduceC P (liftC g)⁻¹ * g = 1
  have key : reduceC P ((liftC g)⁻¹) * reduceC P (liftC g) = 1 := by
    rw [← reduceC_mul, H.inv_mul_self', reduceC_one]
  rwa [reduceC_liftC] at key

/-- Left cancellation. -/
theorem left_cancel (g x y : QC P) (h : g * x = g * y) : x = y := by
  calc x = 1 * x := (one_mul' x).symm
    _ = (invC g * g) * x := by rw [invC_mul]
    _ = invC g * (g * x) := mul_assoc' _ _ _
    _ = invC g * (g * y) := by rw [h]
    _ = (invC g * g) * y := (mul_assoc' _ _ _).symm
    _ = 1 * y := by rw [invC_mul]
    _ = y := one_mul' y

/-! ## The inverse layer (P3 prerequisites, G1 consult
`20260611-p3-red17-g1-*`): `memN_inv`, invariance of `reduceC` under
RIGHT `N`-translation, and `reduceC_inv`.  The two `H` helpers are
re-proved locally (Heisenberg.lean stays frozen). -/

/-- Local `H` helper: double inverse. -/
theorem H_inv_inv (x : H) : x⁻¹⁻¹ = x := by
  ext
  · show -(-x.i) = x.i
    omega
  · show -(-x.j) = x.j
    omega
  · show -(-x.k + x.i * x.j) + -x.i * -x.j = x.k
    rw [Int.neg_mul_neg]
    generalize x.i * x.j = p
    omega

/-- Local `H` helper: inverse of a product, reversed. -/
theorem H_inv_mul_rev (x y : H) : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  ext
  · show -(x.i + y.i) = -y.i + -x.i
    omega
  · show -(x.j + y.j) = -y.j + -x.j
    omega
  · show -(x.k + y.k + x.i * y.j) + (x.i + y.i) * (x.j + y.j)
        = (-y.k + y.i * y.j) + (-x.k + x.i * x.j) + -y.i * -x.j
    rw [Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add]
    generalize x.i * y.j = p
    generalize x.i * x.j = q
    generalize y.i * x.j = r
    generalize y.i * y.j = s
    omega

private theorem lin_inv (vk W A B : Int) :
    -vk + W - (-A + -B) = -(vk - (A + B)) + W := by omega

/-- `memN` is closed under inverse (witnesses negate; the bilinear
term `v.i * v.j` is divisible by `m` through `m ∣ e11`). -/
theorem memN_inv {P : Shape} {v : H} (hv : memN P v) : memN P v⁻¹ := by
  obtain ⟨a, b, hi, hj, hk⟩ := hv
  refine ⟨-a, -b, ?_, ?_, ?_⟩
  · show -v.i = -a * (P.e11 : Int)
    rw [hi, Int.neg_mul]
  · show -v.j = -a * (P.e12 : Int) + -b * (P.e22 : Int)
    rw [hj, Int.neg_mul, Int.neg_mul]
    generalize a * (P.e12 : Int) = A
    generalize b * (P.e22 : Int) = B
    omega
  · show (P.m : Int) ∣ (-v.k + v.i * v.j
        - (-a * (P.t1 : Int) + -b * (P.t2 : Int)))
    rw [Int.neg_mul, Int.neg_mul,
      lin_inv v.k (v.i * v.j) (a * (P.t1 : Int)) (b * (P.t2 : Int))]
    refine Int.dvd_add (Int.dvd_neg.mpr hk) ?_
    rw [hi]
    exact dvd_mul_right' (dvd_mul_left' (dvdI_e11 P) a) v.j

/-- `reduceC` is also constant under RIGHT `N`-translation
(`e·n = (e·n·e⁻¹)·e` plus conjugation stability). -/
theorem reduceC_right_coset (P : Shape) {n : H} (hn : memN P n) (e : H) :
    reduceC P (e * n) = reduceC P e := by
  have key : e * n = (e * n * e⁻¹) * e := by
    rw [H.mul_assoc' (e * n) e⁻¹ e, H.inv_mul_self', H.mul_one']
  rw [key, reduceC_left_coset P (memN_conj hn e) e]

/-- `reduceC` intertwines the inverses: the canonical representative
of `x⁻¹` is the quotient inverse of the canonical representative. -/
theorem reduceC_inv (P : Shape) (x : H) :
    reduceC P x⁻¹ = invC (reduceC P x) := by
  show reduceC P x⁻¹ = reduceC P (liftC (reduceC P x))⁻¹
  have h1 : liftC (reduceC P x) = (cosetWitness P x)⁻¹ * x := by
    calc liftC (reduceC P x)
        = 1 * liftC (reduceC P x) := (H.one_mul' _).symm
      _ = ((cosetWitness P x)⁻¹ * cosetWitness P x) * liftC (reduceC P x) := by
          rw [H.inv_mul_self']
      _ = (cosetWitness P x)⁻¹ * (cosetWitness P x * liftC (reduceC P x)) :=
          H.mul_assoc' _ _ _
      _ = (cosetWitness P x)⁻¹ * x := by rw [cosetWitness_mul]
  rw [h1, H_inv_mul_rev, H_inv_inv]
  exact (reduceC_right_coset P (memN_cosetWitness P x) x⁻¹).symm

end QC

end Census
