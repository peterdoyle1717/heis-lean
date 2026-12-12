/-
# Census.XBFamilies — the X and B families as census quotients

Codex-architected (`20260614-xb-constructors-arch-*`, session 019ec45c;
constructors scratch-verified). Peter wants the X and B families DEFINED
as actual census quotients and the classification proved ABOUT them.

We define the canonical (square / diagonal shape parameter) members —
which include **Holt** `X(3,1)` and **Bouwer** `B(3,0,1)` and the whole
modulus-twist tower — as explicit `Shape`s, in Hermite normal form:

- `XShape c i` : rhombic `⟨(c,0,−i),(0,c,i),(0,0,c)⟩`, HNF
  `e11=c, e12=0, e22=c, m=c, t1=−i, t2=i`.  |G| = c³.
- `BShape c τ i` : rectangular `⟨(c,c,τ),(c,−c,i),(0,0,c)⟩`, HNF
  `e11=c, e12=c, e22=2c, m=c, t1=τ, t2=τ−i`.  |G| = 2c³.

Results:
- `isXB_XShape` : X is ALWAYS `a↔c`-symmetric (σ-stable).
- `isXB_BShape` (hyp `c ∣ 2τ`) : B is `a↔c`-symmetric.
- `noTwist_XShape_iff` / `noTwist_BShape_iff` : `a↔A`-symmetric ⟺ `c ∣ 2i`.
- `subholo_of_m` : **Result 1** — m=3 or m≥5 ⟹ subholo (one statement;
  inherits the `subholo_m3` red certs).
- `XShape_classify` / `BShape_classify` : **Result 2** — for m=3 or m≥5,
  arc-transitive when `c ∣ 2i`, half-arc when not; the half-arc ones are
  exactly the twisted (`c ∤ 2i`) ones.
- `holt_halfTransitive`, `bouwer_halfTransitive` : the named instances.

The fully general rhombus shape parameter `(r,s)` (HNF needs Bézout) is a
later extension; the abstract `IsXB` trichotomy (Census.XBClassify) is
the general σ-stable statement these instantiate.
-/

import Census.XBClassify
import Census.SubholoM3
import Census.Subholo

namespace Census

open Heisenberg

namespace QC

/-- The reduced coordinate `intToFinP n a` is congruent to `a` mod `n`:
`n ∣ (intToFinP n a).val − a`. The bridge from a reduced Nat twist coord
back to the unreduced Int parameter. -/
theorem intToFinP_dvd_sub (n : Nat) [NeZero n] (a : Int) :
    (n : Int) ∣ ((intToFinP n a).val : Int) - a := by
  rw [intToFinP_val_int]
  exact Int.dvd_emod_sub_self

/-- If `c ∣ (t − x)` and `c ∣ 2x` then `c ∣ 2t`. -/
private theorem dvd_two_mul_of_bridge {c t x : Int} (hb : c ∣ (t - x))
    (h2x : c ∣ 2 * x) : c ∣ 2 * t := by
  have h1 : c ∣ 2 * (t - x) := dvd_mul_left' hb 2
  have heq : 2 * (t - x) + 2 * x = 2 * t := by omega
  have h2 := Int.dvd_add h1 h2x
  rwa [heq] at h2

/-- If `c ∣ (t − x)` and `c ∣ 2t` then `c ∣ 2x`. -/
private theorem dvd_two_mul_of_bridge' {c t x : Int} (hb : c ∣ (t - x))
    (h2t : c ∣ 2 * t) : c ∣ 2 * x := by
  have h1 : c ∣ 2 * (t - x) := dvd_mul_left' hb 2
  have heq : 2 * t - 2 * (t - x) = 2 * x := by omega
  have h2 := Int.dvd_sub h2t h1
  rwa [heq] at h2

/-! ### The X family (rhombic, square shape) -/

/-- `XShape c i` — the rhombic census shape `⟨(c,0,−i),(0,c,i),(0,0,c)⟩`
in HNF. The X family member with modulus `c` and twist `i`. -/
def XShape (c i : Nat) (hc : 0 < c) : Shape :=
  haveI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  { e11 := c, e12 := 0, e22 := c, m := c,
    t1 := (intToFinP c (-(i : Int))).val,
    t2 := (intToFinP c (i : Int)).val,
    pos11 := hc, pos22 := hc, posm := hc,
    e12_lt := hc,
    t1_lt := (intToFinP c (-(i : Int))).isLt,
    t2_lt := (intToFinP c (i : Int)).isLt,
    dvd11 := Nat.dvd_refl c, dvd12 := Nat.dvd_zero c, dvd22 := Nat.dvd_refl c }

@[simp] theorem XShape_m (c i : Nat) (hc : 0 < c) : (XShape c i hc).m = c := rfl
@[simp] theorem XShape_e11 (c i : Nat) (hc : 0 < c) : (XShape c i hc).e11 = c := rfl
@[simp] theorem XShape_e12 (c i : Nat) (hc : 0 < c) : (XShape c i hc).e12 = 0 := rfl
@[simp] theorem XShape_e22 (c i : Nat) (hc : 0 < c) : (XShape c i hc).e22 = c := rfl

/-- **X is always `a↔c`-symmetric.** The swap fixes the rhombic lattice
(it permutes the orbit `{u, σu}`). -/
theorem isXB_XShape (c i : Nat) (hc : 0 < c) : IsXB (XShape c i hc) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c (-(i : Int))
  have hb2 := intToFinP_dvd_sub c (i : Int)
  have hsum : (c : Int) ∣
      (((intToFinP c (-(i : Int))).val : Int) + ((intToFinP c (i : Int)).val : Int)) := by
    have h := Int.dvd_add hb1 hb2
    have heq : (((intToFinP c (-(i : Int))).val : Int) - (-(i : Int)))
          + (((intToFinP c (i : Int)).val : Int) - (i : Int))
        = ((intToFinP c (-(i : Int))).val : Int) + ((intToFinP c (i : Int)).val : Int) := by omega
    rwa [heq] at h
  rw [isXB_iff_rows]
  refine ⟨⟨0, 1, by simp [XShape, row1H, frameH], by simp [XShape, row1H, frameH], ?_⟩,
    ⟨1, 0, by simp [XShape, row2H, frameH], by simp [XShape, row2H, frameH], ?_⟩⟩
  · show (c : Int) ∣ ((c : Int) * 0 - ((intToFinP c (-(i : Int))).val : Int)
        - (0 * ((intToFinP c (-(i : Int))).val : Int) + 1 * ((intToFinP c (i : Int)).val : Int)))
    have heq : (c : Int) * 0 - ((intToFinP c (-(i : Int))).val : Int)
          - (0 * ((intToFinP c (-(i : Int))).val : Int) + 1 * ((intToFinP c (i : Int)).val : Int))
        = -(((intToFinP c (-(i : Int))).val : Int) + ((intToFinP c (i : Int)).val : Int)) := by omega
    rw [heq]; exact Int.dvd_neg.mpr hsum
  · show (c : Int) ∣ ((0 : Int) * (c : Int) - ((intToFinP c (i : Int)).val : Int)
        - (1 * ((intToFinP c (-(i : Int))).val : Int) + 0 * ((intToFinP c (i : Int)).val : Int)))
    have heq : (0 : Int) * (c : Int) - ((intToFinP c (i : Int)).val : Int)
          - (1 * ((intToFinP c (-(i : Int))).val : Int) + 0 * ((intToFinP c (i : Int)).val : Int))
        = -(((intToFinP c (-(i : Int))).val : Int) + ((intToFinP c (i : Int)).val : Int)) := by omega
    rw [heq]; exact Int.dvd_neg.mpr hsum

/-- **X is `a↔A`-symmetric iff `c ∣ 2i`** (no twist). -/
theorem noTwist_XShape_iff (c i : Nat) (hc : 0 < c) :
    NoTwist (XShape c i hc) ↔ (c : Int) ∣ 2 * (i : Int) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c (-(i : Int))
  have hb2 := intToFinP_dvd_sub c (i : Int)
  show (c : Int) ∣ 2 * ((intToFinP c (-(i : Int))).val : Int) ∧
      (c : Int) ∣ 2 * ((intToFinP c (i : Int)).val : Int) ↔ _
  constructor
  · rintro ⟨_, h2t2⟩
    exact dvd_two_mul_of_bridge' hb2 h2t2
  · intro hi
    refine ⟨?_, dvd_two_mul_of_bridge hb2 hi⟩
    have h2 : (c : Int) ∣ 2 * (-(i : Int)) := by
      have := Int.dvd_neg.mpr hi
      simpa [Int.mul_neg] using this
    exact dvd_two_mul_of_bridge hb1 h2

/-! ### The B family (rectangular, diagonal shape) -/

/-- `BShape c τ i` — the rectangular census shape
`⟨(c,c,τ),(c,−c,i),(0,0,c)⟩` in HNF. The B family member with modulus
`c`, symmetric twist `τ`, antisymmetric twist `i`. -/
def BShape (c τ i : Nat) (hc : 0 < c) : Shape :=
  haveI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  { e11 := c, e12 := c, e22 := 2 * c, m := c,
    t1 := (intToFinP c (τ : Int)).val,
    t2 := (intToFinP c ((τ : Int) - (i : Int))).val,
    pos11 := hc, pos22 := by omega, posm := hc,
    e12_lt := by omega,
    t1_lt := (intToFinP c (τ : Int)).isLt,
    t2_lt := (intToFinP c ((τ : Int) - (i : Int))).isLt,
    dvd11 := Nat.dvd_refl c, dvd12 := Nat.dvd_refl c,
    dvd22 := ⟨2, by omega⟩ }

@[simp] theorem BShape_m (c τ i : Nat) (hc : 0 < c) : (BShape c τ i hc).m = c := rfl
@[simp] theorem BShape_e11 (c τ i : Nat) (hc : 0 < c) : (BShape c τ i hc).e11 = c := rfl
@[simp] theorem BShape_e12 (c τ i : Nat) (hc : 0 < c) : (BShape c τ i hc).e12 = c := rfl
@[simp] theorem BShape_e22 (c τ i : Nat) (hc : 0 < c) : (BShape c τ i hc).e22 = 2 * c := rfl

/-- **B is `a↔c`-symmetric when `c ∣ 2τ`.** (The σ-stability constraint
on the symmetric twist; for odd `c` this forces `τ ≡ 0`.) -/
theorem isXB_BShape (c τ i : Nat) (hc : 0 < c)
    (hτ : (c : Int) ∣ 2 * (τ : Int)) : IsXB (BShape c τ i hc) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c (τ : Int)
  have h2t1 : (c : Int) ∣ 2 * ((intToFinP c (τ : Int)).val : Int) :=
    dvd_two_mul_of_bridge hb1 hτ
  have hcc : (c : Int) ∣ (c : Int) * (c : Int) := ⟨(c : Int), rfl⟩
  rw [isXB_iff_rows]
  refine ⟨⟨1, 0, by simp [BShape, row1H, frameH], by simp [BShape, row1H, frameH], ?_⟩,
    ⟨2, -1, by simp [BShape, row2H, frameH], by simp [BShape, row2H, frameH]; omega, ?_⟩⟩
  · show (c : Int) ∣ ((c : Int) * (c : Int) - ((intToFinP c (τ : Int)).val : Int)
        - (1 * ((intToFinP c (τ : Int)).val : Int)
          + 0 * ((intToFinP c ((τ : Int) - (i : Int))).val : Int)))
    have heq : (c : Int) * (c : Int) - ((intToFinP c (τ : Int)).val : Int)
          - (1 * ((intToFinP c (τ : Int)).val : Int)
            + 0 * ((intToFinP c ((τ : Int) - (i : Int))).val : Int))
        = (c : Int) * (c : Int) - 2 * ((intToFinP c (τ : Int)).val : Int) := by
      generalize (c : Int) * (c : Int) = C; omega
    rw [heq]; exact Int.dvd_sub hcc h2t1
  · show (c : Int) ∣ ((0 : Int) * (2 * (c : Int)) - ((intToFinP c ((τ : Int) - (i : Int))).val : Int)
        - (2 * ((intToFinP c (τ : Int)).val : Int)
          + (-1) * ((intToFinP c ((τ : Int) - (i : Int))).val : Int)))
    have heq : (0 : Int) * (2 * (c : Int)) - ((intToFinP c ((τ : Int) - (i : Int))).val : Int)
          - (2 * ((intToFinP c (τ : Int)).val : Int)
            + (-1) * ((intToFinP c ((τ : Int) - (i : Int))).val : Int))
        = -(2 * ((intToFinP c (τ : Int)).val : Int)) := by omega
    rw [heq]; exact Int.dvd_neg.mpr h2t1

/-- **The converse: a↔c-symmetry of B FORCES `c ∣ 2τ`.** If `c ∤ 2τ` the
swap moves the first row out of `N`: the only `memN` witnesses for
`frameH swap row1H` are `a=1, b=0` (by cancellation against `c > 0`),
and they demand `c ∣ c² − 2t1`, i.e. `c ∣ 2τ`. -/
theorem c_dvd_two_tau_of_isXB_BShape (c τ i : Nat) (hc : 0 < c)
    (hXB : IsXB (BShape c τ i hc)) : (c : Int) ∣ 2 * (τ : Int) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hbridge := intToFinP_dvd_sub c (τ : Int)
  have hcc : (c : Int) ∣ (c : Int) * (c : Int) := ⟨(c : Int), rfl⟩
  rw [isXB_iff_rows] at hXB
  obtain ⟨⟨a, b, hi, hj, hk⟩, _⟩ := hXB
  simp only [BShape, row1H, frameH] at hi hj hk
  have hcast : ((2 * c : Nat) : Int) = 2 * (c : Int) := by exact_mod_cast rfl
  rw [hcast] at hj
  have ha : a = 1 := by
    have h0 : (a - 1) * (c : Int) = 0 := by rw [Int.sub_mul]; omega
    rcases Int.mul_eq_zero.mp h0 with h1 | h1
    · omega
    · omega
  subst ha
  have hb : b = 0 := by
    have h0 : b * (2 * (c : Int)) = 0 := by omega
    rcases Int.mul_eq_zero.mp h0 with h1 | h1
    · exact h1
    · omega
  subst hb
  have h2t1 : (c : Int) ∣ 2 * ((intToFinP c (τ : Int)).val : Int) := by
    have hd := Int.dvd_sub hcc hk
    have heq : (c : Int) * (c : Int) - ((c : Int) * (c : Int)
          - ((intToFinP c (τ : Int)).val : Int)
          - (1 * ((intToFinP c (τ : Int)).val : Int)
            + 0 * ((intToFinP c ((τ : Int) - (i : Int))).val : Int)))
        = 2 * ((intToFinP c (τ : Int)).val : Int) := by
      generalize (c : Int) * (c : Int) = C; omega
    rwa [heq] at hd
  exact dvd_two_mul_of_bridge' hbridge h2t1

/-- **B is `a↔c`-symmetric IFF `c ∣ 2τ`** — the genuine equivalence
(forward from `isXB_BShape`, converse above). -/
theorem isXB_BShape_iff (c τ i : Nat) (hc : 0 < c) :
    IsXB (BShape c τ i hc) ↔ (c : Int) ∣ 2 * (τ : Int) :=
  ⟨c_dvd_two_tau_of_isXB_BShape c τ i hc, isXB_BShape c τ i hc⟩

/-- **B is `a↔A`-symmetric iff `c ∣ 2i`** (given σ-stability `c ∣ 2τ`). -/
theorem noTwist_BShape_iff (c τ i : Nat) (hc : 0 < c)
    (hτ : (c : Int) ∣ 2 * (τ : Int)) :
    NoTwist (BShape c τ i hc) ↔ (c : Int) ∣ 2 * (i : Int) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c (τ : Int)
  have hb2 := intToFinP_dvd_sub c ((τ : Int) - (i : Int))
  have h2t1 : (c : Int) ∣ 2 * ((intToFinP c (τ : Int)).val : Int) :=
    dvd_two_mul_of_bridge hb1 hτ
  show (c : Int) ∣ 2 * ((intToFinP c (τ : Int)).val : Int) ∧
      (c : Int) ∣ 2 * ((intToFinP c ((τ : Int) - (i : Int))).val : Int) ↔ _
  constructor
  · rintro ⟨_, h2t2⟩
    have hτi : (c : Int) ∣ 2 * ((τ : Int) - (i : Int)) :=
      dvd_two_mul_of_bridge' hb2 h2t2
    have heq : 2 * (τ : Int) - 2 * ((τ : Int) - (i : Int)) = 2 * (i : Int) := by omega
    have h := Int.dvd_sub hτ hτi
    rwa [heq] at h
  · intro hi
    refine ⟨h2t1, ?_⟩
    have hτi : (c : Int) ∣ 2 * ((τ : Int) - (i : Int)) := by
      have heq : 2 * (τ : Int) - 2 * (i : Int) = 2 * ((τ : Int) - (i : Int)) := by omega
      have h := Int.dvd_sub hτ hi
      rwa [heq] at h
    exact dvd_two_mul_of_bridge hb2 hτi

/-! ### Result 1 — subholomorphy at m=3 or m≥5 -/

/-- **Result 1.** Every census quotient graph with modulus `m = 3` or
`m ≥ 5` is subholomorphic: every rooted black automorphism is induced by
a generator-set-preserving automorphism of the quotient group. (One
statement; inherits the `subholo_m3` red `native_decide` certs.) -/
theorem subholo_of_m (P : Shape) (h : P.m = 3 ∨ 5 ≤ P.m) : subholoBlack P := by
  rcases h with h3 | h5
  · exact subholo_m3 P h3
  · exact subholo_m_ge5 P h5

/-! ### Result 2 — the X/B classification -/

/-- **Result 2 (X).** For modulus `c = 3` or `c ≥ 5`, the X-family graph
`XShape c i` is arc-transitive when `c ∣ 2i` and half-arc-transitive
when `c ∤ 2i`. The half-arc ones are exactly the twisted (`c ∤ 2i`)
cases. -/
theorem XShape_classify (c i : Nat) (hc : 0 < c) (hm : c = 3 ∨ 5 ≤ c) :
    (((c : Int) ∣ 2 * (i : Int)) → ArcTransitive (XShape c i hc)) ∧
    (¬ ((c : Int) ∣ 2 * (i : Int)) → HalfTransitiveBlack (XShape c i hc)) := by
  have h3m : 3 ≤ (XShape c i hc).m := by
    rw [XShape_m]; rcases hm with rfl | h5 <;> omega
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · exact arcTransitive_of_isXB_noTwist h3m (isXB_XShape c i hc)
      ((noTwist_XShape_iff c i hc).mpr hi)
  · have hsub : subholoBlack (XShape c i hc) :=
      subholo_of_m _ (by rw [XShape_m]; exact hm)
    have hmove : IotaMovesN (XShape c i hc) := fun hstable =>
      hi ((noTwist_XShape_iff c i hc).mp ((noTwist_iff_iotaStable _).mpr hstable))
    exact halfTransitive_of_isXB_twist h3m hsub (isXB_XShape c i hc) hmove

/-- **Result 2 (B).** For modulus `c = 3` or `c ≥ 5`, and `c ∣ 2τ`
(σ-stability), the B-family graph `BShape c τ i` is arc-transitive when
`c ∣ 2i` and half-arc-transitive when `c ∤ 2i`. -/
theorem BShape_classify (c τ i : Nat) (hc : 0 < c)
    (hτ : (c : Int) ∣ 2 * (τ : Int)) (hm : c = 3 ∨ 5 ≤ c) :
    (((c : Int) ∣ 2 * (i : Int)) → ArcTransitive (BShape c τ i hc)) ∧
    (¬ ((c : Int) ∣ 2 * (i : Int)) → HalfTransitiveBlack (BShape c τ i hc)) := by
  have h3m : 3 ≤ (BShape c τ i hc).m := by
    rw [BShape_m]; rcases hm with rfl | h5 <;> omega
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · exact arcTransitive_of_isXB_noTwist h3m (isXB_BShape c τ i hc hτ)
      ((noTwist_BShape_iff c τ i hc hτ).mpr hi)
  · have hsub : subholoBlack (BShape c τ i hc) :=
      subholo_of_m _ (by rw [BShape_m]; exact hm)
    have hmove : IotaMovesN (BShape c τ i hc) := fun hstable =>
      hi ((noTwist_BShape_iff c τ i hc hτ).mp ((noTwist_iff_iotaStable _).mpr hstable))
    exact halfTransitive_of_isXB_twist h3m hsub (isXB_BShape c τ i hc hτ) hmove

/-! ### The named instances -/

/-- **Holt's graph** `X(3,1)` is half-arc-transitive. -/
theorem holt_halfTransitive :
    HalfTransitiveBlack (XShape 3 1 (by omega)) :=
  (XShape_classify 3 1 (by omega) (Or.inl rfl)).2 (by decide)

/-- **Bouwer's graph** `B(3,0,1)` is half-arc-transitive. -/
theorem bouwer_halfTransitive :
    HalfTransitiveBlack (BShape 3 0 1 (by omega)) :=
  (BShape_classify 3 0 1 (by omega) ⟨0, by omega⟩ (Or.inl rfl)).2 (by decide)

end QC

end Census
