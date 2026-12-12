/-
# Census.XBFamiliesGen — the general (r,s) rhombic X family

Codex-architected (`20260614-xgen-rs-arch-*`, session 019ec6a8). Extends
`Census.XBFamilies` (the square X(c,i)) to the general rhombus shape
parameter `(r,s)` with `gcd(r,s)=1`, `r > s ≥ 0`. The Bézout pair
`(α,β)` (`αr+βs=1`) is passed as INPUT — core Lean has no `Nat.gcdA`.

The lattice `N = ⟨(cr,cs,−i),(cs,cr,c²rs+i),(0,0,c)⟩`. HNF:
- `e11 = c`, `e22 = c·d` with `d = r²−s²`, `e12 = c·n` with
  `n = (αs+βr) mod d`;  `m = c`,  |G| = c³·d.
- Central coords: every Heisenberg cocycle term carries a factor `c²`,
  so vanishes mod `c`. Hence `t1 ≡ (B−A)·i`, `t2 ≡ (r+s)·i` (mod c),
  where `A = α + k·s`, `B = β − k·r`, `k = (αs+βr) div d` (the
  e12-reduction). Sanity (r,s)=(1,0): d=1, n=0, k=0, A=α=1, B=β=0,
  t1=−i, t2=i — exactly `XShape c i`.

STAGE 1 (this file, first pass): the helper defs, `XGenD_pos` /
`XGenN_lt_D`, and the `XShapeGen` constructor (all nine Shape fields).
Stages 2–4 (IsXB / twist / classification) and the general-B
(rectangular) family follow.
-/

import Census.XBFamilies

namespace Census

open Heisenberg

namespace QC

/-- `d = r² − s²` — the plane-lattice index factor; `e22 = c·d`. -/
def XGenD (r s : Nat) : Nat := r * r - s * s

/-- `αs + βr` — the raw `e12/c` value before reduction mod `d`. -/
def XGenQ (r s : Nat) (α β : Int) : Int := α * (s : Int) + β * (r : Int)

/-- `n = (αs+βr) mod d` — the reduced `e12/c`. -/
def XGenN (r s : Nat) (α β : Int) : Nat :=
  ((XGenQ r s α β).emod (XGenD r s : Nat)).toNat

/-- `k = (αs+βr) div d` — the e12-reduction quotient. -/
def XGenK (r s : Nat) (α β : Int) : Int :=
  (XGenQ r s α β).ediv (XGenD r s : Nat)

/-- `A = α + k·s` — the row1 coefficient of `u` after e12-reduction. -/
def XGenA (r s : Nat) (α β : Int) : Int := α + XGenK r s α β * (s : Int)

/-- `B = β − k·r` — the row1 coefficient of `σu` after e12-reduction. -/
def XGenB (r s : Nat) (α β : Int) : Int := β - XGenK r s α β * (r : Int)

/-- `0 < r² − s²` when `s < r`. -/
theorem XGenD_pos {r s : Nat} (hrs : s < r) : 0 < XGenD r s := by
  have h := Nat.mul_self_lt_mul_self hrs
  unfold XGenD; omega

/-- The reduced `e12/c` is `< d`. -/
theorem XGenN_lt_D {r s : Nat} (α β : Int) (hrs : s < r) :
    XGenN r s α β < XGenD r s := by
  have hd : 0 < XGenD r s := XGenD_pos hrs
  have hdI : (0 : Int) < (XGenD r s : Int) := by exact_mod_cast hd
  have h1 : (XGenQ r s α β).emod (XGenD r s : Nat) < (XGenD r s : Int) :=
    Int.emod_lt_of_pos _ hdI
  have hne : (XGenD r s : Int) ≠ 0 := by omega
  have h0 : 0 ≤ (XGenQ r s α β).emod (XGenD r s : Nat) :=
    Int.emod_nonneg _ hne
  unfold XGenN
  rw [Int.toNat_lt h0]
  exact h1

/-- `XShapeGen c r s i α β` — the general rhombic census shape for the X
family member with modulus `c`, rhombus shape `(r,s)` (Bézout pair
`α,β`), and twist `i`, in Hermite normal form. -/
def XShapeGen (c r s i : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hrs : s < r) (hc : 0 < c) :
    Shape :=
  haveI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  { e11 := c
    e12 := c * XGenN r s α β
    e22 := c * XGenD r s
    m := c
    t1 := (intToFinP c ((XGenB r s α β - XGenA r s α β) * (i : Int))).val
    t2 := (intToFinP c (((r : Int) + (s : Int)) * (i : Int))).val
    pos11 := hc
    pos22 := Nat.mul_pos hc (XGenD_pos hrs)
    posm := hc
    e12_lt := (Nat.mul_lt_mul_left hc).mpr (XGenN_lt_D α β hrs)
    t1_lt := (intToFinP c ((XGenB r s α β - XGenA r s α β) * (i : Int))).isLt
    t2_lt := (intToFinP c (((r : Int) + (s : Int)) * (i : Int))).isLt
    dvd11 := Nat.dvd_refl c
    dvd12 := ⟨XGenN r s α β, rfl⟩
    dvd22 := ⟨XGenD r s, rfl⟩ }

@[simp] theorem XShapeGen_m (c r s i : Nat) (α β : Int) (h) (hrs) (hc) :
    (XShapeGen c r s i α β h hrs hc).m = c := rfl
@[simp] theorem XShapeGen_e11 (c r s i : Nat) (α β : Int) (h) (hrs) (hc) :
    (XShapeGen c r s i α β h hrs hc).e11 = c := rfl
@[simp] theorem XShapeGen_e12 (c r s i : Nat) (α β : Int) (h) (hrs) (hc) :
    (XShapeGen c r s i α β h hrs hc).e12 = c * XGenN r s α β := rfl
@[simp] theorem XShapeGen_e22 (c r s i : Nat) (α β : Int) (h) (hrs) (hc) :
    (XShapeGen c r s i α β h hrs hc).e22 = c * XGenD r s := rfl

/-! ### Signed rhombic X family (`s : Int`).

`XShapeGen` only covers `s ≥ 0`, but the recon X family uses SIGNED `s`
(`r > |s| ≥ 0`; `s ↦ −s` genuinely changes the graph — different HNF
slope `e12/e11`). `XShapeGenS` is the signed constructor; it is needed
for the σ-stable exhaustion (e.g. the `n=5, d=8` shape is the `s=−1`
rhombus). -/

/-- `d = r² − s²` for signed `s` (via `|s|`). -/
def XGenDS (r : Nat) (s : Int) : Nat := r * r - s.natAbs * s.natAbs

/-- `αs + βr` for signed `s`. -/
def XGenQS (r : Nat) (s : Int) (α β : Int) : Int := α * s + β * (r : Int)

/-- `n = (αs+βr) mod d` (signed). -/
def XGenNS (r : Nat) (s : Int) (α β : Int) : Nat :=
  ((XGenQS r s α β).emod (XGenDS r s : Nat)).toNat

/-- `k = (αs+βr) div d` (signed). -/
def XGenKS (r : Nat) (s : Int) (α β : Int) : Int :=
  (XGenQS r s α β).ediv (XGenDS r s : Nat)

/-- `A = α + k·s` (signed). -/
def XGenAS (r : Nat) (s : Int) (α β : Int) : Int := α + XGenKS r s α β * s

/-- `B = β − k·r` (signed). -/
def XGenBS (r : Nat) (s : Int) (α β : Int) : Int := β - XGenKS r s α β * (r : Int)

/-- `0 < r² − s²` when `|s| < r`. -/
theorem XGenDS_pos {r : Nat} {s : Int} (hrs : s.natAbs < r) : 0 < XGenDS r s := by
  have h := Nat.mul_self_lt_mul_self hrs
  unfold XGenDS; omega

/-- The reduced `e12/c` is `< d` (signed). -/
theorem XGenNS_lt_DS {r : Nat} {s : Int} (α β : Int) (hrs : s.natAbs < r) :
    XGenNS r s α β < XGenDS r s := by
  have hd : 0 < XGenDS r s := XGenDS_pos hrs
  have hdI : (0 : Int) < (XGenDS r s : Int) := by exact_mod_cast hd
  have h1 : (XGenQS r s α β).emod (XGenDS r s : Nat) < (XGenDS r s : Int) :=
    Int.emod_lt_of_pos _ hdI
  have hne : (XGenDS r s : Int) ≠ 0 := by omega
  have h0 : 0 ≤ (XGenQS r s α β).emod (XGenDS r s : Nat) :=
    Int.emod_nonneg _ hne
  unfold XGenNS
  rw [Int.toNat_lt h0]
  exact h1

/-- `XShapeGenS c r s i α β` — the signed rhombic census shape. -/
def XShapeGenS (c r i : Nat) (s : Int) (α β : Int)
    (hαβ : α * (r : Int) + β * s = 1) (hrs : s.natAbs < r) (hc : 0 < c) :
    Shape :=
  haveI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  { e11 := c
    e12 := c * XGenNS r s α β
    e22 := c * XGenDS r s
    m := c
    t1 := (intToFinP c ((XGenBS r s α β - XGenAS r s α β) * (i : Int))).val
    t2 := (intToFinP c (((r : Int) + s) * (i : Int))).val
    pos11 := hc
    pos22 := Nat.mul_pos hc (XGenDS_pos hrs)
    posm := hc
    e12_lt := (Nat.mul_lt_mul_left hc).mpr (XGenNS_lt_DS α β hrs)
    t1_lt := (intToFinP c ((XGenBS r s α β - XGenAS r s α β) * (i : Int))).isLt
    t2_lt := (intToFinP c (((r : Int) + s) * (i : Int))).isLt
    dvd11 := Nat.dvd_refl c
    dvd12 := ⟨XGenNS r s α β, rfl⟩
    dvd22 := ⟨XGenDS r s, rfl⟩ }

@[simp] theorem XShapeGenS_m (c r i : Nat) (s : Int) (α β : Int) (h) (hrs) (hc) :
    (XShapeGenS c r i s α β h hrs hc).m = c := rfl
@[simp] theorem XShapeGenS_e11 (c r i : Nat) (s : Int) (α β : Int) (h) (hrs) (hc) :
    (XShapeGenS c r i s α β h hrs hc).e11 = c := rfl
@[simp] theorem XShapeGenS_e12 (c r i : Nat) (s : Int) (α β : Int) (h) (hrs) (hc) :
    (XShapeGenS c r i s α β h hrs hc).e12 = c * XGenNS r s α β := rfl
@[simp] theorem XShapeGenS_e22 (c r i : Nat) (s : Int) (α β : Int) (h) (hrs) (hc) :
    (XShapeGenS c r i s α β h hrs hc).e22 = c * XGenDS r s := rfl

/-- `↑(XGenDS r s) = r² − s²` (signed). -/
theorem XGenS_cast_d (r : Nat) (s : Int) (hsr : s.natAbs < r) :
    (XGenDS r s : Int) = (r : Int) * (r : Int) - s * s := by
  have hle : s.natAbs * s.natAbs ≤ r * r := Nat.le_of_lt (Nat.mul_self_lt_mul_self hsr)
  unfold XGenDS
  rw [Int.natCast_sub hle, Int.natCast_mul, Int.natCast_mul, Int.natAbs_mul_self']

/-- `A·r + B·s = 1` (signed). -/
theorem XGenS_Ar_Bs (r : Nat) (s α β : Int) (hαβ : α * (r : Int) + β * s = 1) :
    XGenAS r s α β * (r : Int) + XGenBS r s α β * s = 1 := by
  unfold XGenAS XGenBS
  rw [Int.add_mul, Int.sub_mul]
  have h1 : XGenKS r s α β * s * (r : Int) = XGenKS r s α β * (r : Int) * s := by ac_rfl
  omega

/-- `A·s + B·r = XGenNS` (signed). -/
theorem XGenS_As_Br (r : Nat) (s α β : Int) (hsr : s.natAbs < r) :
    XGenAS r s α β * s + XGenBS r s α β * (r : Int) = (XGenNS r s α β : Int) := by
  have hnn : 0 ≤ (XGenQS r s α β).emod (XGenDS r s : Int) :=
    Int.emod_nonneg _ (by have := XGenDS_pos hsr; omega)
  have hn : ((XGenNS r s α β : Nat) : Int) = (XGenQS r s α β).emod (XGenDS r s : Int) := by
    unfold XGenNS; rw [Int.toNat_of_nonneg hnn]
  have hmod : (XGenQS r s α β).emod (XGenDS r s : Int)
      = XGenQS r s α β - (XGenDS r s : Int) * XGenKS r s α β := Int.emod_def _ _
  rw [hn, hmod]; unfold XGenAS XGenBS XGenQS; rw [XGenS_cast_d r s hsr]
  rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
  have c1 : XGenKS r s α β * s * s = s * s * XGenKS r s α β := by ac_rfl
  have c2 : XGenKS r s α β * (r : Int) * (r : Int) = (r : Int) * (r : Int) * XGenKS r s α β := by ac_rfl
  omega

/-- `s·(B−A) + A·(r+s) = 1` (signed) — the unimodular central relation. -/
theorem XGenS_su_Av (r : Nat) (s α β : Int) (hαβ : α * (r : Int) + β * s = 1) :
    s * (XGenBS r s α β - XGenAS r s α β) + XGenAS r s α β * ((r : Int) + s) = 1 := by
  have h := XGenS_Ar_Bs r s α β hαβ
  rw [Int.mul_sub, Int.mul_add]
  have c1 : s * XGenBS r s α β = XGenBS r s α β * s := by ac_rfl
  have c3 : s * XGenAS r s α β = XGenAS r s α β * s := by ac_rfl
  omega

/-- Difference of squares over `Int`. -/
theorem int_dsq (x y : Int) : (x - y) * (x + y) = x * x - y * y := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add]
  have h : x * y = y * x := by ac_rfl
  omega

/-- The X family `id1` in abstract form: with `A·r+B·s=1`, `A·s+B·r=n`,
`d=r²−s²`, one has `n² + (A²−B²)·d = 1`. -/
theorem dsq_id1 (A B r s n d : Int) (h1 : A * r + B * s = 1) (hn : A * s + B * r = n)
    (hdrs : d = r * r - s * s) : n * n + (A * A - B * B) * d = 1 := by
  have P1 : (A + B) * (r + s) = 1 + n := by
    have e : (A + B) * (r + s) = (A * r + B * s) + (A * s + B * r) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [e, h1, hn]
  have P3 : (A - B) * (r - s) = 1 - n := by
    have e : (A - B) * (r - s) = (A * r + B * s) - (A * s + B * r) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [e, h1, hn]
  have hprod : (1 + n) * (1 - n) = (A * A - B * B) * (r * r - s * s) := by
    rw [← P1, ← P3]
    have hac : (A + B) * (r + s) * ((A - B) * (r - s))
        = ((A - B) * (A + B)) * ((r - s) * (r + s)) := by ac_rfl
    rw [hac, int_dsq A B, int_dsq r s]
  rw [hdrs]
  have h2 : (A * A - B * B) * (r * r - s * s) = 1 - n * n := by
    rw [← hprod]
    have hd2 := int_dsq 1 n
    rw [Int.one_mul] at hd2
    rw [Int.mul_comm (1 + n) (1 - n)]; exact hd2
  omega

/-- `A·d = r − s·n` (signed). -/
theorem XGenS_A_mul_d (r : Nat) (s α β : Int) (hαβ : α * (r : Int) + β * s = 1)
    (hsr : s.natAbs < r) :
    XGenAS r s α β * (XGenDS r s : Int) = (r : Int) - s * (XGenNS r s α β : Int) := by
  have p := XGenS_Ar_Bs r s α β hαβ; have q := XGenS_As_Br r s α β hsr
  rw [XGenS_cast_d r s hsr, Int.mul_sub]
  have h1 : XGenAS r s α β * ((r : Int) * (r : Int)) = (r : Int) * (XGenAS r s α β * (r : Int)) := by ac_rfl
  have h2 : XGenAS r s α β * (s * s) = s * (XGenAS r s α β * s) := by ac_rfl
  have h3 : (r : Int) * (XGenBS r s α β * s) = s * (XGenBS r s α β * (r : Int)) := by ac_rfl
  have e1 : (r : Int) * (XGenAS r s α β * (r : Int)) + (r : Int) * (XGenBS r s α β * s) = (r : Int) := by
    rw [← Int.mul_add, p, Int.mul_one]
  have e2 : s * (XGenAS r s α β * s) + s * (XGenBS r s α β * (r : Int)) = s * (XGenNS r s α β : Int) := by
    rw [← Int.mul_add, q]
  rw [h1, h2]; omega

/-- `B·d = r·n − s` (signed). -/
theorem XGenS_B_mul_d (r : Nat) (s α β : Int) (hαβ : α * (r : Int) + β * s = 1)
    (hsr : s.natAbs < r) :
    XGenBS r s α β * (XGenDS r s : Int) = (r : Int) * (XGenNS r s α β : Int) - s := by
  have p := XGenS_Ar_Bs r s α β hαβ; have q := XGenS_As_Br r s α β hsr
  rw [XGenS_cast_d r s hsr, Int.mul_sub]
  have h1 : XGenBS r s α β * ((r : Int) * (r : Int)) = (r : Int) * (XGenBS r s α β * (r : Int)) := by ac_rfl
  have h2 : XGenBS r s α β * (s * s) = s * (XGenBS r s α β * s) := by ac_rfl
  have h3 : (r : Int) * (XGenAS r s α β * s) = s * (XGenAS r s α β * (r : Int)) := by ac_rfl
  have e1 : (r : Int) * (XGenAS r s α β * s) + (r : Int) * (XGenBS r s α β * (r : Int)) = (r : Int) * (XGenNS r s α β : Int) := by
    rw [← Int.mul_add, q]
  have e2 : s * (XGenAS r s α β * (r : Int)) + s * (XGenBS r s α β * s) = s := by
    rw [← Int.mul_add, p, Int.mul_one]
  rw [h1, h2]; omega

/-- `n² + (A²−B²)·d = 1` (signed; via `dsq_id1`). -/
theorem XGenS_id1 (r : Nat) (s α β : Int) (hαβ : α * (r : Int) + β * s = 1) (hsr : s.natAbs < r) :
    (XGenNS r s α β : Int) * (XGenNS r s α β : Int)
      + (XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β) * (XGenDS r s : Int) = 1 :=
  dsq_id1 (XGenAS r s α β) (XGenBS r s α β) (r : Int) s (XGenNS r s α β : Int) (XGenDS r s : Int)
    (XGenS_Ar_Bs r s α β hαβ) (XGenS_As_Br r s α β hsr) (XGenS_cast_d r s hsr)

/-- `(1+n)(B−A) + (A²−B²)(r+s) = 0` (signed). -/
theorem XGenS_id2 (r : Nat) (s α β : Int) (hαβ : α * (r : Int) + β * s = 1) (hsr : s.natAbs < r) :
    (1 + (XGenNS r s α β : Int)) * (XGenBS r s α β - XGenAS r s α β)
      + (XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β) * ((r : Int) + s) = 0 := by
  have p := XGenS_Ar_Bs r s α β hαβ; have q := XGenS_As_Br r s α β hsr
  have apb : (XGenAS r s α β + XGenBS r s α β) * ((r : Int) + s) = 1 + (XGenNS r s α β : Int) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have ds : XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β
      = (XGenAS r s α β - XGenBS r s α β) * (XGenAS r s α β + XGenBS r s α β) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hab : XGenAS r s α β * XGenBS r s α β = XGenBS r s α β * XGenAS r s α β := by ac_rfl
    omega
  rw [ds, Int.mul_assoc, apb, Int.mul_sub]
  have c : (XGenAS r s α β - XGenBS r s α β) * (1 + (XGenNS r s α β : Int))
      = (1 + (XGenNS r s α β : Int)) * (XGenAS r s α β - XGenBS r s α β) := by ac_rfl
  rw [c, Int.mul_sub]; omega

/-- `d(B−A) − n(r+s) = −(r+s)` (signed). -/
theorem XGenS_id3 (r : Nat) (s α β : Int) (hαβ : α * (r : Int) + β * s = 1) (hsr : s.natAbs < r) :
    (XGenDS r s : Int) * (XGenBS r s α β - XGenAS r s α β)
      - (XGenNS r s α β : Int) * ((r : Int) + s) = -((r : Int) + s) := by
  have ad := XGenS_A_mul_d r s α β hαβ hsr; have bd := XGenS_B_mul_d r s α β hαβ hsr
  have s3 : (XGenDS r s : Int) * (XGenBS r s α β - XGenAS r s α β)
      = XGenBS r s α β * (XGenDS r s : Int) - XGenAS r s α β * (XGenDS r s : Int) := by
    rw [Int.mul_sub]; congr 1 <;> ac_rfl
  rw [s3, bd, ad, Int.mul_add]
  have a1 : (XGenNS r s α β : Int) * (r : Int) = (r : Int) * (XGenNS r s α β : Int) := by ac_rfl
  have a2 : (XGenNS r s α β : Int) * s = s * (XGenNS r s α β : Int) := by ac_rfl
  omega

/-- **Signed general X is σ-stable.** For ANY signed rhombus `(r,s)` the
`a↔c` swap fixes the lattice. (Port of `isXB_XShapeGen`, signed.) -/
theorem isXB_XShapeGenS (c r i : Nat) (s α β : Int)
    (hαβ : α * (r : Int) + β * s = 1) (hrs : s.natAbs < r) (hc : 0 < c) :
    IsXB (XShapeGenS c r i s α β hαβ hrs hc) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  rw [isXB_iff_rows]
  refine ⟨⟨(XGenNS r s α β : Int), XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β,
      ?g1, ?g2, ?g3⟩, ⟨(XGenDS r s : Int), -(XGenNS r s α β : Int), ?g4, ?g5, ?g6⟩⟩
  case g1 => simp only [XShapeGenS, row1H, frameH, Int.natCast_mul]; ac_rfl
  case g4 => simp only [XShapeGenS, row2H, frameH, Int.natCast_mul]; ac_rfl
  case g2 =>
    simp only [XShapeGenS, row1H, frameH, Int.natCast_mul]
    have id1 := XGenS_id1 r s α β hαβ hrs
    have key : (XGenNS r s α β : Int) * ((c : Int) * (XGenNS r s α β : Int))
        + (XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β) * ((c : Int) * (XGenDS r s : Int))
        = (c : Int) * ((XGenNS r s α β : Int) * (XGenNS r s α β : Int)
          + (XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β) * (XGenDS r s : Int)) := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    rw [key, id1, Int.mul_one]
  case g5 =>
    simp only [XShapeGenS, row2H, frameH, Int.natCast_mul]
    rw [Int.neg_mul]
    have h : (XGenDS r s : Int) * ((c : Int) * (XGenNS r s α β : Int))
        = (XGenNS r s α β : Int) * ((c : Int) * (XGenDS r s : Int)) := by ac_rfl
    omega
  case g3 =>
    simp only [XShapeGenS, row1H, frameH, Int.natCast_mul]
    have hb1 := intToFinP_dvd_sub c ((XGenBS r s α β - XGenAS r s α β) * (i : Int))
    have hb2 := intToFinP_dvd_sub c (((r : Int) + s) * (i : Int))
    have id2 := XGenS_id2 r s α β hαβ hrs
    generalize ht1 : ((intToFinP c ((XGenBS r s α β - XGenAS r s α β) * (i : Int))).val : Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c (((r : Int) + s) * (i : Int))).val : Int) = t2 at hb2 ⊢
    have d1 := dvd_mul_left' hb1 (1 + (XGenNS r s α β : Int))
    have d2 := dvd_mul_left' hb2 (XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β)
    have hsum := Int.dvd_add d1 d2
    have heq : (1 + (XGenNS r s α β : Int)) * (t1 - (XGenBS r s α β - XGenAS r s α β) * (i : Int))
        + (XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β) * (t2 - ((r : Int) + s) * (i : Int))
        = ((1 + (XGenNS r s α β : Int)) * t1 + (XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β) * t2)
          - (i : Int) * ((1 + (XGenNS r s α β : Int)) * (XGenBS r s α β - XGenAS r s α β)
            + (XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β) * ((r : Int) + s)) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
      have m1 : (1 + (XGenNS r s α β : Int)) * ((XGenBS r s α β - XGenAS r s α β) * (i : Int))
          = (i : Int) * ((1 + (XGenNS r s α β : Int)) * (XGenBS r s α β - XGenAS r s α β)) := by ac_rfl
      have m2 : (XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β) * (((r : Int) + s) * (i : Int))
          = (i : Int) * ((XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β) * ((r : Int) + s)) := by ac_rfl
      omega
    rw [heq, id2, Int.mul_zero, Int.sub_zero] at hsum
    have hcc2 : (c : Int) ∣ (c : Int) * ((c : Int) * (XGenNS r s α β : Int)) := ⟨(c : Int) * (XGenNS r s α β : Int), by ac_rfl⟩
    have hE : (c : Int) * ((c : Int) * (XGenNS r s α β : Int)) - t1 - ((XGenNS r s α β : Int) * t1
          + (XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β) * t2)
        = (c : Int) * ((c : Int) * (XGenNS r s α β : Int))
          - ((1 + (XGenNS r s α β : Int)) * t1 + (XGenAS r s α β * XGenAS r s α β - XGenBS r s α β * XGenBS r s α β) * t2) := by
      have m3 : (1 + (XGenNS r s α β : Int)) * t1 = t1 + (XGenNS r s α β : Int) * t1 := by rw [Int.add_mul, Int.one_mul]
      omega
    rw [hE]; exact Int.dvd_sub hcc2 hsum
  case g6 =>
    simp only [XShapeGenS, row2H, frameH, Int.natCast_mul]
    have hb1 := intToFinP_dvd_sub c ((XGenBS r s α β - XGenAS r s α β) * (i : Int))
    have hb2 := intToFinP_dvd_sub c (((r : Int) + s) * (i : Int))
    have id3 := XGenS_id3 r s α β hαβ hrs
    generalize ht1 : ((intToFinP c ((XGenBS r s α β - XGenAS r s α β) * (i : Int))).val : Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c (((r : Int) + s) * (i : Int))).val : Int) = t2 at hb2 ⊢
    have d1 := dvd_mul_left' hb2 ((XGenNS r s α β : Int) - 1)
    have d2 := dvd_mul_left' hb1 (XGenDS r s : Int)
    have hsum := Int.dvd_sub d1 d2
    have heq : ((XGenNS r s α β : Int) - 1) * (t2 - ((r : Int) + s) * (i : Int))
        - (XGenDS r s : Int) * (t1 - (XGenBS r s α β - XGenAS r s α β) * (i : Int))
        = (((XGenNS r s α β : Int) - 1) * t2 - (XGenDS r s : Int) * t1)
          - (i : Int) * (((XGenNS r s α β : Int) - 1) * ((r : Int) + s) - (XGenDS r s : Int) * (XGenBS r s α β - XGenAS r s α β)) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have m1 : ((XGenNS r s α β : Int) - 1) * (((r : Int) + s) * (i : Int))
          = (i : Int) * (((XGenNS r s α β : Int) - 1) * ((r : Int) + s)) := by ac_rfl
      have m2 : (XGenDS r s : Int) * ((XGenBS r s α β - XGenAS r s α β) * (i : Int))
          = (i : Int) * ((XGenDS r s : Int) * (XGenBS r s α β - XGenAS r s α β)) := by ac_rfl
      omega
    have hid : ((XGenNS r s α β : Int) - 1) * ((r : Int) + s) - (XGenDS r s : Int) * (XGenBS r s α β - XGenAS r s α β) = 0 := by
      rw [Int.sub_mul, Int.one_mul]; omega
    rw [heq, hid, Int.mul_zero, Int.sub_zero] at hsum
    have hE : (0 : Int) * ((c : Int) * (XGenDS r s : Int)) - t2 - ((XGenDS r s : Int) * t1 + (-(XGenNS r s α β : Int)) * t2)
        = ((XGenNS r s α β : Int) - 1) * t2 - (XGenDS r s : Int) * t1 := by
      have m3 : ((XGenNS r s α β : Int) - 1) * t2 = (XGenNS r s α β : Int) * t2 - t2 := by rw [Int.sub_mul, Int.one_mul]
      rw [Int.neg_mul]; omega
    rw [hE]; exact hsum

/-- **Signed general X: `a↔A`-symmetric iff `c ∣ 2i`** (via `XGenS_su_Av`). -/
theorem noTwist_XShapeGenS_iff (c r i : Nat) (s α β : Int)
    (hαβ : α * (r : Int) + β * s = 1) (hrs : s.natAbs < r) (hc : 0 < c) :
    NoTwist (XShapeGenS c r i s α β hαβ hrs hc) ↔ (c : Int) ∣ 2 * (i : Int) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c ((XGenBS r s α β - XGenAS r s α β) * (i : Int))
  have hb2 := intToFinP_dvd_sub c (((r : Int) + s) * (i : Int))
  have hid := XGenS_su_Av r s α β hαβ
  show (c : Int) ∣ 2 * ((intToFinP c ((XGenBS r s α β - XGenAS r s α β) * (i : Int))).val : Int)
      ∧ (c : Int) ∣ 2 * ((intToFinP c (((r : Int) + s) * (i : Int))).val : Int) ↔ _
  generalize ht1 : ((intToFinP c ((XGenBS r s α β - XGenAS r s α β) * (i : Int))).val : Int) = t1 at hb1 ⊢
  generalize ht2 : ((intToFinP c (((r : Int) + s) * (i : Int))).val : Int) = t2 at hb2 ⊢
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : (c : Int) ∣ 2 * ((XGenBS r s α β - XGenAS r s α β) * (i : Int)) := by
      have hb := dvd_mul_left' hb1 2
      have h := Int.dvd_sub h1 hb
      have heq : 2 * t1 - 2 * (t1 - (XGenBS r s α β - XGenAS r s α β) * (i : Int)) = 2 * ((XGenBS r s α β - XGenAS r s α β) * (i : Int)) := by omega
      rwa [heq] at h
    have e2 : (c : Int) ∣ 2 * (((r : Int) + s) * (i : Int)) := by
      have hb := dvd_mul_left' hb2 2
      have h := Int.dvd_sub h2 hb
      have heq : 2 * t2 - 2 * (t2 - ((r : Int) + s) * (i : Int)) = 2 * (((r : Int) + s) * (i : Int)) := by omega
      rwa [heq] at h
    have hsum := Int.dvd_add (dvd_mul_left' e1 s) (dvd_mul_left' e2 (XGenAS r s α β))
    have heqf : s * (2 * ((XGenBS r s α β - XGenAS r s α β) * (i : Int))) + XGenAS r s α β * (2 * (((r : Int) + s) * (i : Int)))
        = 2 * (i : Int) * (s * (XGenBS r s α β - XGenAS r s α β) + XGenAS r s α β * ((r : Int) + s)) := by
      rw [Int.mul_add]
      have n1 : s * (2 * ((XGenBS r s α β - XGenAS r s α β) * (i : Int))) = 2 * (i : Int) * (s * (XGenBS r s α β - XGenAS r s α β)) := by ac_rfl
      have n2 : XGenAS r s α β * (2 * (((r : Int) + s) * (i : Int))) = 2 * (i : Int) * (XGenAS r s α β * ((r : Int) + s)) := by ac_rfl
      omega
    rw [heqf, hid, Int.mul_one] at hsum
    exact hsum
  · intro hi
    refine ⟨?_, ?_⟩
    · have hbr := dvd_mul_left' hb1 2
      have hBA : (c : Int) ∣ 2 * ((XGenBS r s α β - XGenAS r s α β) * (i : Int)) := by
        have h := dvd_mul_left' hi (XGenBS r s α β - XGenAS r s α β)
        have heq : (XGenBS r s α β - XGenAS r s α β) * (2 * (i : Int)) = 2 * ((XGenBS r s α β - XGenAS r s α β) * (i : Int)) := by ac_rfl
        rwa [heq] at h
      have hsum := Int.dvd_add hbr hBA
      have heq : 2 * (t1 - (XGenBS r s α β - XGenAS r s α β) * (i : Int)) + 2 * ((XGenBS r s α β - XGenAS r s α β) * (i : Int)) = 2 * t1 := by omega
      rwa [heq] at hsum
    · have hbr := dvd_mul_left' hb2 2
      have hRS : (c : Int) ∣ 2 * (((r : Int) + s) * (i : Int)) := by
        have h := dvd_mul_left' hi ((r : Int) + s)
        have heq : ((r : Int) + s) * (2 * (i : Int)) = 2 * (((r : Int) + s) * (i : Int)) := by ac_rfl
        rwa [heq] at h
      have hsum := Int.dvd_add hbr hRS
      have heq : 2 * (t2 - ((r : Int) + s) * (i : Int)) + 2 * (((r : Int) + s) * (i : Int)) = 2 * t2 := by omega
      rwa [heq] at hsum

/-- **Signed general X classification.** `c=3` or `c≥5`: arc when `c∣2i`,
half-arc when not. -/
theorem XShapeGenS_classify (c r i : Nat) (s α β : Int)
    (hαβ : α * (r : Int) + β * s = 1) (hrs : s.natAbs < r) (hc : 0 < c) (hm : c = 3 ∨ 5 ≤ c) :
    (((c : Int) ∣ 2 * (i : Int)) → ArcTransitive (XShapeGenS c r i s α β hαβ hrs hc)) ∧
    (¬ ((c : Int) ∣ 2 * (i : Int)) → HalfTransitiveBlack (XShapeGenS c r i s α β hαβ hrs hc)) := by
  have h3m : 3 ≤ (XShapeGenS c r i s α β hαβ hrs hc).m := by
    rw [XShapeGenS_m]; rcases hm with rfl | h5 <;> omega
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · exact arcTransitive_of_isXB_noTwist h3m (isXB_XShapeGenS c r i s α β hαβ hrs hc)
      ((noTwist_XShapeGenS_iff c r i s α β hαβ hrs hc).mpr hi)
  · have hsub : subholoBlack (XShapeGenS c r i s α β hαβ hrs hc) :=
      subholo_of_m _ (by rw [XShapeGenS_m]; exact hm)
    have hmove : IotaMovesN (XShapeGenS c r i s α β hαβ hrs hc) := fun hstable =>
      hi ((noTwist_XShapeGenS_iff c r i s α β hαβ hrs hc).mp ((noTwist_iff_iotaStable _).mpr hstable))
    exact halfTransitive_of_isXB_twist h3m hsub (isXB_XShapeGenS c r i s α β hαβ hrs hc) hmove

/-- **Untwisted signed-X graphs are arc-transitive at every `c ≥ 3`.**
The arc branch of `XShapeGenS_classify` with the subholomorphy gate removed.
Arc-transitivity at no twist rests only on the antipodal reverser `ι`
(`arcTransitive_of_isXB_noTwist`), which is a frame argument carrying no
local-rigidity input. So it needs only `3 ≤ c`, and holds even at the ghost
order `c = 4` — where blanket subholomorphy is false and `XShapeGenS_classify`
does not apply. (Concretely it covers every `c = 4` X-graph with `ι(N) = N`,
including the `|G| = 64` corner `XShapeGenS 4 1 0 0 1 0`, whose root stabilizer
is large yet whose arc-transitivity is witnessed purely by `ι`.) -/
theorem XShapeGenS_arcTransitive_of_noTwist (c r i : Nat) (s α β : Int)
    (hαβ : α * (r : Int) + β * s = 1) (hrs : s.natAbs < r) (hc : 0 < c) (h3c : 3 ≤ c)
    (hi : (c : Int) ∣ 2 * (i : Int)) :
    ArcTransitive (XShapeGenS c r i s α β hαβ hrs hc) :=
  arcTransitive_of_isXB_noTwist (by rw [XShapeGenS_m]; exact h3c)
    (isXB_XShapeGenS c r i s α β hαβ hrs hc)
    ((noTwist_XShapeGenS_iff c r i s α β hαβ hrs hc).mpr hi)

/-- The smallest ghost-order witness: the `c = 4`, `|G| = 64` untwisted square
X-graph `(e₁₁,e₁₂,e₂₂;m;t₁,t₂) = (4,0,4;4;0,0)` is arc-transitive — proved
through `ι` alone, with no appeal to subholomorphy (which fails at `c = 4`). -/
example : ArcTransitive (XShapeGenS 4 1 0 0 1 0 (by decide) (by decide) (by decide)) :=
  XShapeGenS_arcTransitive_of_noTwist 4 1 0 0 1 0 (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Sanity: the square case `(r,s)=(1,0)`, `(α,β)=(1,0)` reproduces the
HNF shape of `XShape c i` (same `e11,e12,e22,m`). -/
example (c i : Nat) (hc : 0 < c) :
    (XShapeGen c 1 0 i 1 0 (by decide) (by decide) hc).e22 = c := by
  simp [XShapeGen_e22, XGenD]

/-! ### Stage 2 — the algebraic identities (`ac_rfl` for monomials, `omega`
for the linear combination; no `ring`/`nlinarith` in core Lean). -/

/-- `↑(r²−s²) = ↑r·↑r − ↑s·↑s` (Nat subtraction lifts since `s² ≤ r²`). -/
theorem XGen_cast_d (r s : Nat) (hrs : s < r) :
    ((XGenD r s : Nat) : Int) = (r : Int) * (r : Int) - (s : Int) * (s : Int) := by
  have hle : s * s ≤ r * r := Nat.le_of_lt (Nat.mul_self_lt_mul_self hrs)
  unfold XGenD; exact_mod_cast rfl

/-- `A·r + B·s = 1` — the Bézout relation survives the e12-reduction. -/
theorem XGen_Ar_Bs (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1) :
    XGenA r s α β * (r : Int) + XGenB r s α β * (s : Int) = 1 := by
  unfold XGenA XGenB
  have h1 : XGenK r s α β * (s : Int) * (r : Int) = XGenK r s α β * (r : Int) * (s : Int) := by
    ac_rfl
  rw [Int.add_mul, Int.sub_mul]; omega

/-- `A·s + B·r = n` — the reduced `e12/c`. -/
theorem XGen_As_Br (r s : Nat) (α β : Int) (hrs : s < r) :
    XGenA r s α β * (s : Int) + XGenB r s α β * (r : Int) = (XGenN r s α β : Int) := by
  have hnn : 0 ≤ (XGenQ r s α β).emod (XGenD r s : Int) :=
    Int.emod_nonneg _ (by have := XGenD_pos hrs; omega)
  have hn : ((XGenN r s α β : Nat) : Int) = (XGenQ r s α β).emod (XGenD r s : Int) := by
    unfold XGenN; rw [Int.toNat_of_nonneg hnn]
  have hmod : (XGenQ r s α β).emod (XGenD r s : Int)
      = XGenQ r s α β - (XGenD r s : Int) * XGenK r s α β := Int.emod_def _ _
  rw [hn, hmod]; unfold XGenA XGenB XGenQ; rw [XGen_cast_d r s hrs]
  rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
  have c1 : XGenK r s α β * (s : Int) * (s : Int) = (s : Int) * (s : Int) * XGenK r s α β := by
    ac_rfl
  have c2 : XGenK r s α β * (r : Int) * (r : Int) = (r : Int) * (r : Int) * XGenK r s α β := by
    ac_rfl
  rw [c1, c2]; omega

/-- `A·d = r − s·n`. -/
theorem XGen_A_mul_d (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hrs : s < r) :
    XGenA r s α β * (XGenD r s : Int) = (r : Int) - (s : Int) * (XGenN r s α β : Int) := by
  have p := XGen_Ar_Bs r s α β hαβ; have q := XGen_As_Br r s α β hrs
  rw [XGen_cast_d r s hrs, Int.mul_sub]
  have h1 : XGenA r s α β * ((r : Int) * (r : Int)) = (r : Int) * (XGenA r s α β * (r : Int)) := by
    ac_rfl
  have h2 : XGenA r s α β * ((s : Int) * (s : Int)) = (s : Int) * (XGenA r s α β * (s : Int)) := by
    ac_rfl
  have h3 : (r : Int) * (XGenB r s α β * (s : Int)) = (s : Int) * (XGenB r s α β * (r : Int)) := by
    ac_rfl
  have e1 : (r : Int) * (XGenA r s α β * (r : Int)) + (r : Int) * (XGenB r s α β * (s : Int))
      = (r : Int) := by rw [← Int.mul_add, p, Int.mul_one]
  have e2 : (s : Int) * (XGenA r s α β * (s : Int)) + (s : Int) * (XGenB r s α β * (r : Int))
      = (s : Int) * (XGenN r s α β : Int) := by rw [← Int.mul_add, q]
  rw [h1, h2]; omega

/-- `B·d = r·n − s`. -/
theorem XGen_B_mul_d (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hrs : s < r) :
    XGenB r s α β * (XGenD r s : Int) = (r : Int) * (XGenN r s α β : Int) - (s : Int) := by
  have p := XGen_Ar_Bs r s α β hαβ; have q := XGen_As_Br r s α β hrs
  rw [XGen_cast_d r s hrs, Int.mul_sub]
  have h1 : XGenB r s α β * ((r : Int) * (r : Int)) = (r : Int) * (XGenB r s α β * (r : Int)) := by
    ac_rfl
  have h2 : XGenB r s α β * ((s : Int) * (s : Int)) = (s : Int) * (XGenB r s α β * (s : Int)) := by
    ac_rfl
  have h3 : (r : Int) * (XGenA r s α β * (s : Int)) = (s : Int) * (XGenA r s α β * (r : Int)) := by
    ac_rfl
  have e1 : (r : Int) * (XGenA r s α β * (s : Int)) + (r : Int) * (XGenB r s α β * (r : Int))
      = (r : Int) * (XGenN r s α β : Int) := by rw [← Int.mul_add, q]
  have e2 : (s : Int) * (XGenA r s α β * (r : Int)) + (s : Int) * (XGenB r s α β * (s : Int))
      = (s : Int) := by rw [← Int.mul_add, p, Int.mul_one]
  rw [h1, h2]; omega

/-- `n² + (A²−B²)·d = 1` (the `swap row1` `.j` identity). -/
theorem XGen_id1 (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hrs : s < r) :
    (XGenN r s α β : Int) * (XGenN r s α β : Int)
      + (XGenA r s α β * XGenA r s α β - XGenB r s α β * XGenB r s α β) * (XGenD r s : Int) = 1 := by
  have p := XGen_Ar_Bs r s α β hαβ; have q := XGen_As_Br r s α β hrs
  have ad := XGen_A_mul_d r s α β hαβ hrs; have bd := XGen_B_mul_d r s α β hαβ hrs
  have s1 : (XGenA r s α β * XGenA r s α β - XGenB r s α β * XGenB r s α β) * (XGenD r s : Int)
      = XGenA r s α β * (XGenA r s α β * (XGenD r s : Int))
        - XGenB r s α β * (XGenB r s α β * (XGenD r s : Int)) := by
    rw [Int.sub_mul]; congr 1 <;> ac_rfl
  rw [s1, ad, bd, Int.mul_sub, Int.mul_sub]
  have a1 : XGenA r s α β * ((s : Int) * (XGenN r s α β : Int))
      = (XGenN r s α β : Int) * (XGenA r s α β * (s : Int)) := by ac_rfl
  have a2 : XGenB r s α β * ((r : Int) * (XGenN r s α β : Int))
      = (XGenN r s α β : Int) * (XGenB r s α β * (r : Int)) := by ac_rfl
  have e : (XGenN r s α β : Int) * (XGenA r s α β * (s : Int))
      + (XGenN r s α β : Int) * (XGenB r s α β * (r : Int))
      = (XGenN r s α β : Int) * (XGenN r s α β : Int) := by rw [← Int.mul_add, q]
  omega

/-- `(1+n)(B−A) + (A²−B²)(r+s) = 0` (the `swap row1` `.k` identity). -/
theorem XGen_id2 (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hrs : s < r) :
    (1 + (XGenN r s α β : Int)) * (XGenB r s α β - XGenA r s α β)
      + (XGenA r s α β * XGenA r s α β - XGenB r s α β * XGenB r s α β) * ((r : Int) + (s : Int))
      = 0 := by
  have p := XGen_Ar_Bs r s α β hαβ; have q := XGen_As_Br r s α β hrs
  have apb : (XGenA r s α β + XGenB r s α β) * ((r : Int) + (s : Int))
      = 1 + (XGenN r s α β : Int) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have ds : XGenA r s α β * XGenA r s α β - XGenB r s α β * XGenB r s α β
      = (XGenA r s α β - XGenB r s α β) * (XGenA r s α β + XGenB r s α β) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hab : XGenA r s α β * XGenB r s α β = XGenB r s α β * XGenA r s α β := by ac_rfl
    omega
  rw [ds, Int.mul_assoc, apb, Int.mul_sub]
  have c : (XGenA r s α β - XGenB r s α β) * (1 + (XGenN r s α β : Int))
      = (1 + (XGenN r s α β : Int)) * (XGenA r s α β - XGenB r s α β) := by ac_rfl
  rw [c, Int.mul_sub]; omega

/-- `d(B−A) − n(r+s) = −(r+s)` (the `swap row2` `.k` identity). -/
theorem XGen_id3 (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hrs : s < r) :
    (XGenD r s : Int) * (XGenB r s α β - XGenA r s α β)
      - (XGenN r s α β : Int) * ((r : Int) + (s : Int)) = -((r : Int) + (s : Int)) := by
  have ad := XGen_A_mul_d r s α β hαβ hrs; have bd := XGen_B_mul_d r s α β hαβ hrs
  have s3 : (XGenD r s : Int) * (XGenB r s α β - XGenA r s α β)
      = XGenB r s α β * (XGenD r s : Int) - XGenA r s α β * (XGenD r s : Int) := by
    rw [Int.mul_sub]; congr 1 <;> ac_rfl
  rw [s3, bd, ad, Int.mul_add]
  have a1 : (XGenN r s α β : Int) * (r : Int) = (r : Int) * (XGenN r s α β : Int) := by ac_rfl
  have a2 : (XGenN r s α β : Int) * (s : Int) = (s : Int) * (XGenN r s α β : Int) := by ac_rfl
  omega

/-- **General X is σ-stable.** For ANY rhombus shape `(r,s)` (Bézout pair
`α,β`), the `a↔c` swap fixes the lattice. The `memN` checks reduce — via
the cocycle-vanishes-mod-c bridges and `XGen_id1`/`id2`/`id3` — to the
proven identities. Stage 2b. -/
theorem isXB_XShapeGen (c r s i : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hrs : s < r) (hc : 0 < c) :
    IsXB (XShapeGen c r s i α β hαβ hrs hc) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  rw [isXB_iff_rows]
  refine ⟨⟨(XGenN r s α β:Int), XGenA r s α β*XGenA r s α β - XGenB r s α β*XGenB r s α β,
      ?g1, ?g2, ?g3⟩, ⟨(XGenD r s:Int), -(XGenN r s α β:Int), ?g4, ?g5, ?g6⟩⟩
  case g1 => simp only [XShapeGen, row1H, frameH, Int.natCast_mul]; ac_rfl
  case g4 => simp only [XShapeGen, row2H, frameH, Int.natCast_mul]; ac_rfl
  case g2 =>
    simp only [XShapeGen, row1H, frameH, Int.natCast_mul]
    have id1 := XGen_id1 r s α β hαβ hrs
    have key : (XGenN r s α β:Int)*((c:Int)*(XGenN r s α β:Int))
        + (XGenA r s α β*XGenA r s α β - XGenB r s α β*XGenB r s α β)*((c:Int)*(XGenD r s:Int))
        = (c:Int)*((XGenN r s α β:Int)*(XGenN r s α β:Int)
          + (XGenA r s α β*XGenA r s α β - XGenB r s α β*XGenB r s α β)*(XGenD r s:Int)) := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    rw [key, id1, Int.mul_one]
  case g5 =>
    simp only [XShapeGen, row2H, frameH, Int.natCast_mul]
    rw [Int.neg_mul]
    have h : (XGenD r s:Int)*((c:Int)*(XGenN r s α β:Int))
        = (XGenN r s α β:Int)*((c:Int)*(XGenD r s:Int)) := by ac_rfl
    omega
  case g3 =>
    simp only [XShapeGen, row1H, frameH, Int.natCast_mul]
    have hb1 := intToFinP_dvd_sub c ((XGenB r s α β - XGenA r s α β)*(i:Int))
    have hb2 := intToFinP_dvd_sub c (((r:Int)+(s:Int))*(i:Int))
    have id2 := XGen_id2 r s α β hαβ hrs
    generalize ht1 : ((intToFinP c ((XGenB r s α β - XGenA r s α β)*(i:Int))).val : Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c (((r:Int)+(s:Int))*(i:Int))).val : Int) = t2 at hb2 ⊢
    have d1 := dvd_mul_left' hb1 (1 + (XGenN r s α β:Int))
    have d2 := dvd_mul_left' hb2 (XGenA r s α β*XGenA r s α β - XGenB r s α β*XGenB r s α β)
    have hsum := Int.dvd_add d1 d2
    have heq : (1 + (XGenN r s α β:Int))*(t1 - (XGenB r s α β - XGenA r s α β)*(i:Int))
        + (XGenA r s α β*XGenA r s α β - XGenB r s α β*XGenB r s α β)*(t2 - ((r:Int)+(s:Int))*(i:Int))
        = ((1 + (XGenN r s α β:Int))*t1 + (XGenA r s α β*XGenA r s α β - XGenB r s α β*XGenB r s α β)*t2)
          - (i:Int)*((1 + (XGenN r s α β:Int))*(XGenB r s α β - XGenA r s α β)
            + (XGenA r s α β*XGenA r s α β - XGenB r s α β*XGenB r s α β)*((r:Int)+(s:Int))) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
      have m1 : (1 + (XGenN r s α β:Int))*((XGenB r s α β - XGenA r s α β)*(i:Int))
          = (i:Int)*((1 + (XGenN r s α β:Int))*(XGenB r s α β - XGenA r s α β)) := by ac_rfl
      have m2 : (XGenA r s α β*XGenA r s α β - XGenB r s α β*XGenB r s α β)*(((r:Int)+(s:Int))*(i:Int))
          = (i:Int)*((XGenA r s α β*XGenA r s α β - XGenB r s α β*XGenB r s α β)*((r:Int)+(s:Int))) := by ac_rfl
      omega
    rw [heq, id2, Int.mul_zero, Int.sub_zero] at hsum
    have hcc2 : (c:Int) ∣ (c:Int)*((c:Int)*(XGenN r s α β:Int)) := ⟨(c:Int)*(XGenN r s α β:Int), by ac_rfl⟩
    have hE : (c:Int)*((c:Int)*(XGenN r s α β:Int)) - t1 - ((XGenN r s α β:Int)*t1
          + (XGenA r s α β*XGenA r s α β - XGenB r s α β*XGenB r s α β)*t2)
        = (c:Int)*((c:Int)*(XGenN r s α β:Int))
          - ((1 + (XGenN r s α β:Int))*t1 + (XGenA r s α β*XGenA r s α β - XGenB r s α β*XGenB r s α β)*t2) := by
      have m3 : (1 + (XGenN r s α β:Int))*t1 = t1 + (XGenN r s α β:Int)*t1 := by rw [Int.add_mul, Int.one_mul]
      omega
    rw [hE]; exact Int.dvd_sub hcc2 hsum
  case g6 =>
    simp only [XShapeGen, row2H, frameH, Int.natCast_mul]
    have hb1 := intToFinP_dvd_sub c ((XGenB r s α β - XGenA r s α β)*(i:Int))
    have hb2 := intToFinP_dvd_sub c (((r:Int)+(s:Int))*(i:Int))
    have id3 := XGen_id3 r s α β hαβ hrs
    generalize ht1 : ((intToFinP c ((XGenB r s α β - XGenA r s α β)*(i:Int))).val : Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c (((r:Int)+(s:Int))*(i:Int))).val : Int) = t2 at hb2 ⊢
    have d1 := dvd_mul_left' hb2 ((XGenN r s α β:Int) - 1)
    have d2 := dvd_mul_left' hb1 (XGenD r s:Int)
    have hsum := Int.dvd_sub d1 d2
    have heq : ((XGenN r s α β:Int) - 1)*(t2 - ((r:Int)+(s:Int))*(i:Int))
        - (XGenD r s:Int)*(t1 - (XGenB r s α β - XGenA r s α β)*(i:Int))
        = (((XGenN r s α β:Int) - 1)*t2 - (XGenD r s:Int)*t1)
          - (i:Int)*(((XGenN r s α β:Int) - 1)*((r:Int)+(s:Int)) - (XGenD r s:Int)*(XGenB r s α β - XGenA r s α β)) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have m1 : ((XGenN r s α β:Int) - 1)*(((r:Int)+(s:Int))*(i:Int))
          = (i:Int)*(((XGenN r s α β:Int) - 1)*((r:Int)+(s:Int))) := by ac_rfl
      have m2 : (XGenD r s:Int)*((XGenB r s α β - XGenA r s α β)*(i:Int))
          = (i:Int)*((XGenD r s:Int)*(XGenB r s α β - XGenA r s α β)) := by ac_rfl
      omega
    have hid : ((XGenN r s α β:Int) - 1)*((r:Int)+(s:Int)) - (XGenD r s:Int)*(XGenB r s α β - XGenA r s α β) = 0 := by
      rw [Int.sub_mul, Int.one_mul]; omega
    rw [heq, hid, Int.mul_zero, Int.sub_zero] at hsum
    have hE : (0:Int)*((c:Int)*(XGenD r s:Int)) - t2 - ((XGenD r s:Int)*t1 + (-(XGenN r s α β:Int))*t2)
        = ((XGenN r s α β:Int) - 1)*t2 - (XGenD r s:Int)*t1 := by
      have m3 : ((XGenN r s α β:Int) - 1)*t2 = (XGenN r s α β:Int)*t2 - t2 := by rw [Int.sub_mul, Int.one_mul]
      rw [Int.neg_mul]; omega
    rw [hE]; exact hsum

/-! ### Stages 3–4 — the twist condition and the classification. -/

/-- **General X: `a↔A`-symmetric iff `c ∣ 2i`.** (Via the identity
`s(B−A) + A(r+s) = 1`, from `Ar+Bs=1`.) -/
theorem noTwist_XShapeGen_iff (c r s i : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hrs : s < r) (hc : 0 < c) :
    NoTwist (XShapeGen c r s i α β hαβ hrs hc) ↔ (c:Int) ∣ 2*(i:Int) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c ((XGenB r s α β - XGenA r s α β)*(i:Int))
  have hb2 := intToFinP_dvd_sub c (((r:Int)+(s:Int))*(i:Int))
  have hid : (s:Int)*(XGenB r s α β - XGenA r s α β) + XGenA r s α β*((r:Int)+(s:Int)) = 1 := by
    have p := XGen_Ar_Bs r s α β hαβ
    rw [Int.mul_sub, Int.mul_add]
    have m1 : (s:Int)*XGenB r s α β = XGenB r s α β*(s:Int) := by ac_rfl
    have m2 : (s:Int)*XGenA r s α β = XGenA r s α β*(s:Int) := by ac_rfl
    omega
  show (c:Int) ∣ 2*((intToFinP c ((XGenB r s α β - XGenA r s α β)*(i:Int))).val:Int)
      ∧ (c:Int) ∣ 2*((intToFinP c (((r:Int)+(s:Int))*(i:Int))).val:Int) ↔ _
  generalize ht1 : ((intToFinP c ((XGenB r s α β - XGenA r s α β)*(i:Int))).val:Int) = t1 at hb1 ⊢
  generalize ht2 : ((intToFinP c (((r:Int)+(s:Int))*(i:Int))).val:Int) = t2 at hb2 ⊢
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : (c:Int) ∣ 2*((XGenB r s α β - XGenA r s α β)*(i:Int)) := by
      have hb := dvd_mul_left' hb1 2
      have h := Int.dvd_sub h1 hb
      have heq : 2*t1 - 2*(t1 - (XGenB r s α β - XGenA r s α β)*(i:Int)) = 2*((XGenB r s α β - XGenA r s α β)*(i:Int)) := by omega
      rwa [heq] at h
    have e2 : (c:Int) ∣ 2*(((r:Int)+(s:Int))*(i:Int)) := by
      have hb := dvd_mul_left' hb2 2
      have h := Int.dvd_sub h2 hb
      have heq : 2*t2 - 2*(t2 - ((r:Int)+(s:Int))*(i:Int)) = 2*(((r:Int)+(s:Int))*(i:Int)) := by omega
      rwa [heq] at h
    have hsum := Int.dvd_add (dvd_mul_left' e1 (s:Int)) (dvd_mul_left' e2 (XGenA r s α β))
    have heqf : (s:Int)*(2*((XGenB r s α β - XGenA r s α β)*(i:Int))) + XGenA r s α β*(2*(((r:Int)+(s:Int))*(i:Int)))
        = 2*(i:Int)*((s:Int)*(XGenB r s α β - XGenA r s α β) + XGenA r s α β*((r:Int)+(s:Int))) := by
      rw [Int.mul_add]
      have n1 : (s:Int)*(2*((XGenB r s α β - XGenA r s α β)*(i:Int))) = 2*(i:Int)*((s:Int)*(XGenB r s α β - XGenA r s α β)) := by ac_rfl
      have n2 : XGenA r s α β*(2*(((r:Int)+(s:Int))*(i:Int))) = 2*(i:Int)*(XGenA r s α β*((r:Int)+(s:Int))) := by ac_rfl
      omega
    rw [heqf, hid, Int.mul_one] at hsum
    exact hsum
  · intro hi
    refine ⟨?_, ?_⟩
    · have hbr := dvd_mul_left' hb1 2
      have hBA : (c:Int) ∣ 2*((XGenB r s α β - XGenA r s α β)*(i:Int)) := by
        have h := dvd_mul_left' hi (XGenB r s α β - XGenA r s α β)
        have heq : (XGenB r s α β - XGenA r s α β)*(2*(i:Int)) = 2*((XGenB r s α β - XGenA r s α β)*(i:Int)) := by ac_rfl
        rwa [heq] at h
      have hsum := Int.dvd_add hbr hBA
      have heq : 2*(t1 - (XGenB r s α β - XGenA r s α β)*(i:Int)) + 2*((XGenB r s α β - XGenA r s α β)*(i:Int)) = 2*t1 := by omega
      rwa [heq] at hsum
    · have hbr := dvd_mul_left' hb2 2
      have hRS : (c:Int) ∣ 2*(((r:Int)+(s:Int))*(i:Int)) := by
        have h := dvd_mul_left' hi ((r:Int)+(s:Int))
        have heq : ((r:Int)+(s:Int))*(2*(i:Int)) = 2*(((r:Int)+(s:Int))*(i:Int)) := by ac_rfl
        rwa [heq] at h
      have hsum := Int.dvd_add hbr hRS
      have heq : 2*(t2 - ((r:Int)+(s:Int))*(i:Int)) + 2*(((r:Int)+(s:Int))*(i:Int)) = 2*t2 := by omega
      rwa [heq] at hsum

/-- **General X classification.** For modulus `c=3` or `c≥5` and any
rhombus shape `(r,s)`, the X-family graph is arc-transitive when `c∣2i`
and half-arc-transitive when `c∤2i`. -/
theorem XShapeGen_classify (c r s i : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hrs : s < r) (hc : 0 < c) (hm : c = 3 ∨ 5 ≤ c) :
    (((c:Int) ∣ 2*(i:Int)) → ArcTransitive (XShapeGen c r s i α β hαβ hrs hc)) ∧
    (¬ ((c:Int) ∣ 2*(i:Int)) → HalfTransitiveBlack (XShapeGen c r s i α β hαβ hrs hc)) := by
  have h3m : 3 ≤ (XShapeGen c r s i α β hαβ hrs hc).m := by
    rw [XShapeGen_m]; rcases hm with rfl | h5 <;> omega
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · exact arcTransitive_of_isXB_noTwist h3m (isXB_XShapeGen c r s i α β hαβ hrs hc)
      ((noTwist_XShapeGen_iff c r s i α β hαβ hrs hc).mpr hi)
  · have hsub : subholoBlack (XShapeGen c r s i α β hαβ hrs hc) :=
      subholo_of_m _ (by rw [XShapeGen_m]; exact hm)
    have hmove : IotaMovesN (XShapeGen c r s i α β hαβ hrs hc) := fun hstable =>
      hi ((noTwist_XShapeGen_iff c r s i α β hαβ hrs hc).mp ((noTwist_iff_iotaStable _).mpr hstable))
    exact halfTransitive_of_isXB_twist h3m hsub (isXB_XShapeGen c r s i α β hαβ hrs hc) hmove

/-! ### The general rectangular B family. -/

/-- `D = 2rs` — the plane-lattice index factor for the rectangular B family;
`e22 = c·D`. -/
def BGenD (r s : Nat) : Nat := 2 * r * s

/-- `αr − βs` — the raw `e12/c` value before reduction mod `D = 2rs`. -/
def BGenQ (r s : Nat) (α β : Int) : Int := α * (r : Int) - β * (s : Int)

/-- `n = (αr−βs) mod D` — the reduced `e12/c`. -/
def BGenN (r s : Nat) (α β : Int) : Nat :=
  ((BGenQ r s α β).emod (BGenD r s : Nat)).toNat

/-- `k = (αr−βs) div D` — the e12-reduction quotient. -/
def BGenK (r s : Nat) (α β : Int) : Int :=
  (BGenQ r s α β).ediv (BGenD r s : Nat)

/-- `A = α − k·s` — the `g1` coefficient of row1 after e12-reduction. -/
def BGenA (r s : Nat) (α β : Int) : Int := α - BGenK r s α β * (s : Int)

/-- `B = β + k·r` — the `g2` coefficient of row1 after e12-reduction. -/
def BGenB (r s : Nat) (α β : Int) : Int := β + BGenK r s α β * (r : Int)

/-- `0 < 2rs` when `0 < s < r`. -/
theorem BGenD_pos {r s : Nat} (hs : 0 < s) (hrs : s < r) : 0 < BGenD r s := by
  unfold BGenD
  have hr : 0 < r := Nat.lt_trans hs hrs
  exact Nat.mul_pos (Nat.mul_pos (by omega) hr) hs

/-- The reduced `e12/c` is `< D`. -/
theorem BGenN_lt_D {r s : Nat} (α β : Int) (hs : 0 < s) (hrs : s < r) :
    BGenN r s α β < BGenD r s := by
  have hd : 0 < BGenD r s := BGenD_pos hs hrs
  have hdI : (0 : Int) < (BGenD r s : Int) := by exact_mod_cast hd
  have h1 : (BGenQ r s α β).emod (BGenD r s : Nat) < (BGenD r s : Int) :=
    Int.emod_lt_of_pos _ hdI
  have hne : (BGenD r s : Int) ≠ 0 := by omega
  have h0 : 0 ≤ (BGenQ r s α β).emod (BGenD r s : Nat) :=
    Int.emod_nonneg _ hne
  unfold BGenN
  rw [Int.toNat_lt h0]
  exact h1

/-- `BShapeGen c r s i τ α β` — the general rectangular census B shape
for `N = ⟨(cr,cr,τ),(cs,-cs,i),(0,0,c)⟩`, in HNF.  The strict general
rectangular packet uses `0 < s < r`; the square `(r,s)=(1,1)` is the older
`BShape`. -/
def BShapeGen (c r s i τ : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r)
    (hc : 0 < c) : Shape :=
  haveI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  { e11 := c
    e12 := c * BGenN r s α β
    e22 := c * BGenD r s
    m := c
    t1 := (intToFinP c (BGenA r s α β * (τ : Int) + BGenB r s α β * (i : Int))).val
    t2 := (intToFinP c ((s : Int) * (τ : Int) - (r : Int) * (i : Int))).val
    pos11 := hc
    pos22 := Nat.mul_pos hc (BGenD_pos hs hrs)
    posm := hc
    e12_lt := (Nat.mul_lt_mul_left hc).mpr (BGenN_lt_D α β hs hrs)
    t1_lt := (intToFinP c (BGenA r s α β * (τ : Int) + BGenB r s α β * (i : Int))).isLt
    t2_lt := (intToFinP c ((s : Int) * (τ : Int) - (r : Int) * (i : Int))).isLt
    dvd11 := Nat.dvd_refl c
    dvd12 := ⟨BGenN r s α β, rfl⟩
    dvd22 := ⟨BGenD r s, rfl⟩ }

@[simp] theorem BShapeGen_m (c r s i τ : Nat) (α β : Int) (h) (hs) (hrs) (hc) :
    (BShapeGen c r s i τ α β h hs hrs hc).m = c := rfl
@[simp] theorem BShapeGen_e11 (c r s i τ : Nat) (α β : Int) (h) (hs) (hrs) (hc) :
    (BShapeGen c r s i τ α β h hs hrs hc).e11 = c := rfl
@[simp] theorem BShapeGen_e12 (c r s i τ : Nat) (α β : Int) (h) (hs) (hrs) (hc) :
    (BShapeGen c r s i τ α β h hs hrs hc).e12 = c * BGenN r s α β := rfl
@[simp] theorem BShapeGen_e22 (c r s i τ : Nat) (α β : Int) (h) (hs) (hrs) (hc) :
    (BShapeGen c r s i τ α β h hs hrs hc).e22 = c * BGenD r s := rfl

/-! ### The MIRROR rectangular B family (the swapped root `D − N`).

`BShapeGen` only realizes one of the two B orientations: its slope is `N`,
but the σ-stable shape whose exact gcds come in the other order has slope
`D − N`. The reflected generator lattice `g1M=⟨cr,−cr,τ⟩, g2M=⟨cs,cs,i⟩`
gives that complementary slope. (Codex architect, 20260614-borient.) -/

/-- `NM = (−(αr−βs)) mod D` — the mirror slope, equal to `D − N` when
`1 ≤ N` (the only case the exhaustion meets). -/
def BGenNMirror (r s : Nat) (α β : Int) : Nat :=
  ((-(BGenQ r s α β)).emod (BGenD r s : Nat)).toNat

/-- The mirror slope is `< D`. -/
theorem BGenNMirror_lt_D {r s : Nat} (α β : Int) (hs : 0 < s) (hrs : s < r) :
    BGenNMirror r s α β < BGenD r s := by
  have hd : 0 < BGenD r s := BGenD_pos hs hrs
  have hdI : (0 : Int) < (BGenD r s : Int) := by exact_mod_cast hd
  have h1 : (-(BGenQ r s α β)).emod (BGenD r s : Nat) < (BGenD r s : Int) :=
    Int.emod_lt_of_pos _ hdI
  have hne : (BGenD r s : Int) ≠ 0 := by omega
  have h0 : 0 ≤ (-(BGenQ r s α β)).emod (BGenD r s : Nat) := Int.emod_nonneg _ hne
  unfold BGenNMirror
  rw [Int.toNat_lt h0]; exact h1

/-- The mirror rectangular census B shape (reflected generators
`⟨cr,−cr,τ⟩, ⟨cs,cs,i⟩, ⟨0,0,c⟩`), slope `D − N`, in HNF. -/
def BShapeGenMirror (c r s i τ : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r)
    (hc : 0 < c) : Shape :=
  haveI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  { e11 := c
    e12 := c * BGenNMirror r s α β
    e22 := c * BGenD r s
    m := c
    t1 := (intToFinP c ((BGenA r s α β - (s : Int)) * (τ : Int)
            + (BGenB r s α β + (r : Int)) * (i : Int))).val
    t2 := (intToFinP c ((r : Int) * (i : Int) - (s : Int) * (τ : Int))).val
    pos11 := hc
    pos22 := Nat.mul_pos hc (BGenD_pos hs hrs)
    posm := hc
    e12_lt := (Nat.mul_lt_mul_left hc).mpr (BGenNMirror_lt_D α β hs hrs)
    t1_lt := (intToFinP c ((BGenA r s α β - (s : Int)) * (τ : Int)
            + (BGenB r s α β + (r : Int)) * (i : Int))).isLt
    t2_lt := (intToFinP c ((r : Int) * (i : Int) - (s : Int) * (τ : Int))).isLt
    dvd11 := Nat.dvd_refl c
    dvd12 := ⟨BGenNMirror r s α β, rfl⟩
    dvd22 := ⟨BGenD r s, rfl⟩ }

@[simp] theorem BShapeGenMirror_m (c r s i τ : Nat) (α β : Int) (h) (hs) (hrs) (hc) :
    (BShapeGenMirror c r s i τ α β h hs hrs hc).m = c := rfl
@[simp] theorem BShapeGenMirror_e11 (c r s i τ : Nat) (α β : Int) (h) (hs) (hrs) (hc) :
    (BShapeGenMirror c r s i τ α β h hs hrs hc).e11 = c := rfl
@[simp] theorem BShapeGenMirror_e12 (c r s i τ : Nat) (α β : Int) (h) (hs) (hrs) (hc) :
    (BShapeGenMirror c r s i τ α β h hs hrs hc).e12 = c * BGenNMirror r s α β := rfl
@[simp] theorem BShapeGenMirror_e22 (c r s i τ : Nat) (α β : Int) (h) (hs) (hrs) (hc) :
    (BShapeGenMirror c r s i τ α β h hs hrs hc).e22 = c * BGenD r s := rfl

/-- The mirror slope is the complement: `BGenNMirror = D − N` (when `1 ≤ N`,
the only case the exhaustion meets; for `N = 0` both `N` and `NM` are `0`). -/
theorem BGenNMirror_eq {r s : Nat} (α β : Int) (hs : 0 < s) (hrs : s < r)
    (h1 : 1 ≤ BGenN r s α β) :
    BGenNMirror r s α β = BGenD r s - BGenN r s α β := by
  have hdne : (BGenD r s : Int) ≠ 0 := by have := BGenD_pos hs hrs; omega
  have hnnN : 0 ≤ (BGenQ r s α β).emod (BGenD r s : Int) := Int.emod_nonneg _ hdne
  have hnnNM : 0 ≤ (-(BGenQ r s α β)).emod (BGenD r s : Int) := Int.emod_nonneg _ hdne
  have hN : (BGenN r s α β : Int) = (BGenQ r s α β).emod (BGenD r s : Int) := by
    unfold BGenN; rw [Int.toNat_of_nonneg hnnN]
  have hNM : (BGenNMirror r s α β : Int) = (-(BGenQ r s α β)).emod (BGenD r s : Int) := by
    unfold BGenNMirror; rw [Int.toNat_of_nonneg hnnNM]
  have hNlt : BGenN r s α β < BGenD r s := BGenN_lt_D α β hs hrs
  have hNMlt : BGenNMirror r s α β < BGenD r s := BGenNMirror_lt_D α β hs hrs
  have hdvd : (BGenD r s : Int) ∣ ((BGenNMirror r s α β : Int) + (BGenN r s α β : Int)) := by
    rw [hN, hNM]
    have e1 : (-(BGenQ r s α β)).emod (BGenD r s : Int)
        = -(BGenQ r s α β) - (BGenD r s : Int) * ((-(BGenQ r s α β)).ediv (BGenD r s : Int)) :=
      Int.emod_def _ _
    have e2 : (BGenQ r s α β).emod (BGenD r s : Int)
        = (BGenQ r s α β) - (BGenD r s : Int) * ((BGenQ r s α β).ediv (BGenD r s : Int)) :=
      Int.emod_def _ _
    refine ⟨-((-(BGenQ r s α β)).ediv (BGenD r s : Int) + (BGenQ r s α β).ediv (BGenD r s : Int)), ?_⟩
    rw [e1, e2, Int.mul_neg, Int.mul_add]; omega
  have hD0 : (0 : Int) ≤ (BGenD r s : Int) := by have := BGenD_pos hs hrs; exact_mod_cast Nat.zero_le _
  have hNMltI : (BGenNMirror r s α β : Int) < (BGenD r s : Int) := by exact_mod_cast hNMlt
  have hNltI : (BGenN r s α β : Int) < (BGenD r s : Int) := by exact_mod_cast hNlt
  have h1I : (1 : Int) ≤ (BGenN r s α β : Int) := by exact_mod_cast h1
  have hNM0 : (0 : Int) ≤ (BGenNMirror r s α β : Int) := by exact_mod_cast Nat.zero_le _
  obtain ⟨k, hk⟩ := hdvd
  have hlo : (1 : Int) ≤ (BGenD r s : Int) * k := by rw [← hk]; omega
  have hhi : (BGenD r s : Int) * k < 2 * (BGenD r s : Int) := by rw [← hk]; omega
  have hk1 : k = 1 := by
    rcases (by omega : k ≤ 0 ∨ k = 1 ∨ 2 ≤ k) with hkle | hk1 | hk2
    · have hle : (BGenD r s : Int) * k ≤ (BGenD r s : Int) * 0 :=
        Int.mul_le_mul_of_nonneg_left hkle hD0
      rw [Int.mul_zero] at hle; omega
    · exact hk1
    · have hge : (BGenD r s : Int) * 2 ≤ (BGenD r s : Int) * k :=
        Int.mul_le_mul_of_nonneg_left hk2 hD0
      have hcomm : (BGenD r s : Int) * 2 = 2 * (BGenD r s : Int) := by ac_rfl
      omega
  rw [hk1, Int.mul_one] at hk
  omega

/-- `↑(2rs) = 2·↑r·↑s`. -/
theorem BGen_cast_d (r s : Nat) : ((BGenD r s : Nat) : Int) = 2 * (r : Int) * (s : Int) := by
  unfold BGenD; exact_mod_cast rfl

/-- `A·r + B·s = 1` — the Bézout relation survives e12-reduction. -/
theorem BGen_Ar_Bs (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1) :
    BGenA r s α β * (r : Int) + BGenB r s α β * (s : Int) = 1 := by
  unfold BGenA BGenB
  rw [Int.sub_mul, Int.add_mul]
  have h1 : BGenK r s α β * (s : Int) * (r : Int)
      = BGenK r s α β * (r : Int) * (s : Int) := by ac_rfl
  rw [h1]; omega

/-- `A·r − B·s = n` — the reduced `e12/c`. -/
theorem BGen_Ar_sub_Bs (r s : Nat) (α β : Int) (hs : 0 < s) (hrs : s < r) :
    BGenA r s α β * (r : Int) - BGenB r s α β * (s : Int) = (BGenN r s α β : Int) := by
  have hnn : 0 ≤ (BGenQ r s α β).emod (BGenD r s : Int) :=
    Int.emod_nonneg _ (by have := BGenD_pos hs hrs; omega)
  have hn : ((BGenN r s α β : Nat) : Int) = (BGenQ r s α β).emod (BGenD r s : Int) := by
    unfold BGenN; rw [Int.toNat_of_nonneg hnn]
  have hmod : (BGenQ r s α β).emod (BGenD r s : Int)
      = BGenQ r s α β - (BGenD r s : Int) * BGenK r s α β := Int.emod_def _ _
  rw [hn, hmod]; unfold BGenA BGenB BGenQ; rw [BGen_cast_d r s]
  rw [Int.sub_mul, Int.add_mul]
  have c1 : BGenK r s α β * (s : Int) * (r : Int)
      = (r : Int) * (s : Int) * BGenK r s α β := by ac_rfl
  have c2 : BGenK r s α β * (r : Int) * (s : Int)
      = (r : Int) * (s : Int) * BGenK r s α β := by ac_rfl
  have c3 : 2 * (r : Int) * (s : Int) * BGenK r s α β
      = 2 * ((r : Int) * (s : Int) * BGenK r s α β) := by ac_rfl
  rw [c1, c2, c3]; omega

/-- `1 − n² = 2AB·D` (the `swap row1` `.j` identity). -/
theorem BGen_id1 (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r) :
    (BGenN r s α β : Int) * (BGenN r s α β : Int)
      + (2 * BGenA r s α β * BGenB r s α β) * (BGenD r s : Int) = 1 := by
  have p := BGen_Ar_Bs r s α β hαβ
  have q := BGen_Ar_sub_Bs r s α β hs hrs
  rw [BGen_cast_d r s]
  have hsquares : (BGenA r s α β * (r : Int) + BGenB r s α β * (s : Int)) *
        (BGenA r s α β * (r : Int) + BGenB r s α β * (s : Int))
      - (BGenA r s α β * (r : Int) - BGenB r s α β * (s : Int)) *
        (BGenA r s α β * (r : Int) - BGenB r s α β * (s : Int))
      = (2 * BGenA r s α β * BGenB r s α β) * (2 * (r : Int) * (s : Int)) := by
    rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have h1 : BGenB r s α β * (s : Int) * (BGenA r s α β * (r : Int))
        = BGenA r s α β * BGenB r s α β * (r : Int) * (s : Int) := by ac_rfl
    have h2 : BGenA r s α β * (r : Int) * (BGenB r s α β * (s : Int))
        = BGenA r s α β * BGenB r s α β * (r : Int) * (s : Int) := by ac_rfl
    have h3 : 2 * BGenA r s α β * BGenB r s α β * (2 * (r : Int) * (s : Int))
        = (2 : Int) * 2 * (BGenA r s α β * BGenB r s α β * (r : Int) * (s : Int)) := by ac_rfl
    have h4 : (2 : Int) * 2 * (BGenA r s α β * BGenB r s α β * (r : Int) * (s : Int))
        = 4 * (BGenA r s α β * BGenB r s α β * (r : Int) * (s : Int)) := by omega
    rw [h1, h2, h3, h4]
    omega
  have hp2 := congrArg (fun x => x * x) p
  have hq2 := congrArg (fun x => x * x) q
  have hpq : 1 - (BGenN r s α β : Int) * (BGenN r s α β : Int)
      = (2 * BGenA r s α β * BGenB r s α β) * (2 * (r : Int) * (s : Int)) := by
    have hpv : (BGenA r s α β * (r : Int) + BGenB r s α β * (s : Int)) *
          (BGenA r s α β * (r : Int) + BGenB r s α β * (s : Int)) = 1 := by
      rw [p]; omega
    have hqv : (BGenA r s α β * (r : Int) - BGenB r s α β * (s : Int)) *
          (BGenA r s α β * (r : Int) - BGenB r s α β * (s : Int))
        = (BGenN r s α β : Int) * (BGenN r s α β : Int) := by
      rw [q]
    omega
  omega

/-- `B(1+n) − 2ABr = 0`; the `i` part of the `swap row1` central identity. -/
theorem BGen_id2_i (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r) :
    (1 + (BGenN r s α β : Int)) * BGenB r s α β
      - (2 * BGenA r s α β * BGenB r s α β) * (r : Int) = 0 := by
  have p := BGen_Ar_Bs r s α β hαβ
  have q := BGen_Ar_sub_Bs r s α β hs hrs
  have hn : 1 + (BGenN r s α β : Int) = 2 * (BGenA r s α β * (r : Int)) := by omega
  rw [hn]
  have h : (2 * (BGenA r s α β * (r : Int))) * BGenB r s α β
      = (2 * BGenA r s α β * BGenB r s α β) * (r : Int) := by ac_rfl
  rw [h]
  omega

/-- `A(1+n) + 2ABs = 2A`; the `τ` part of the `swap row1` central identity. -/
theorem BGen_id2_tau (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r) :
    (1 + (BGenN r s α β : Int)) * BGenA r s α β
      + (2 * BGenA r s α β * BGenB r s α β) * (s : Int) = 2 * BGenA r s α β := by
  have p := BGen_Ar_Bs r s α β hαβ
  have q := BGen_Ar_sub_Bs r s α β hs hrs
  have hn : 1 + (BGenN r s α β : Int) = 2 * (BGenA r s α β * (r : Int)) := by omega
  rw [hn]
  have h : (2 * (BGenA r s α β * (r : Int))) * BGenA r s α β
        + (2 * BGenA r s α β * BGenB r s α β) * (s : Int)
      = 2 * BGenA r s α β * (BGenA r s α β * (r : Int) + BGenB r s α β * (s : Int)) := by
    rw [Int.mul_add]
    congr 1 <;> ac_rfl
  rw [h, p, Int.mul_one]

/-- The `i` part of the `swap row2` central identity cancels. -/
theorem BGen_id3_i (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r) :
    -((BGenN r s α β : Int) - 1) * (r : Int) - (BGenD r s : Int) * BGenB r s α β = 0 := by
  have q := BGen_Ar_sub_Bs r s α β hs hrs
  rw [BGen_cast_d r s]
  have p := BGen_Ar_Bs r s α β hαβ
  have hn : (BGenN r s α β : Int) - 1 = -2 * (BGenB r s α β * (s : Int)) := by omega
  rw [hn]
  have h : -(-2 * (BGenB r s α β * (s : Int))) * (r : Int)
        - 2 * (r : Int) * (s : Int) * BGenB r s α β = 0 := by
    have h1 : -(-2 * (BGenB r s α β * (s : Int))) * (r : Int)
        = 2 * (r : Int) * (s : Int) * BGenB r s α β := by
      have hneg : -(-2 * (BGenB r s α β * (s : Int))) = 2 * (BGenB r s α β * (s : Int)) := by omega
      rw [hneg]
      ac_rfl
    rw [h1]
    omega
  exact h

/-- The `τ` part of the `swap row2` central identity is `-2s`. -/
theorem BGen_id3_tau (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r) :
    ((BGenN r s α β : Int) - 1) * (s : Int) - (BGenD r s : Int) * BGenA r s α β = -2 * (s : Int) := by
  have q := BGen_Ar_sub_Bs r s α β hs hrs
  rw [BGen_cast_d r s]
  have p := BGen_Ar_Bs r s α β hαβ
  have hn : (BGenN r s α β : Int) - 1 = -2 * (BGenB r s α β * (s : Int)) := by omega
  rw [hn]
  have h : (-2 * (BGenB r s α β * (s : Int))) * (s : Int)
        - 2 * (r : Int) * (s : Int) * BGenA r s α β
      = -2 * (s : Int) * (BGenA r s α β * (r : Int) + BGenB r s α β * (s : Int)) := by
    rw [Int.mul_add]
    have h1 : (-2 * (s : Int)) * (BGenA r s α β * (r : Int))
        = -(2 * (r : Int) * (s : Int) * BGenA r s α β) := by
      rw [show (-2 * (s : Int)) = -(2 * (s : Int)) by omega, Int.neg_mul]
      have hcomm : (2 * (s : Int)) * (BGenA r s α β * (r : Int))
          = 2 * (r : Int) * (s : Int) * BGenA r s α β := by ac_rfl
      rw [hcomm]
    have h2 : (-2 * (s : Int)) * (BGenB r s α β * (s : Int))
        = -2 * (BGenB r s α β * (s : Int)) * (s : Int) := by ac_rfl
    rw [h1, h2]
    omega
  rw [h, p, Int.mul_one]

theorem BGen_row1_central (r s : Nat) (α β : Int) (τ i : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r) :
    (1 + (BGenN r s α β : Int)) * (BGenA r s α β * τ + BGenB r s α β * i)
      + (2 * BGenA r s α β * BGenB r s α β) * ((s : Int) * τ - (r : Int) * i)
      = 2 * BGenA r s α β * τ := by
  have ht := BGen_id2_tau r s α β hαβ hs hrs
  have hi := BGen_id2_i r s α β hαβ hs hrs
  generalize hm : (1 + (BGenN r s α β : Int)) = m at ht hi ⊢
  have collect : m * (BGenA r s α β * τ + BGenB r s α β * i)
        + (2 * BGenA r s α β * BGenB r s α β) * ((s : Int) * τ - (r : Int) * i)
      = (m * BGenA r s α β + (2 * BGenA r s α β * BGenB r s α β) * (s : Int)) * τ
        + (m * BGenB r s α β - (2 * BGenA r s α β * BGenB r s α β) * (r : Int)) * i := by
    rw [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
    have a1 : m * (BGenA r s α β * τ) = (m * BGenA r s α β) * τ := by ac_rfl
    have a2 : m * (BGenB r s α β * i) = (m * BGenB r s α β) * i := by ac_rfl
    have a3 : (2 * BGenA r s α β * BGenB r s α β) * ((s : Int) * τ)
        = ((2 * BGenA r s α β * BGenB r s α β) * (s : Int)) * τ := by ac_rfl
    have a4 : (2 * BGenA r s α β * BGenB r s α β) * ((r : Int) * i)
        = ((2 * BGenA r s α β * BGenB r s α β) * (r : Int)) * i := by ac_rfl
    rw [a1, a2, a3, a4]; omega
  rw [collect, ht, hi]; omega

theorem BGen_row2_central (r s : Nat) (α β : Int) (τ i : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r) :
    ((BGenN r s α β : Int) - 1) * ((s : Int) * τ - (r : Int) * i)
      - (BGenD r s : Int) * (BGenA r s α β * τ + BGenB r s α β * i)
      = -2 * (s : Int) * τ := by
  have ht := BGen_id3_tau r s α β hαβ hs hrs
  have hi := BGen_id3_i r s α β hαβ hs hrs
  generalize hm : ((BGenN r s α β : Int) - 1) = m at ht hi ⊢
  have collect : m * ((s : Int) * τ - (r : Int) * i)
        - (BGenD r s : Int) * (BGenA r s α β * τ + BGenB r s α β * i)
      = (m * (s : Int) - (BGenD r s : Int) * BGenA r s α β) * τ
        + (-m * (r : Int) - (BGenD r s : Int) * BGenB r s α β) * i := by
    rw [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.sub_mul]
    have a1 : m * ((s : Int) * τ) = (m * (s : Int)) * τ := by ac_rfl
    have a2 : m * ((r : Int) * i) = (m * (r : Int)) * i := by ac_rfl
    have a3 : (BGenD r s : Int) * (BGenA r s α β * τ) = ((BGenD r s : Int) * BGenA r s α β) * τ := by ac_rfl
    have a4 : (BGenD r s : Int) * (BGenB r s α β * i) = ((BGenD r s : Int) * BGenB r s α β) * i := by ac_rfl
    have a5 : (-m * (r : Int)) * i = -((m * (r : Int)) * i) := by rw [Int.neg_mul, Int.neg_mul]
    rw [a1, a2, a3, a4, a5]; omega
  rw [collect, ht, hi]; omega

theorem BGen_noTwist_combo (r s : Nat) (α β : Int) (τ i : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) :
    (s : Int) * (2 * (BGenA r s α β * τ + BGenB r s α β * i))
      - BGenA r s α β * (2 * ((s : Int) * τ - (r : Int) * i)) = 2 * i := by
  have p := BGen_Ar_Bs r s α β hαβ
  have hsplit :
      (s : Int) * (2 * (BGenA r s α β * τ + BGenB r s α β * i))
        - BGenA r s α β * (2 * ((s : Int) * τ - (r : Int) * i))
      = 2 * i * (BGenB r s α β * (s : Int) + BGenA r s α β * (r : Int)) := by
    have htwo1 : 2 * (BGenA r s α β * τ + BGenB r s α β * i)
        = 2 * (BGenA r s α β * τ) + 2 * (BGenB r s α β * i) := by rw [Int.mul_add]
    have htwo2 : 2 * ((s : Int) * τ - (r : Int) * i)
        = 2 * ((s : Int) * τ) - 2 * ((r : Int) * i) := by rw [Int.mul_sub]
    rw [htwo1, htwo2, Int.mul_add, Int.mul_sub]
    have h1 : (s : Int) * (2 * (BGenA r s α β * τ))
        = BGenA r s α β * (2 * ((s : Int) * τ)) := by ac_rfl
    have h2 : (s : Int) * (2 * (BGenB r s α β * i))
        = 2 * i * (BGenB r s α β * (s : Int)) := by ac_rfl
    have h3 : BGenA r s α β * (2 * ((r : Int) * i))
        = 2 * i * (BGenA r s α β * (r : Int)) := by ac_rfl
    rw [h1, h2, h3, Int.mul_add]
    omega
  have hp : BGenB r s α β * (s : Int) + BGenA r s α β * (r : Int) = 1 := by
    have hcomm : BGenB r s α β * (s : Int) + BGenA r s α β * (r : Int)
        = BGenA r s α β * (r : Int) + BGenB r s α β * (s : Int) := by omega
    rw [hcomm, p]
  rw [hsplit, hp, Int.mul_one]

/-- **General B is σ-stable iff `c ∣ 2τ` (forward direction supplied
separately below).** This is the constructive direction used by
classification. -/
theorem isXB_BShapeGen (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c)
    (hτ : (c : Int) ∣ 2 * (τ : Int)) :
    IsXB (BShapeGen c r s i τ α β hαβ hs hrs hc) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  rw [isXB_iff_rows]
  refine ⟨⟨(BGenN r s α β:Int), 2 * BGenA r s α β * BGenB r s α β,
      ?g1, ?g2, ?g3⟩, ⟨(BGenD r s:Int), -(BGenN r s α β:Int), ?g4, ?g5, ?g6⟩⟩
  case g1 => simp only [BShapeGen, row1H, frameH, Int.natCast_mul]; ac_rfl
  case g4 => simp only [BShapeGen, row2H, frameH, Int.natCast_mul]; ac_rfl
  case g2 =>
    simp only [BShapeGen, row1H, frameH, Int.natCast_mul]
    have id1 := BGen_id1 r s α β hαβ hs hrs
    have key : (BGenN r s α β:Int)*((c:Int)*(BGenN r s α β:Int))
        + (2 * BGenA r s α β * BGenB r s α β)*((c:Int)*(BGenD r s:Int))
        = (c:Int)*((BGenN r s α β:Int)*(BGenN r s α β:Int)
          + (2 * BGenA r s α β * BGenB r s α β)*(BGenD r s:Int)) := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    rw [key, id1, Int.mul_one]
  case g5 =>
    simp only [BShapeGen, row2H, frameH, Int.natCast_mul]
    rw [Int.neg_mul]
    have h : (BGenD r s:Int)*((c:Int)*(BGenN r s α β:Int))
        = (BGenN r s α β:Int)*((c:Int)*(BGenD r s:Int)) := by ac_rfl
    omega
  case g3 =>
    simp only [BShapeGen, row1H, frameH, Int.natCast_mul]
    have hb1 := intToFinP_dvd_sub c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))
    have hb2 := intToFinP_dvd_sub c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))
    generalize ht1 : ((intToFinP c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))).val : Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))).val : Int) = t2 at hb2 ⊢
    have d1 := dvd_mul_left' hb1 (1 + (BGenN r s α β:Int))
    have d2 := dvd_mul_left' hb2 (2 * BGenA r s α β * BGenB r s α β)
    have hsum := Int.dvd_add d1 d2
    have hτA : (c:Int) ∣ 2 * BGenA r s α β * (τ:Int) := by
      have h := dvd_mul_left' hτ (BGenA r s α β)
      have heq : BGenA r s α β * (2 * (τ:Int)) = 2 * BGenA r s α β * (τ:Int) := by ac_rfl
      rwa [heq] at h
    have heq : (1 + (BGenN r s α β:Int))*(t1 - (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)))
        + (2 * BGenA r s α β * BGenB r s α β)*(t2 - ((s:Int)*(τ:Int) - (r:Int)*(i:Int)))
        = ((1 + (BGenN r s α β:Int))*t1 + (2 * BGenA r s α β * BGenB r s α β)*t2)
          - (2 * BGenA r s α β * (τ:Int)) := by
      have hcent := BGen_row1_central r s α β (τ:Int) (i:Int) hαβ hs hrs
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub]
      rw [Int.mul_add, Int.mul_sub] at hcent
      omega
    rw [heq] at hsum
    have hcentral : (c:Int) ∣ ((1 + (BGenN r s α β:Int))*t1
        + (2 * BGenA r s α β * BGenB r s α β)*t2) := by
      have h := Int.dvd_add hsum hτA
      have hz : ((1 + (BGenN r s α β:Int))*t1 + (2 * BGenA r s α β * BGenB r s α β)*t2)
            - (2 * BGenA r s α β * (τ:Int)) + 2 * BGenA r s α β * (τ:Int)
          = ((1 + (BGenN r s α β:Int))*t1 + (2 * BGenA r s α β * BGenB r s α β)*t2) := by omega
      rwa [hz] at h
    have hE : (c:Int)*((c:Int)*(BGenN r s α β:Int)) - t1
          - ((BGenN r s α β:Int)*t1 + (2 * BGenA r s α β * BGenB r s α β)*t2)
        = (c:Int)*((c:Int)*(BGenN r s α β:Int))
          - ((1 + (BGenN r s α β:Int))*t1 + (2 * BGenA r s α β * BGenB r s α β)*t2) := by
      have m3 : (1 + (BGenN r s α β:Int))*t1 = t1 + (BGenN r s α β:Int)*t1 := by rw [Int.add_mul, Int.one_mul]
      omega
    have hcc : (c:Int) ∣ (c:Int)*((c:Int)*(BGenN r s α β:Int)) := ⟨(c:Int)*(BGenN r s α β:Int), by ac_rfl⟩
    rw [hE]; exact Int.dvd_sub hcc hcentral
  case g6 =>
    simp only [BShapeGen, row2H, frameH, Int.natCast_mul]
    have hb1 := intToFinP_dvd_sub c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))
    have hb2 := intToFinP_dvd_sub c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))
    generalize ht1 : ((intToFinP c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))).val : Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))).val : Int) = t2 at hb2 ⊢
    have d1 := dvd_mul_left' hb2 ((BGenN r s α β:Int) - 1)
    have d2 := dvd_mul_left' hb1 (BGenD r s:Int)
    have hsum := Int.dvd_sub d1 d2
    have hτs : (c:Int) ∣ -2 * (s:Int) * (τ:Int) := by
      have h := dvd_mul_left' hτ (-(s:Int))
      have heq : (-(s:Int)) * (2 * (τ:Int)) = -2 * (s:Int) * (τ:Int) := by
        rw [Int.neg_mul]
        have hcomm : (s:Int) * (2 * (τ:Int)) = 2 * (s:Int) * (τ:Int) := by ac_rfl
        rw [hcomm]
        rw [Int.neg_mul, Int.neg_mul]
      rwa [heq] at h
    have heq : ((BGenN r s α β:Int) - 1)*(t2 - ((s:Int)*(τ:Int) - (r:Int)*(i:Int)))
        - (BGenD r s:Int)*(t1 - (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)))
        = (((BGenN r s α β:Int) - 1)*t2 - (BGenD r s:Int)*t1)
          - (-2 * (s:Int) * (τ:Int)) := by
      have hcent := BGen_row2_central r s α β (τ:Int) (i:Int) hαβ hs hrs
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add]
      rw [Int.mul_sub, Int.mul_add] at hcent
      omega
    rw [heq] at hsum
    have hcentral : (c:Int) ∣ ((BGenN r s α β:Int) - 1)*t2 - (BGenD r s:Int)*t1 := by
      have h := Int.dvd_add hsum hτs
      have hz : (((BGenN r s α β:Int) - 1)*t2 - (BGenD r s:Int)*t1)
            - (-2 * (s:Int) * (τ:Int)) + -2 * (s:Int) * (τ:Int)
          = ((BGenN r s α β:Int) - 1)*t2 - (BGenD r s:Int)*t1 := by
        have hneg : -2 * (s:Int) * (τ:Int) = -(2 * (s:Int) * (τ:Int)) := by
          rw [Int.neg_mul, Int.neg_mul]
        rw [hneg]
        omega
      rwa [hz] at h
    have hE : (0:Int)*((c:Int)*(BGenD r s:Int)) - t2
          - ((BGenD r s:Int)*t1 + (-(BGenN r s α β:Int))*t2)
        = ((BGenN r s α β:Int) - 1)*t2 - (BGenD r s:Int)*t1 := by
      rw [Int.neg_mul]
      have m3 : ((BGenN r s α β:Int) - 1)*t2 = (BGenN r s α β:Int)*t2 - t2 := by rw [Int.sub_mul, Int.one_mul]
      omega
    rw [hE]; exact hcentral

/-- **Converse: general B σ-stable ⟹ `c ∣ 2τ`.** The two swap-row
memberships force `(a,b)=(N,2AB)` and `(a₂,b₂)=(D,−N)` (uniquely, from
the `.i`/`.j` constraints + `BGen_id1`); reducing the centrals mod c
(via `BGen_row1/row2_central` + the `intToFinP` bridges) yields `c ∣ 2Aτ`
and `c ∣ 2sτ`, and `r·(2Aτ) + B·(2sτ) = 2τ(Ar+Bs) = 2τ`. -/
theorem c_dvd_two_tau_of_isXB_BShapeGen (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c)
    (hXB : IsXB (BShapeGen c r s i τ α β hαβ hs hrs hc)) : (c:Int) ∣ 2*(τ:Int) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hcI : (0:Int) < (c:Int) := by exact_mod_cast hc
  have hb1 := intToFinP_dvd_sub c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))
  have hb2 := intToFinP_dvd_sub c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))
  have p := BGen_Ar_Bs r s α β hαβ
  have id1 := BGen_id1 r s α β hαβ hs hrs
  have hdpos : (0:Int) < (BGenD r s:Int) := by have := BGenD_pos hs hrs; exact_mod_cast this
  rw [isXB_iff_rows] at hXB
  obtain ⟨⟨a, b, hi, hj, hk⟩, ⟨a2, b2, hi2, hj2, hk2⟩⟩ := hXB
  simp only [BShapeGen, row1H, row2H, frameH, Int.natCast_mul] at hi hj hk hi2 hj2 hk2
  generalize ht1 : ((intToFinP c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))).val:Int) = t1 at hb1 hk hk2
  generalize ht2 : ((intToFinP c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))).val:Int) = t2 at hb2 hk hk2
  -- row1: force a = N
  have ha : a = (BGenN r s α β:Int) := by
    have hcN : (c:Int)*(BGenN r s α β:Int) = (BGenN r s α β:Int)*(c:Int) := by ac_rfl
    have h0 : (a - (BGenN r s α β:Int))*(c:Int) = 0 := by rw [Int.sub_mul]; omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · omega
    · omega
  subst ha
  -- row1: force b = 2AB (via bD = 1 − N² and BGen_id1)
  have hbD : b*(BGenD r s:Int) = 1 - (BGenN r s α β:Int)*(BGenN r s α β:Int) := by
    have hNc : (BGenN r s α β:Int)*((c:Int)*(BGenN r s α β:Int))
        = (c:Int)*((BGenN r s α β:Int)*(BGenN r s α β:Int)) := by ac_rfl
    have hbc : b*((c:Int)*(BGenD r s:Int)) = (c:Int)*(b*(BGenD r s:Int)) := by ac_rfl
    rw [hNc, hbc, ← Int.mul_add] at hj
    have h0 : (c:Int)*(1 - ((BGenN r s α β:Int)*(BGenN r s α β:Int) + b*(BGenD r s:Int))) = 0 := by
      rw [Int.mul_sub, Int.mul_one]; omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · omega
    · omega
  have hb2ab : b = 2*BGenA r s α β*BGenB r s α β := by
    have h0 : (b - 2*BGenA r s α β*BGenB r s α β)*(BGenD r s:Int) = 0 := by rw [Int.sub_mul]; omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · omega
    · omega
  subst hb2ab
  -- row1 central ⟹ c ∣ 2Aτ
  have h2A : (c:Int) ∣ 2*BGenA r s α β*(τ:Int) := by
    have hcc : (c:Int) ∣ (c:Int)*((c:Int)*(BGenN r s α β:Int)) := ⟨(c:Int)*(BGenN r s α β:Int), by ac_rfl⟩
    have hk' : (c:Int) ∣ ((1 + (BGenN r s α β:Int))*t1 + (2*BGenA r s α β*BGenB r s α β)*t2) := by
      have hd := Int.dvd_sub hcc hk
      have heq : (c:Int)*((c:Int)*(BGenN r s α β:Int))
            - ((c:Int)*((c:Int)*(BGenN r s α β:Int)) - t1
              - ((BGenN r s α β:Int)*t1 + (2*BGenA r s α β*BGenB r s α β)*t2))
          = (1 + (BGenN r s α β:Int))*t1 + (2*BGenA r s α β*BGenB r s α β)*t2 := by
        have m3 : (1 + (BGenN r s α β:Int))*t1 = t1 + (BGenN r s α β:Int)*t1 := by rw [Int.add_mul, Int.one_mul]
        omega
      rwa [heq] at hd
    have hbridge : (c:Int) ∣ ((1 + (BGenN r s α β:Int))*t1 + (2*BGenA r s α β*BGenB r s α β)*t2
        - 2*BGenA r s α β*(τ:Int)) := by
      have d1 := dvd_mul_left' hb1 (1 + (BGenN r s α β:Int))
      have d2 := dvd_mul_left' hb2 (2*BGenA r s α β*BGenB r s α β)
      have hsum := Int.dvd_add d1 d2
      have hcent := BGen_row1_central r s α β (τ:Int) (i:Int) hαβ hs hrs
      have heq : (1 + (BGenN r s α β:Int))*(t1 - (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)))
          + (2*BGenA r s α β*BGenB r s α β)*(t2 - ((s:Int)*(τ:Int) - (r:Int)*(i:Int)))
          = (1 + (BGenN r s α β:Int))*t1 + (2*BGenA r s α β*BGenB r s α β)*t2 - 2*BGenA r s α β*(τ:Int) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub]
        rw [Int.mul_add, Int.mul_sub] at hcent
        omega
      rwa [heq] at hsum
    have hd := Int.dvd_sub hk' hbridge
    have heq2 : (1 + (BGenN r s α β:Int))*t1 + (2*BGenA r s α β*BGenB r s α β)*t2
        - ((1 + (BGenN r s α β:Int))*t1 + (2*BGenA r s α β*BGenB r s α β)*t2 - 2*BGenA r s α β*(τ:Int))
        = 2*BGenA r s α β*(τ:Int) := by omega
    rwa [heq2] at hd
  -- row2: force a2 = D
  have ha2 : a2 = (BGenD r s:Int) := by
    have hcD : (c:Int)*(BGenD r s:Int) = (BGenD r s:Int)*(c:Int) := by ac_rfl
    have h0 : (a2 - (BGenD r s:Int))*(c:Int) = 0 := by rw [Int.sub_mul]; omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · omega
    · omega
  subst ha2
  -- row2: force b2 = −N
  have hb2N : b2 = -(BGenN r s α β:Int) := by
    have hDc : (BGenD r s:Int)*((c:Int)*(BGenN r s α β:Int))
        = ((c:Int)*(BGenD r s:Int))*(BGenN r s α β:Int) := by ac_rfl
    have hb2c : b2*((c:Int)*(BGenD r s:Int)) = ((c:Int)*(BGenD r s:Int))*b2 := by ac_rfl
    rw [hDc, hb2c, ← Int.mul_add] at hj2
    have h0 : ((c:Int)*(BGenD r s:Int))*((BGenN r s α β:Int) + b2) = 0 := by omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · exact absurd h (by have := Int.mul_pos hcI hdpos; omega)
    · omega
  subst hb2N
  -- row2 central ⟹ c ∣ 2sτ
  have h2s : (c:Int) ∣ 2*(s:Int)*(τ:Int) := by
    have hk2' : (c:Int) ∣ (((BGenN r s α β:Int) - 1)*t2 - (BGenD r s:Int)*t1) := by
      have heq : (0:Int)*((c:Int)*(BGenD r s:Int)) - t2 - ((BGenD r s:Int)*t1 + (-(BGenN r s α β:Int))*t2)
          = ((BGenN r s α β:Int) - 1)*t2 - (BGenD r s:Int)*t1 := by
        rw [Int.neg_mul]
        have m3 : ((BGenN r s α β:Int) - 1)*t2 = (BGenN r s α β:Int)*t2 - t2 := by rw [Int.sub_mul, Int.one_mul]
        omega
      rwa [heq] at hk2
    have hbridge : (c:Int) ∣ (((BGenN r s α β:Int) - 1)*t2 - (BGenD r s:Int)*t1 - (-2*(s:Int)*(τ:Int))) := by
      have d1 := dvd_mul_left' hb2 ((BGenN r s α β:Int) - 1)
      have d2 := dvd_mul_left' hb1 (BGenD r s:Int)
      have hsum := Int.dvd_sub d1 d2
      have hcent := BGen_row2_central r s α β (τ:Int) (i:Int) hαβ hs hrs
      have heq : ((BGenN r s α β:Int) - 1)*(t2 - ((s:Int)*(τ:Int) - (r:Int)*(i:Int)))
          - (BGenD r s:Int)*(t1 - (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)))
          = ((BGenN r s α β:Int) - 1)*t2 - (BGenD r s:Int)*t1 - (-2*(s:Int)*(τ:Int)) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add]
        rw [Int.mul_sub, Int.mul_add] at hcent
        omega
      rwa [heq] at hsum
    have hd := Int.dvd_sub hk2' hbridge
    have heq2 : ((BGenN r s α β:Int) - 1)*t2 - (BGenD r s:Int)*t1
        - (((BGenN r s α β:Int) - 1)*t2 - (BGenD r s:Int)*t1 - (-2*(s:Int)*(τ:Int)))
        = -2*(s:Int)*(τ:Int) := by omega
    rw [heq2] at hd
    have hneg : -2*(s:Int)*(τ:Int) = -(2*(s:Int)*(τ:Int)) := by rw [Int.neg_mul, Int.neg_mul]
    rw [hneg] at hd
    exact Int.dvd_neg.mp hd
  -- combine: c ∣ r·2Aτ + B·2sτ = 2τ
  have hfin := Int.dvd_add (dvd_mul_left' h2A (r:Int)) (dvd_mul_left' h2s (BGenB r s α β))
  have heq : (r:Int)*(2*BGenA r s α β*(τ:Int)) + BGenB r s α β*(2*(s:Int)*(τ:Int)) = 2*(τ:Int) := by
    have m1 : (r:Int)*(2*BGenA r s α β*(τ:Int)) = 2*(τ:Int)*(BGenA r s α β*(r:Int)) := by ac_rfl
    have m2 : BGenB r s α β*(2*(s:Int)*(τ:Int)) = 2*(τ:Int)*(BGenB r s α β*(s:Int)) := by ac_rfl
    rw [m1, m2, ← Int.mul_add, p, Int.mul_one]
  rwa [heq] at hfin

/-- **B is `a↔c`-symmetric IFF `c ∣ 2τ`** (general rectangular). -/
theorem isXB_BShapeGen_iff (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c) :
    IsXB (BShapeGen c r s i τ α β hαβ hs hrs hc) ↔ (c:Int) ∣ 2*(τ:Int) :=
  ⟨c_dvd_two_tau_of_isXB_BShapeGen c r s i τ α β hαβ hs hrs hc,
   isXB_BShapeGen c r s i τ α β hαβ hs hrs hc⟩

/-- **General B: `a↔A`-symmetric iff `c ∣ 2i`, assuming σ-stability
`c ∣ 2τ`.** -/
theorem noTwist_BShapeGen_iff (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c)
    (hτ : (c:Int) ∣ 2*(τ:Int)) :
    NoTwist (BShapeGen c r s i τ α β hαβ hs hrs hc) ↔ (c:Int) ∣ 2*(i:Int) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))
  have hb2 := intToFinP_dvd_sub c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))
  have p := BGen_Ar_Bs r s α β hαβ
  show (c:Int) ∣ 2*((intToFinP c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))).val:Int)
      ∧ (c:Int) ∣ 2*((intToFinP c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))).val:Int) ↔ _
  generalize ht1 : ((intToFinP c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))).val:Int) = t1 at hb1 ⊢
  generalize ht2 : ((intToFinP c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))).val:Int) = t2 at hb2 ⊢
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : (c:Int) ∣ 2*(BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)) := by
      have hb := dvd_mul_left' hb1 2
      have h := Int.dvd_sub h1 hb
      have heq : 2*t1 - 2*(t1 - (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)))
          = 2*(BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)) := by omega
      rwa [heq] at h
    have e2 : (c:Int) ∣ 2*((s:Int)*(τ:Int) - (r:Int)*(i:Int)) := by
      have hb := dvd_mul_left' hb2 2
      have h := Int.dvd_sub h2 hb
      have heq : 2*t2 - 2*(t2 - ((s:Int)*(τ:Int) - (r:Int)*(i:Int)))
          = 2*((s:Int)*(τ:Int) - (r:Int)*(i:Int)) := by omega
      rwa [heq] at h
    have hs1 := dvd_mul_left' e1 (s:Int)
    have hA2 := dvd_mul_left' e2 (BGenA r s α β)
    have hsum := Int.dvd_sub hs1 hA2
    have heq : (s:Int)*(2*(BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)))
        - BGenA r s α β*(2*((s:Int)*(τ:Int) - (r:Int)*(i:Int)))
        = 2*(i:Int)*(BGenB r s α β*(s:Int) + BGenA r s α β*(r:Int)) := by
      have hcombo := BGen_noTwist_combo r s α β (τ:Int) (i:Int) hαβ
      have hp : BGenB r s α β*(s:Int) + BGenA r s α β*(r:Int) = 1 := by
        have p := BGen_Ar_Bs r s α β hαβ
        omega
      rw [hcombo, hp, Int.mul_one]
    rw [heq] at hsum
    have hpr : BGenB r s α β*(s:Int) + BGenA r s α β*(r:Int) = 1 := by
      have m1 : BGenB r s α β*(s:Int) = BGenB r s α β * (s:Int) := by ac_rfl
      have m2 : BGenA r s α β*(r:Int) = BGenA r s α β * (r:Int) := by ac_rfl
      omega
    rwa [hpr, Int.mul_one] at hsum
  · intro hi
    refine ⟨?_, ?_⟩
    · have hbr := dvd_mul_left' hb1 2
      have hraw : (c:Int) ∣ 2*(BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)) := by
        have hτA := dvd_mul_left' hτ (BGenA r s α β)
        have hiB := dvd_mul_left' hi (BGenB r s α β)
        have hsum := Int.dvd_add hτA hiB
        have heq : BGenA r s α β*(2*(τ:Int)) + BGenB r s α β*(2*(i:Int))
            = 2*(BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)) := by
          rw [Int.mul_add]; ac_rfl
        rwa [heq] at hsum
      have hsum := Int.dvd_add hbr hraw
      have heq : 2*(t1 - (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)))
          + 2*(BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)) = 2*t1 := by omega
      rwa [heq] at hsum
    · have hbr := dvd_mul_left' hb2 2
      have hraw : (c:Int) ∣ 2*((s:Int)*(τ:Int) - (r:Int)*(i:Int)) := by
        have hτs := dvd_mul_left' hτ (s:Int)
        have hir := dvd_mul_left' hi (-(r:Int))
        have hsum := Int.dvd_add hτs hir
        have heq : (s:Int)*(2*(τ:Int)) + (-(r:Int))*(2*(i:Int))
            = 2*((s:Int)*(τ:Int) - (r:Int)*(i:Int)) := by
          rw [Int.mul_sub]
          have h1 : (s:Int) * (2 * (τ:Int)) = 2 * ((s:Int) * (τ:Int)) := by ac_rfl
          have h2 : (-(r:Int)) * (2 * (i:Int)) = -(2 * ((r:Int) * (i:Int))) := by
            rw [Int.neg_mul]
            ac_rfl
          rw [h1, h2]
          omega
        rwa [heq] at hsum
      have hsum := Int.dvd_add hbr hraw
      have heq : 2*(t2 - ((s:Int)*(τ:Int) - (r:Int)*(i:Int)))
          + 2*((s:Int)*(τ:Int) - (r:Int)*(i:Int)) = 2*t2 := by omega
      rwa [heq] at hsum

/-- **General B classification.** Assuming `c ∣ 2τ` (σ-stability), for
`c=3` or `c≥5` the B-family graph is arc-transitive when `c∣2i` and
half-arc-transitive when `c∤2i`. -/
theorem BShapeGen_classify (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c)
    (hτ : (c:Int) ∣ 2*(τ:Int)) (hm : c = 3 ∨ 5 ≤ c) :
    (((c:Int) ∣ 2*(i:Int)) → ArcTransitive (BShapeGen c r s i τ α β hαβ hs hrs hc)) ∧
    (¬ ((c:Int) ∣ 2*(i:Int)) → HalfTransitiveBlack (BShapeGen c r s i τ α β hαβ hs hrs hc)) := by
  have h3m : 3 ≤ (BShapeGen c r s i τ α β hαβ hs hrs hc).m := by
    rw [BShapeGen_m]; rcases hm with rfl | h5 <;> omega
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · exact arcTransitive_of_isXB_noTwist h3m (isXB_BShapeGen c r s i τ α β hαβ hs hrs hc hτ)
      ((noTwist_BShapeGen_iff c r s i τ α β hαβ hs hrs hc hτ).mpr hi)
  · have hsub : subholoBlack (BShapeGen c r s i τ α β hαβ hs hrs hc) :=
      subholo_of_m _ (by rw [BShapeGen_m]; exact hm)
    have hmove : IotaMovesN (BShapeGen c r s i τ α β hαβ hs hrs hc) := fun hstable =>
      hi ((noTwist_BShapeGen_iff c r s i τ α β hαβ hs hrs hc hτ).mp ((noTwist_iff_iotaStable _).mpr hstable))
    exact halfTransitive_of_isXB_twist h3m hsub (isXB_BShapeGen c r s i τ α β hαβ hs hrs hc hτ) hmove


/-! ### The MIRROR rectangular B family API (σ-stability / twist / classify).

The reflection `y ↦ −y` swaps the two generators, so the mirror family's
σ-gate and twist-gate SWAP relative to the unsigned `BShapeGen`: under
`1 ≤ N` (so the slope is genuinely `NM = D − N`; at `N = 0` the row-`.j`
HNF equation `NM²+bD=1` is unsolvable, so the reflected lattice is not
σ-stable, and the degenerate slope is carried by the X family) the mirror
is σ-stable **when** `c ∣ 2i` (the constructive forward direction; the
converse is not stated here) and `a↔A`-symmetric (`NoTwist`) **iff**
`c ∣ 2τ`. Writing
`Am = A−s, Bm = B+r`: `Am·r+Bm·s = 1`, `Am·r−Bm·s = N−D = −NM`, whence
`1+NM = 2·Bm·s` and `NM−1 = −2·Am·r` — the two axes' roles swap.
(Codex G1/G3, 20260614-mirror-api.) -/

/-- `Am·r + Bm·s = 1` for the mirror coefficients `Am=A−s, Bm=B+r`. -/
theorem BGenM_Ar_Bs (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1) :
    (BGenA r s α β - (s : Int)) * (r : Int) + (BGenB r s α β + (r : Int)) * (s : Int) = 1 := by
  have p := BGen_Ar_Bs r s α β hαβ
  rw [Int.sub_mul, Int.add_mul]
  have hsr : (s : Int) * (r : Int) = (r : Int) * (s : Int) := by ac_rfl
  omega

/-- `Am·r − Bm·s = N − D` — the mirror's raw slope. -/
theorem BGenM_Ar_sub_Bs (r s : Nat) (α β : Int) (hs : 0 < s) (hrs : s < r) :
    (BGenA r s α β - (s : Int)) * (r : Int) - (BGenB r s α β + (r : Int)) * (s : Int)
      = (BGenN r s α β : Int) - (BGenD r s : Int) := by
  have q := BGen_Ar_sub_Bs r s α β hs hrs
  rw [BGen_cast_d r s, Int.sub_mul, Int.add_mul]
  have e1 : (s : Int) * (r : Int) = (r : Int) * (s : Int) := by ac_rfl
  have e2 : 2 * (r : Int) * (s : Int) = 2 * ((r : Int) * (s : Int)) := by ac_rfl
  omega

/-- `1 + NM = 2·Bm·s` (under `1 ≤ N`, so `NM = D − N`). -/
theorem BGenM_one_add (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1)
    (hs : 0 < s) (hrs : s < r) (hN1 : 1 ≤ BGenN r s α β) :
    1 + (BGenNMirror r s α β : Int) = 2 * (BGenB r s α β + (r : Int)) * (s : Int) := by
  have p := BGenM_Ar_Bs r s α β hαβ
  have q := BGenM_Ar_sub_Bs r s α β hs hrs
  have hNMI : (BGenNMirror r s α β : Int) = (BGenD r s : Int) - (BGenN r s α β : Int) := by
    rw [BGenNMirror_eq α β hs hrs hN1]; have := BGenN_lt_D α β hs hrs; omega
  have hb : 2 * (BGenB r s α β + (r : Int)) * (s : Int)
      = 2 * ((BGenB r s α β + (r : Int)) * (s : Int)) := by ac_rfl
  rw [hNMI]; omega

/-- `1 − NM = 2·Am·r` (i.e. `NM − 1 = −2·Am·r`, under `1 ≤ N`). -/
theorem BGenM_one_sub (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1)
    (hs : 0 < s) (hrs : s < r) (hN1 : 1 ≤ BGenN r s α β) :
    1 - (BGenNMirror r s α β : Int) = 2 * (BGenA r s α β - (s : Int)) * (r : Int) := by
  have p := BGenM_Ar_Bs r s α β hαβ
  have q := BGenM_Ar_sub_Bs r s α β hs hrs
  have hNMI : (BGenNMirror r s α β : Int) = (BGenD r s : Int) - (BGenN r s α β : Int) := by
    rw [BGenNMirror_eq α β hs hrs hN1]; have := BGenN_lt_D α β hs hrs; omega
  have hb : 2 * (BGenA r s α β - (s : Int)) * (r : Int)
      = 2 * ((BGenA r s α β - (s : Int)) * (r : Int)) := by ac_rfl
  rw [hNMI]; omega

/-- `NM² + 2·Am·Bm·D = 1` (the mirror `swap row1 .j` identity). -/
theorem BGenM_id1 (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1)
    (hs : 0 < s) (hrs : s < r) (hN1 : 1 ≤ BGenN r s α β) :
    (BGenNMirror r s α β : Int) * (BGenNMirror r s α β : Int)
      + (2 * (BGenA r s α β - (s : Int)) * (BGenB r s α β + (r : Int))) * (BGenD r s : Int) = 1 := by
  have p := BGenM_Ar_Bs r s α β hαβ
  have hNM2 : (BGenNMirror r s α β : Int)
      = (BGenB r s α β + (r : Int)) * (s : Int) - (BGenA r s α β - (s : Int)) * (r : Int) := by
    have q := BGenM_Ar_sub_Bs r s α β hs hrs
    have hNMI : (BGenNMirror r s α β : Int) = (BGenD r s : Int) - (BGenN r s α β : Int) := by
      rw [BGenNMirror_eq α β hs hrs hN1]; have := BGenN_lt_D α β hs hrs; omega
    omega
  rw [hNM2, BGen_cast_d r s]
  have hcross : (2 * (BGenA r s α β - (s : Int)) * (BGenB r s α β + (r : Int))) * (2 * (r : Int) * (s : Int))
      = 2 * 2 * (((BGenA r s α β - (s : Int)) * (r : Int)) * ((BGenB r s α β + (r : Int)) * (s : Int))) := by ac_rfl
  rw [hcross]
  generalize hP : (BGenA r s α β - (s : Int)) * (r : Int) = P at p ⊢
  generalize hQ : (BGenB r s α β + (r : Int)) * (s : Int) = Q at p ⊢
  have hexp : (Q - P) * (Q - P) + 2 * 2 * (P * Q) = (P + Q) * (P + Q) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
    have hpq : P * Q = Q * P := by ac_rfl
    omega
  rw [hexp, p, Int.mul_one]

/-- `(1+NM)·Am − 2·Am·Bm·s = 0` — the `τ` part of the mirror row1 central. -/
theorem BGenM_id2_tau (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1)
    (hs : 0 < s) (hrs : s < r) (hN1 : 1 ≤ BGenN r s α β) :
    (1 + (BGenNMirror r s α β : Int)) * (BGenA r s α β - (s : Int))
      - (2 * (BGenA r s α β - (s : Int)) * (BGenB r s α β + (r : Int))) * (s : Int) = 0 := by
  have hone := BGenM_one_add r s α β hαβ hs hrs hN1
  rw [hone]
  have h : (2 * (BGenB r s α β + (r : Int)) * (s : Int)) * (BGenA r s α β - (s : Int))
      = (2 * (BGenA r s α β - (s : Int)) * (BGenB r s α β + (r : Int))) * (s : Int) := by ac_rfl
  rw [h]; omega

/-- `(1+NM)·Bm + 2·Am·Bm·r = 2·Bm` — the `i` part of the mirror row1 central. -/
theorem BGenM_id2_i (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1)
    (hs : 0 < s) (hrs : s < r) (hN1 : 1 ≤ BGenN r s α β) :
    (1 + (BGenNMirror r s α β : Int)) * (BGenB r s α β + (r : Int))
      + (2 * (BGenA r s α β - (s : Int)) * (BGenB r s α β + (r : Int))) * (r : Int)
      = 2 * (BGenB r s α β + (r : Int)) := by
  have p := BGenM_Ar_Bs r s α β hαβ
  have hone := BGenM_one_add r s α β hαβ hs hrs hN1
  rw [hone]
  generalize hAm : (BGenA r s α β - (s : Int)) = Am at p ⊢
  generalize hBm : (BGenB r s α β + (r : Int)) = Bm at p ⊢
  have h : (2 * Bm * (s : Int)) * Bm + (2 * Am * Bm) * (r : Int)
      = 2 * Bm * (Am * (r : Int) + Bm * (s : Int)) := by
    rw [Int.mul_add]
    have e1 : (2 * Bm * (s : Int)) * Bm = 2 * Bm * (Bm * (s : Int)) := by ac_rfl
    have e2 : (2 * Am * Bm) * (r : Int) = 2 * Bm * (Am * (r : Int)) := by ac_rfl
    rw [e1, e2]; omega
  rw [h, p, Int.mul_one]

/-- `−(NM−1)·s − D·Am = 0` — the `τ` part of the mirror row2 central. -/
theorem BGenM_id3_tau (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1)
    (hs : 0 < s) (hrs : s < r) (hN1 : 1 ≤ BGenN r s α β) :
    -((BGenNMirror r s α β : Int) - 1) * (s : Int) - (BGenD r s : Int) * (BGenA r s α β - (s : Int)) = 0 := by
  have hsub := BGenM_one_sub r s α β hαβ hs hrs hN1
  rw [BGen_cast_d r s]
  have hnm : -((BGenNMirror r s α β : Int) - 1) = 2 * (BGenA r s α β - (s : Int)) * (r : Int) := by omega
  rw [hnm]
  have h : (2 * (BGenA r s α β - (s : Int)) * (r : Int)) * (s : Int)
      = (2 * (r : Int) * (s : Int)) * (BGenA r s α β - (s : Int)) := by ac_rfl
  rw [h]; omega

/-- `(NM−1)·r − D·Bm = −2r` — the `i` part of the mirror row2 central. -/
theorem BGenM_id3_i (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1)
    (hs : 0 < s) (hrs : s < r) (hN1 : 1 ≤ BGenN r s α β) :
    ((BGenNMirror r s α β : Int) - 1) * (r : Int) - (BGenD r s : Int) * (BGenB r s α β + (r : Int))
      = -2 * (r : Int) := by
  have p := BGenM_Ar_Bs r s α β hαβ
  have hsub := BGenM_one_sub r s α β hαβ hs hrs hN1
  rw [BGen_cast_d r s]
  generalize hAm : (BGenA r s α β - (s : Int)) = Am at p hsub ⊢
  generalize hBm : (BGenB r s α β + (r : Int)) = Bm at p ⊢
  have hr : (1 - (BGenNMirror r s α β : Int)) * (r : Int) = (2 * Am * (r : Int)) * (r : Int) := by rw [hsub]
  have hp2r : (2 * Am * (r : Int)) * (r : Int) + (2 * (r : Int) * (s : Int)) * Bm = 2 * (r : Int) := by
    have hfac : (2 * Am * (r : Int)) * (r : Int) + (2 * (r : Int) * (s : Int)) * Bm
        = 2 * (r : Int) * (Am * (r : Int) + Bm * (s : Int)) := by
      rw [Int.mul_add]
      have e1 : (2 * Am * (r : Int)) * (r : Int) = 2 * (r : Int) * (Am * (r : Int)) := by ac_rfl
      have e2 : (2 * (r : Int) * (s : Int)) * Bm = 2 * (r : Int) * (Bm * (s : Int)) := by ac_rfl
      rw [e1, e2]
    rw [hfac, p, Int.mul_one]
  have hflip : ((BGenNMirror r s α β : Int) - 1) * (r : Int)
      = -((1 - (BGenNMirror r s α β : Int)) * (r : Int)) := by
    rw [Int.sub_mul, Int.sub_mul, Int.one_mul]; omega
  rw [hflip, hr]; omega

/-- The mirror row1 central reduces to `2·Bm·i` (the `τ` part vanishes). -/
theorem BGenM_row1_central (r s : Nat) (α β : Int) (τ i : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r) (hN1 : 1 ≤ BGenN r s α β) :
    (1 + (BGenNMirror r s α β : Int)) * ((BGenA r s α β - (s : Int)) * τ + (BGenB r s α β + (r : Int)) * i)
      + (2 * (BGenA r s α β - (s : Int)) * (BGenB r s α β + (r : Int))) * ((r : Int) * i - (s : Int) * τ)
      = 2 * (BGenB r s α β + (r : Int)) * i := by
  have ht := BGenM_id2_tau r s α β hαβ hs hrs hN1
  have hi := BGenM_id2_i r s α β hαβ hs hrs hN1
  generalize hm : (1 + (BGenNMirror r s α β : Int)) = m at ht hi ⊢
  generalize hAm : (BGenA r s α β - (s : Int)) = Am at ht hi ⊢
  generalize hBm : (BGenB r s α β + (r : Int)) = Bm at ht hi ⊢
  have collect : m * (Am * τ + Bm * i) + (2 * Am * Bm) * ((r : Int) * i - (s : Int) * τ)
      = (m * Am - (2 * Am * Bm) * (s : Int)) * τ + (m * Bm + (2 * Am * Bm) * (r : Int)) * i := by
    rw [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
    have a1 : m * (Am * τ) = (m * Am) * τ := by ac_rfl
    have a2 : m * (Bm * i) = (m * Bm) * i := by ac_rfl
    have a3 : (2 * Am * Bm) * ((r : Int) * i) = ((2 * Am * Bm) * (r : Int)) * i := by ac_rfl
    have a4 : (2 * Am * Bm) * ((s : Int) * τ) = ((2 * Am * Bm) * (s : Int)) * τ := by ac_rfl
    rw [a1, a2, a3, a4]; omega
  rw [collect, ht, hi]; omega

/-- The mirror row2 central reduces to `−2r·i` (the `τ` part vanishes). -/
theorem BGenM_row2_central (r s : Nat) (α β : Int) (τ i : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r) (hN1 : 1 ≤ BGenN r s α β) :
    ((BGenNMirror r s α β : Int) - 1) * ((r : Int) * i - (s : Int) * τ)
      - (BGenD r s : Int) * ((BGenA r s α β - (s : Int)) * τ + (BGenB r s α β + (r : Int)) * i)
      = -2 * (r : Int) * i := by
  have ht := BGenM_id3_tau r s α β hαβ hs hrs hN1
  have hi := BGenM_id3_i r s α β hαβ hs hrs hN1
  generalize hm : ((BGenNMirror r s α β : Int) - 1) = m at ht hi ⊢
  generalize hD : (BGenD r s : Int) = D at ht hi ⊢
  generalize hAm : (BGenA r s α β - (s : Int)) = Am at ht hi ⊢
  generalize hBm : (BGenB r s α β + (r : Int)) = Bm at ht hi ⊢
  have collect : m * ((r : Int) * i - (s : Int) * τ) - D * (Am * τ + Bm * i)
      = (-m * (s : Int) - D * Am) * τ + (m * (r : Int) - D * Bm) * i := by
    rw [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.sub_mul]
    have a1 : m * ((r : Int) * i) = (m * (r : Int)) * i := by ac_rfl
    have a2 : m * ((s : Int) * τ) = (m * (s : Int)) * τ := by ac_rfl
    have a3 : D * (Am * τ) = (D * Am) * τ := by ac_rfl
    have a4 : D * (Bm * i) = (D * Bm) * i := by ac_rfl
    have a5 : (-m * (s : Int)) * τ = -((m * (s : Int)) * τ) := by rw [Int.neg_mul, Int.neg_mul]
    rw [a1, a2, a3, a4, a5]; omega
  rw [collect, ht, hi]; omega

/-- The mirror twist combo `r·t1 − Bm·t2 = τ` (extracts `2τ`). -/
theorem BGenM_noTwist_combo (r s : Nat) (α β : Int) (τ i : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) :
    (r : Int) * (2 * ((BGenA r s α β - (s : Int)) * τ + (BGenB r s α β + (r : Int)) * i))
      - (BGenB r s α β + (r : Int)) * (2 * ((r : Int) * i - (s : Int) * τ)) = 2 * τ := by
  have p := BGenM_Ar_Bs r s α β hαβ
  generalize hAm : (BGenA r s α β - (s : Int)) = Am at p ⊢
  generalize hBm : (BGenB r s α β + (r : Int)) = Bm at p ⊢
  have hsplit :
      (r : Int) * (2 * (Am * τ + Bm * i)) - Bm * (2 * ((r : Int) * i - (s : Int) * τ))
      = 2 * τ * (Am * (r : Int) + Bm * (s : Int)) := by
    have htwo1 : 2 * (Am * τ + Bm * i) = 2 * (Am * τ) + 2 * (Bm * i) := by rw [Int.mul_add]
    have htwo2 : 2 * ((r : Int) * i - (s : Int) * τ)
        = 2 * ((r : Int) * i) - 2 * ((s : Int) * τ) := by rw [Int.mul_sub]
    rw [htwo1, htwo2, Int.mul_add, Int.mul_sub]
    have h1 : (r : Int) * (2 * (Bm * i)) = Bm * (2 * ((r : Int) * i)) := by ac_rfl
    have h2 : (r : Int) * (2 * (Am * τ)) = 2 * τ * (Am * (r : Int)) := by ac_rfl
    have h3 : Bm * (2 * ((s : Int) * τ)) = 2 * τ * (Bm * (s : Int)) := by ac_rfl
    rw [h1, h2, h3, Int.mul_add]
    omega
  rw [hsplit, p, Int.mul_one]

/-- **The mirror rectangular B family is σ-stable** when `1 ≤ N` (so the
slope is `NM = D − N`) and `c ∣ 2i` (the swapped σ-gate). -/
theorem isXB_BShapeGenMirror (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c)
    (hN1 : 1 ≤ BGenN r s α β) (hi : (c:Int) ∣ 2*(i:Int)) :
    IsXB (BShapeGenMirror c r s i τ α β hαβ hs hrs hc) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  rw [isXB_iff_rows]
  refine ⟨⟨(BGenNMirror r s α β:Int), 2*(BGenA r s α β-(s:Int))*(BGenB r s α β+(r:Int)),
      ?g1, ?g2, ?g3⟩, ⟨(BGenD r s:Int), -(BGenNMirror r s α β:Int), ?g4, ?g5, ?g6⟩⟩
  case g1 => simp only [BShapeGenMirror, row1H, frameH, Int.natCast_mul]; ac_rfl
  case g4 => simp only [BShapeGenMirror, row2H, frameH, Int.natCast_mul]; ac_rfl
  case g2 =>
    simp only [BShapeGenMirror, row1H, frameH, Int.natCast_mul]
    have id1 := BGenM_id1 r s α β hαβ hs hrs hN1
    generalize hNMv : (BGenNMirror r s α β : Int) = NM at id1 ⊢
    generalize hDv : (BGenD r s : Int) = D at id1 ⊢
    generalize hAmv : (BGenA r s α β - (s:Int)) = Am at id1 ⊢
    generalize hBmv : (BGenB r s α β + (r:Int)) = Bm at id1 ⊢
    have key : NM*((c:Int)*NM) + (2*Am*Bm)*((c:Int)*D)
        = (c:Int)*(NM*NM + (2*Am*Bm)*D) := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    rw [key, id1, Int.mul_one]
  case g5 =>
    simp only [BShapeGenMirror, row2H, frameH, Int.natCast_mul]
    rw [Int.neg_mul]
    have h : (BGenD r s:Int)*((c:Int)*(BGenNMirror r s α β:Int))
        = (BGenNMirror r s α β:Int)*((c:Int)*(BGenD r s:Int)) := by ac_rfl
    omega
  case g3 =>
    simp only [BShapeGenMirror, row1H, frameH, Int.natCast_mul]
    have hb1 := intToFinP_dvd_sub c ((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int))
    have hb2 := intToFinP_dvd_sub c ((r:Int)*(i:Int) - (s:Int)*(τ:Int))
    generalize ht1 : ((intToFinP c ((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int))).val : Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c ((r:Int)*(i:Int) - (s:Int)*(τ:Int))).val : Int) = t2 at hb2 ⊢
    have hcent := BGenM_row1_central r s α β (τ:Int) (i:Int) hαβ hs hrs hN1
    have hiB : (c:Int) ∣ 2*(BGenB r s α β+(r:Int))*(i:Int) := by
      have h := dvd_mul_left' hi (BGenB r s α β+(r:Int))
      have heqB : (BGenB r s α β+(r:Int))*(2*(i:Int)) = 2*(BGenB r s α β+(r:Int))*(i:Int) := by ac_rfl
      rwa [heqB] at h
    generalize hNMv : (BGenNMirror r s α β : Int) = NM at hcent ⊢
    generalize hAmv : (BGenA r s α β - (s:Int)) = Am at hcent hb1 ⊢
    generalize hBmv : (BGenB r s α β + (r:Int)) = Bm at hcent hb1 hiB ⊢
    have d1 := dvd_mul_left' hb1 (1 + NM)
    have d2 := dvd_mul_left' hb2 (2*Am*Bm)
    have hsum := Int.dvd_add d1 d2
    have heq : (1 + NM)*(t1 - (Am*(τ:Int) + Bm*(i:Int)))
        + (2*Am*Bm)*(t2 - ((r:Int)*(i:Int) - (s:Int)*(τ:Int)))
        = ((1 + NM)*t1 + (2*Am*Bm)*t2) - (2*Bm*(i:Int)) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub]
      rw [Int.mul_add, Int.mul_sub] at hcent
      omega
    rw [heq] at hsum
    have hcentral : (c:Int) ∣ ((1 + NM)*t1 + (2*Am*Bm)*t2) := by
      have h := Int.dvd_add hsum hiB
      have hz : ((1 + NM)*t1 + (2*Am*Bm)*t2) - (2*Bm*(i:Int)) + 2*Bm*(i:Int)
          = ((1 + NM)*t1 + (2*Am*Bm)*t2) := by omega
      rwa [hz] at h
    have hE : (c:Int)*((c:Int)*NM) - t1 - (NM*t1 + (2*Am*Bm)*t2)
        = (c:Int)*((c:Int)*NM) - ((1 + NM)*t1 + (2*Am*Bm)*t2) := by
      have m3 : (1 + NM)*t1 = t1 + NM*t1 := by rw [Int.add_mul, Int.one_mul]
      omega
    have hcc : (c:Int) ∣ (c:Int)*((c:Int)*NM) := ⟨(c:Int)*NM, by ac_rfl⟩
    rw [hE]; exact Int.dvd_sub hcc hcentral
  case g6 =>
    simp only [BShapeGenMirror, row2H, frameH, Int.natCast_mul]
    have hb1 := intToFinP_dvd_sub c ((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int))
    have hb2 := intToFinP_dvd_sub c ((r:Int)*(i:Int) - (s:Int)*(τ:Int))
    generalize ht1 : ((intToFinP c ((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int))).val : Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c ((r:Int)*(i:Int) - (s:Int)*(τ:Int))).val : Int) = t2 at hb2 ⊢
    have hcent := BGenM_row2_central r s α β (τ:Int) (i:Int) hαβ hs hrs hN1
    have hir : (c:Int) ∣ -2*(r:Int)*(i:Int) := by
      have h := dvd_mul_left' hi (-(r:Int))
      have heqr : (-(r:Int))*(2*(i:Int)) = -2*(r:Int)*(i:Int) := by
        rw [Int.neg_mul]
        have hcomm : (r:Int)*(2*(i:Int)) = 2*(r:Int)*(i:Int) := by ac_rfl
        rw [hcomm, Int.neg_mul, Int.neg_mul]
      rwa [heqr] at h
    generalize hNMv : (BGenNMirror r s α β : Int) = NM at hcent ⊢
    generalize hDv : (BGenD r s : Int) = D at hcent ⊢
    generalize hAmv : (BGenA r s α β - (s:Int)) = Am at hcent hb1 ⊢
    generalize hBmv : (BGenB r s α β + (r:Int)) = Bm at hcent hb1 ⊢
    have d1 := dvd_mul_left' hb2 (NM - 1)
    have d2 := dvd_mul_left' hb1 D
    have hsum := Int.dvd_sub d1 d2
    have heq : (NM - 1)*(t2 - ((r:Int)*(i:Int) - (s:Int)*(τ:Int)))
        - D*(t1 - (Am*(τ:Int) + Bm*(i:Int)))
        = ((NM - 1)*t2 - D*t1) - (-2*(r:Int)*(i:Int)) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add]
      rw [Int.mul_sub, Int.mul_add] at hcent
      omega
    rw [heq] at hsum
    have hcentral : (c:Int) ∣ (NM - 1)*t2 - D*t1 := by
      have h := Int.dvd_add hsum hir
      have hz : ((NM - 1)*t2 - D*t1) - (-2*(r:Int)*(i:Int)) + -2*(r:Int)*(i:Int)
          = (NM - 1)*t2 - D*t1 := by
        have hneg : -2*(r:Int)*(i:Int) = -(2*(r:Int)*(i:Int)) := by rw [Int.neg_mul, Int.neg_mul]
        rw [hneg]; omega
      rwa [hz] at h
    have hE : (0:Int)*((c:Int)*D) - t2 - (D*t1 + (-NM)*t2) = (NM - 1)*t2 - D*t1 := by
      rw [Int.neg_mul]
      have m3 : (NM - 1)*t2 = NM*t2 - t2 := by rw [Int.sub_mul, Int.one_mul]
      omega
    rw [hE]; exact hcentral

/-- **The mirror B family is `a↔A`-symmetric (`NoTwist`) iff `c ∣ 2τ`**
(the swapped twist-gate), assuming the σ-gate `c ∣ 2i`. (The twist combo
`r·t1−Bm·t2=τ` is pure Bézout algebra — it needs neither `1 ≤ N` nor
σ-stability, so this is exactly parallel to `noTwist_BShapeGen_iff`.) -/
theorem noTwist_BShapeGenMirror_iff (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c)
    (hi : (c:Int) ∣ 2*(i:Int)) :
    NoTwist (BShapeGenMirror c r s i τ α β hαβ hs hrs hc) ↔ (c:Int) ∣ 2*(τ:Int) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c ((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int))
  have hb2 := intToFinP_dvd_sub c ((r:Int)*(i:Int) - (s:Int)*(τ:Int))
  show (c:Int) ∣ 2*((intToFinP c ((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int))).val:Int)
      ∧ (c:Int) ∣ 2*((intToFinP c ((r:Int)*(i:Int) - (s:Int)*(τ:Int))).val:Int) ↔ _
  generalize ht1 : ((intToFinP c ((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int))).val:Int) = t1 at hb1 ⊢
  generalize ht2 : ((intToFinP c ((r:Int)*(i:Int) - (s:Int)*(τ:Int))).val:Int) = t2 at hb2 ⊢
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : (c:Int) ∣ 2*((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int)) := by
      have hb := dvd_mul_left' hb1 2
      have h := Int.dvd_sub h1 hb
      have heq : 2*t1 - 2*(t1 - ((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int)))
          = 2*((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int)) := by omega
      rwa [heq] at h
    have e2 : (c:Int) ∣ 2*((r:Int)*(i:Int) - (s:Int)*(τ:Int)) := by
      have hb := dvd_mul_left' hb2 2
      have h := Int.dvd_sub h2 hb
      have heq : 2*t2 - 2*(t2 - ((r:Int)*(i:Int) - (s:Int)*(τ:Int)))
          = 2*((r:Int)*(i:Int) - (s:Int)*(τ:Int)) := by omega
      rwa [heq] at h
    have hr1 := dvd_mul_left' e1 (r:Int)
    have hB2 := dvd_mul_left' e2 (BGenB r s α β+(r:Int))
    have hsum := Int.dvd_sub hr1 hB2
    have heq : (r:Int)*(2*((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int)))
        - (BGenB r s α β+(r:Int))*(2*((r:Int)*(i:Int) - (s:Int)*(τ:Int)))
        = 2*(τ:Int) := BGenM_noTwist_combo r s α β (τ:Int) (i:Int) hαβ
    rwa [heq] at hsum
  · intro hτ
    refine ⟨?_, ?_⟩
    · have hbr := dvd_mul_left' hb1 2
      have hraw : (c:Int) ∣ 2*((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int)) := by
        have hτA := dvd_mul_left' hτ (BGenA r s α β-(s:Int))
        have hiB := dvd_mul_left' hi (BGenB r s α β+(r:Int))
        have hsum := Int.dvd_add hτA hiB
        have heq : (BGenA r s α β-(s:Int))*(2*(τ:Int)) + (BGenB r s α β+(r:Int))*(2*(i:Int))
            = 2*((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int)) := by
          rw [Int.mul_add]; ac_rfl
        rwa [heq] at hsum
      have hsum := Int.dvd_add hbr hraw
      have heq : 2*(t1 - ((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int)))
          + 2*((BGenA r s α β-(s:Int))*(τ:Int) + (BGenB r s α β+(r:Int))*(i:Int)) = 2*t1 := by omega
      rwa [heq] at hsum
    · have hbr := dvd_mul_left' hb2 2
      have hraw : (c:Int) ∣ 2*((r:Int)*(i:Int) - (s:Int)*(τ:Int)) := by
        have hir := dvd_mul_left' hi (r:Int)
        have hτs := dvd_mul_left' hτ (-(s:Int))
        have hsum := Int.dvd_add hir hτs
        have heq : (r:Int)*(2*(i:Int)) + (-(s:Int))*(2*(τ:Int))
            = 2*((r:Int)*(i:Int) - (s:Int)*(τ:Int)) := by
          rw [Int.mul_sub]
          have h1 : (r:Int)*(2*(i:Int)) = 2*((r:Int)*(i:Int)) := by ac_rfl
          have h2 : (-(s:Int))*(2*(τ:Int)) = -(2*((s:Int)*(τ:Int))) := by
            rw [Int.neg_mul]; ac_rfl
          rw [h1, h2]; omega
        rwa [heq] at hsum
      have hsum := Int.dvd_add hbr hraw
      have heq : 2*(t2 - ((r:Int)*(i:Int) - (s:Int)*(τ:Int)))
          + 2*((r:Int)*(i:Int) - (s:Int)*(τ:Int)) = 2*t2 := by omega
      rwa [heq] at hsum

/-- **Mirror B classification.** Assuming the σ-gate `c ∣ 2i` (and `1 ≤ N`),
for `c=3` or `c≥5` the mirror B-family graph is arc-transitive when `c∣2τ`
and half-arc-transitive when `c∤2τ`. -/
theorem BShapeGenMirror_classify (c r s i τ : Nat) (α β : Int)
    (hαβ : α*(r:Int)+β*(s:Int)=1) (hs : 0 < s) (hrs : s < r) (hc : 0 < c)
    (hN1 : 1 ≤ BGenN r s α β) (hi : (c:Int) ∣ 2*(i:Int)) (hm : c = 3 ∨ 5 ≤ c) :
    (((c:Int) ∣ 2*(τ:Int)) → ArcTransitive (BShapeGenMirror c r s i τ α β hαβ hs hrs hc)) ∧
    (¬ ((c:Int) ∣ 2*(τ:Int)) → HalfTransitiveBlack (BShapeGenMirror c r s i τ α β hαβ hs hrs hc)) := by
  have h3m : 3 ≤ (BShapeGenMirror c r s i τ α β hαβ hs hrs hc).m := by
    rw [BShapeGenMirror_m]; rcases hm with rfl | h5 <;> omega
  refine ⟨fun hτ => ?_, fun hτ => ?_⟩
  · exact arcTransitive_of_isXB_noTwist h3m (isXB_BShapeGenMirror c r s i τ α β hαβ hs hrs hc hN1 hi)
      ((noTwist_BShapeGenMirror_iff c r s i τ α β hαβ hs hrs hc hi).mpr hτ)
  · have hsub : subholoBlack (BShapeGenMirror c r s i τ α β hαβ hs hrs hc) :=
      subholo_of_m _ (by rw [BShapeGenMirror_m]; exact hm)
    have hmove : IotaMovesN (BShapeGenMirror c r s i τ α β hαβ hs hrs hc) := fun hstable =>
      hτ ((noTwist_BShapeGenMirror_iff c r s i τ α β hαβ hs hrs hc hi).mp ((noTwist_iff_iotaStable _).mpr hstable))
    exact halfTransitive_of_isXB_twist h3m hsub (isXB_BShapeGenMirror c r s i τ α β hαβ hs hrs hc hN1 hi) hmove


/-! ### Generator-lattice equality (⊆ direction) — `memN(XShapeGen)` contains
the recon X generator lattice `⟨u, σu, zc⟩`. -/

theorem u_mem (c r s i : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1) (hrs : s < r) (hc : 0 < c) :
    memN (XShapeGen c r s i α β hαβ hrs hc) ⟨(c:Int)*(r:Int), (c:Int)*(s:Int), -(i:Int)⟩ := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c ((XGenB r s α β - XGenA r s α β)*(i:Int))
  have hb2 := intToFinP_dvd_sub c (((r:Int)+(s:Int))*(i:Int))
  have p := XGen_Ar_Bs r s α β hαβ
  have bd := XGen_B_mul_d r s α β hαβ hrs
  refine ⟨(r:Int), -(XGenB r s α β), ?_, ?_, ?_⟩
  · show (c:Int)*(r:Int) = (r:Int) * ((XShapeGen c r s i α β hαβ hrs hc).e11 : Int)
    rw [XShapeGen_e11]; ac_rfl
  · show (c:Int)*(s:Int) = (r:Int) * ((XShapeGen c r s i α β hαβ hrs hc).e12 : Int)
        + (-(XGenB r s α β)) * ((XShapeGen c r s i α β hαβ hrs hc).e22 : Int)
    rw [XShapeGen_e12, XShapeGen_e22, Int.natCast_mul, Int.natCast_mul]
    have hBdc : (-(XGenB r s α β))*((c:Int)*(XGenD r s:Int))
        = -((c:Int)*((r:Int)*(XGenN r s α β:Int))) + (c:Int)*(s:Int) := by
      rw [Int.neg_mul]
      have hh : XGenB r s α β*((c:Int)*(XGenD r s:Int)) = (c:Int)*(XGenB r s α β*(XGenD r s:Int)) := by ac_rfl
      rw [hh, bd, Int.mul_sub]; omega
    have hrcn : (r:Int)*((c:Int)*(XGenN r s α β:Int)) = (c:Int)*((r:Int)*(XGenN r s α β:Int)) := by ac_rfl
    rw [hBdc, hrcn]; omega
  · show (c:Int) ∣ (-(i:Int) - ((r:Int) * ((intToFinP c ((XGenB r s α β - XGenA r s α β)*(i:Int))).val : Int)
        + (-(XGenB r s α β)) * ((intToFinP c (((r:Int)+(s:Int))*(i:Int))).val : Int)))
    generalize ht1 : ((intToFinP c ((XGenB r s α β - XGenA r s α β)*(i:Int))).val:Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c (((r:Int)+(s:Int))*(i:Int))).val:Int) = t2 at hb2 ⊢
    have hd := Int.dvd_sub (dvd_mul_left' hb1 (r:Int)) (dvd_mul_left' hb2 (XGenB r s α β))
    have heq : (r:Int)*(t1 - (XGenB r s α β - XGenA r s α β)*(i:Int)) - XGenB r s α β*(t2 - ((r:Int)+(s:Int))*(i:Int))
        = ((r:Int)*t1 - XGenB r s α β*t2) - (i:Int)*((r:Int)*(XGenB r s α β - XGenA r s α β) - XGenB r s α β*((r:Int)+(s:Int))) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have m1 : (r:Int)*((XGenB r s α β - XGenA r s α β)*(i:Int)) = (i:Int)*((r:Int)*(XGenB r s α β - XGenA r s α β)) := by ac_rfl
      have m2 : XGenB r s α β*(((r:Int)+(s:Int))*(i:Int)) = (i:Int)*(XGenB r s α β*((r:Int)+(s:Int))) := by ac_rfl
      omega
    have hbra : (r:Int)*(XGenB r s α β - XGenA r s α β) - XGenB r s α β*((r:Int)+(s:Int)) = -1 := by
      rw [Int.mul_sub, Int.mul_add]
      have n1 : (r:Int)*XGenA r s α β = XGenA r s α β*(r:Int) := by ac_rfl
      have n2 : (r:Int)*XGenB r s α β = XGenB r s α β*(r:Int) := by ac_rfl
      omega
    rw [heq, hbra] at hd
    have hgoal : -(i:Int) - ((r:Int)*t1 + (-(XGenB r s α β))*t2)
        = -(((r:Int)*t1 - XGenB r s α β*t2) - (i:Int)*(-1)) := by rw [Int.neg_mul]; omega
    rw [hgoal]; exact Int.dvd_neg.mpr hd

theorem su_mem (c r s i : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1) (hrs : s < r) (hc : 0 < c) :
    memN (XShapeGen c r s i α β hαβ hrs hc)
      ⟨(c:Int)*(s:Int), (c:Int)*(r:Int), (c:Int)*(c:Int)*(r:Int)*(s:Int) + (i:Int)⟩ := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c ((XGenB r s α β - XGenA r s α β)*(i:Int))
  have hb2 := intToFinP_dvd_sub c (((r:Int)+(s:Int))*(i:Int))
  have p := XGen_Ar_Bs r s α β hαβ
  have ad := XGen_A_mul_d r s α β hαβ hrs
  refine ⟨(s:Int), XGenA r s α β, ?_, ?_, ?_⟩
  · show (c:Int)*(s:Int) = (s:Int) * ((XShapeGen c r s i α β hαβ hrs hc).e11 : Int)
    rw [XShapeGen_e11]; ac_rfl
  · show (c:Int)*(r:Int) = (s:Int) * ((XShapeGen c r s i α β hαβ hrs hc).e12 : Int)
        + XGenA r s α β * ((XShapeGen c r s i α β hαβ hrs hc).e22 : Int)
    rw [XShapeGen_e12, XShapeGen_e22, Int.natCast_mul, Int.natCast_mul]
    have hAdc : XGenA r s α β*((c:Int)*(XGenD r s:Int)) = (c:Int)*(r:Int) - (c:Int)*((s:Int)*(XGenN r s α β:Int)) := by
      have hh : XGenA r s α β*((c:Int)*(XGenD r s:Int)) = (c:Int)*(XGenA r s α β*(XGenD r s:Int)) := by ac_rfl
      rw [hh, ad, Int.mul_sub]
    have hscn : (s:Int)*((c:Int)*(XGenN r s α β:Int)) = (c:Int)*((s:Int)*(XGenN r s α β:Int)) := by ac_rfl
    rw [hAdc, hscn]; omega
  · show (c:Int) ∣ ((c:Int)*(c:Int)*(r:Int)*(s:Int) + (i:Int)
        - ((s:Int) * ((intToFinP c ((XGenB r s α β - XGenA r s α β)*(i:Int))).val : Int)
          + XGenA r s α β * ((intToFinP c (((r:Int)+(s:Int))*(i:Int))).val : Int)))
    generalize ht1 : ((intToFinP c ((XGenB r s α β - XGenA r s α β)*(i:Int))).val:Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c (((r:Int)+(s:Int))*(i:Int))).val:Int) = t2 at hb2 ⊢
    have hcc : (c:Int) ∣ (c:Int)*(c:Int)*(r:Int)*(s:Int) := ⟨(c:Int)*(r:Int)*(s:Int), by ac_rfl⟩
    have hd := Int.dvd_add (dvd_mul_left' hb1 (s:Int)) (dvd_mul_left' hb2 (XGenA r s α β))
    have heq : (s:Int)*(t1 - (XGenB r s α β - XGenA r s α β)*(i:Int)) + XGenA r s α β*(t2 - ((r:Int)+(s:Int))*(i:Int))
        = ((s:Int)*t1 + XGenA r s α β*t2) - (i:Int)*((s:Int)*(XGenB r s α β - XGenA r s α β) + XGenA r s α β*((r:Int)+(s:Int))) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
      have m1 : (s:Int)*((XGenB r s α β - XGenA r s α β)*(i:Int)) = (i:Int)*((s:Int)*(XGenB r s α β - XGenA r s α β)) := by ac_rfl
      have m2 : XGenA r s α β*(((r:Int)+(s:Int))*(i:Int)) = (i:Int)*(XGenA r s α β*((r:Int)+(s:Int))) := by ac_rfl
      omega
    have htw : (s:Int)*(XGenB r s α β - XGenA r s α β) + XGenA r s α β*((r:Int)+(s:Int)) = 1 := by
      rw [Int.mul_sub, Int.mul_add]
      have z1 : (s:Int)*XGenB r s α β = XGenB r s α β*(s:Int) := by ac_rfl
      have z2 : (s:Int)*XGenA r s α β = XGenA r s α β*(s:Int) := by ac_rfl
      omega
    rw [heq, htw, Int.mul_one] at hd
    have hE : (c:Int)*(c:Int)*(r:Int)*(s:Int) + (i:Int) - ((s:Int)*t1 + XGenA r s α β*t2)
        = (c:Int)*(c:Int)*(r:Int)*(s:Int) - (((s:Int)*t1 + XGenA r s α β*t2) - (i:Int)) := by omega
    rw [hE]; exact Int.dvd_sub hcc hd

/-- The third generator `zc = ⟨0,0,c⟩ = z^c ∈ memN`. -/
theorem zc_mem (c r s i : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1) (hrs : s < r) (hc : 0 < c) :
    memN (XShapeGen c r s i α β hαβ hrs hc) ⟨0, 0, (c:Int)⟩ :=
  ⟨0, 0, by simp, by simp, by simp [XShapeGen_m]⟩

/-- The identity is in `memN`. -/
theorem one_mem (c r s i : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1) (hrs : s < r) (hc : 0 < c) :
    memN (XShapeGen c r s i α β hαβ hrs hc) 1 :=
  ⟨0, 0, by simp, by simp, by simp⟩

/-- **The recon X generator lattice** — the subgroup of `H` generated by
`u = ⟨cr,cs,−i⟩`, `σu = ⟨cs,cr,c²rs+i⟩`, `zc = ⟨0,0,c⟩` (the raw rhombic
X generators). -/
inductive GenMem (c r s i : Nat) : H → Prop
  | u : GenMem c r s i ⟨(c:Int)*(r:Int), (c:Int)*(s:Int), -(i:Int)⟩
  | su : GenMem c r s i ⟨(c:Int)*(s:Int), (c:Int)*(r:Int), (c:Int)*(c:Int)*(r:Int)*(s:Int) + (i:Int)⟩
  | zc : GenMem c r s i ⟨0, 0, (c:Int)⟩
  | one : GenMem c r s i 1
  | mul {x y} : GenMem c r s i x → GenMem c r s i y → GenMem c r s i (x * y)
  | inv {x} : GenMem c r s i x → GenMem c r s i x⁻¹

/-- **⊆ direction.** The generator lattice is contained in the HNF
lattice `memN (XShapeGen …)` — the easy half (generators ∈ memN by the
identities, then `memN` is a subgroup). -/
theorem genMem_imp_memN (c r s i : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1)
    (hrs : s < r) (hc : 0 < c) {v : H} (h : GenMem c r s i v) :
    memN (XShapeGen c r s i α β hαβ hrs hc) v := by
  induction h with
  | u => exact u_mem c r s i α β hαβ hrs hc
  | su => exact su_mem c r s i α β hαβ hrs hc
  | zc => exact zc_mem c r s i α β hαβ hrs hc
  | one => exact one_mem c r s i α β hαβ hrs hc
  | mul _ _ ih1 ih2 => exact memN_mul ih1 ih2
  | inv _ ih => exact memN_inv ih


/-! ### A local integer power on `H` (no `Group` instance / `zpow` in core)
and its coordinate / cocycle-mod-c laws — the machinery for the ⊇
direction. -/

def hpowNat (x : H) : Nat → H
  | 0 => 1
  | n+1 => hpowNat x n * x
theorem hpowNat_i (x : H) (n : Nat) : (hpowNat x n).i = (n:Int) * x.i := by
  induction n with
  | zero => show (1:H).i = (0:Int)*x.i; simp
  | succ k ih => show (hpowNat x k * x).i = ((k+1:Nat):Int)*x.i
                 rw [H.mul_i, ih, show ((k+1:Nat):Int) = (k:Int)+1 from by omega, Int.add_mul, Int.one_mul]
theorem hpowNat_j (x : H) (n : Nat) : (hpowNat x n).j = (n:Int) * x.j := by
  induction n with
  | zero => show (1:H).j = (0:Int)*x.j; simp
  | succ k ih => show (hpowNat x k * x).j = ((k+1:Nat):Int)*x.j
                 rw [H.mul_j, ih, show ((k+1:Nat):Int) = (k:Int)+1 from by omega, Int.add_mul, Int.one_mul]
theorem hpowNat_k_mod (c : Int) (x : H) (hx : c ∣ x.i) (n : Nat) :
    c ∣ ((hpowNat x n).k - (n:Int) * x.k) := by
  induction n with
  | zero => show c ∣ ((1:H).k - (0:Int)*x.k); simp
  | succ k ih => show c ∣ ((hpowNat x k * x).k - ((k+1:Nat):Int)*x.k)
                 rw [H.mul_k, hpowNat_i]
                 have hcoc : c ∣ ((k:Int)*x.i)*x.j := dvd_mul_right' (dvd_mul_left' hx (k:Int)) x.j
                 have he : (hpowNat x k).k + x.k + (k:Int)*x.i*x.j - ((k+1:Nat):Int)*x.k
                     = ((hpowNat x k).k - (k:Int)*x.k) + ((k:Int)*x.i*x.j) := by
                   rw [show ((k+1:Nat):Int) = (k:Int)+1 from by omega, Int.add_mul, Int.one_mul]; omega
                 rw [he]; exact Int.dvd_add ih hcoc
theorem hpowNat_k_zero (x : H) (hx : x.i = 0) (n : Nat) : (hpowNat x n).k = (n:Int) * x.k := by
  induction n with
  | zero => show (1:H).k = (0:Int)*x.k; simp
  | succ k ih => show (hpowNat x k * x).k = ((k+1:Nat):Int)*x.k
                 rw [H.mul_k, ih, hpowNat_i, hx, show ((k+1:Nat):Int) = (k:Int)+1 from by omega,
                     Int.add_mul, Int.one_mul]; simp

theorem nsucc (n : Nat) : (Int.negSucc n) = -((n+1:Nat):Int) := by rw [Int.negSucc_eq]; omega

def hpow (x : H) (a : Int) : H :=
  match a with
  | Int.ofNat n => hpowNat x n
  | Int.negSucc n => (hpowNat x (n+1))⁻¹
theorem hpow_i (x : H) (a : Int) : (hpow x a).i = a * x.i := by
  cases a with
  | ofNat n => show (hpowNat x n).i = (n:Int)*x.i; rw [hpowNat_i]
  | negSucc n => show ((hpowNat x (n+1))⁻¹).i = (Int.negSucc n)*x.i
                 rw [H.inv_i, hpowNat_i, nsucc, Int.neg_mul]
theorem hpow_j (x : H) (a : Int) : (hpow x a).j = a * x.j := by
  cases a with
  | ofNat n => show (hpowNat x n).j = (n:Int)*x.j; rw [hpowNat_j]
  | negSucc n => show ((hpowNat x (n+1))⁻¹).j = (Int.negSucc n)*x.j
                 rw [H.inv_j, hpowNat_j, nsucc, Int.neg_mul]
theorem hpow_k_mod (c : Int) (x : H) (hx : c ∣ x.i) (a : Int) :
    c ∣ ((hpow x a).k - a * x.k) := by
  cases a with
  | ofNat n => show c ∣ ((hpowNat x n).k - (n:Int)*x.k); exact hpowNat_k_mod c x hx n
  | negSucc n =>
    show c ∣ (((hpowNat x (n+1))⁻¹).k - (Int.negSucc n)*x.k)
    rw [H.inv_k, nsucc, Int.neg_mul]
    have h1 := hpowNat_k_mod c x hx (n+1)
    have h2 : c ∣ (hpowNat x (n+1)).i * (hpowNat x (n+1)).j := by
      rw [hpowNat_i]; exact dvd_mul_right' (dvd_mul_left' hx _) _
    have he : -(hpowNat x (n+1)).k + (hpowNat x (n+1)).i*(hpowNat x (n+1)).j - -(((n+1:Nat):Int)*x.k)
        = -((hpowNat x (n+1)).k - ((n+1:Nat):Int)*x.k) + (hpowNat x (n+1)).i*(hpowNat x (n+1)).j := by omega
    rw [he]; exact Int.dvd_add (Int.dvd_neg.mpr h1) h2
theorem hpow_k_zero (x : H) (hx : x.i = 0) (a : Int) : (hpow x a).k = a * x.k := by
  cases a with
  | ofNat n => show (hpowNat x n).k = (n:Int)*x.k; exact hpowNat_k_zero x hx n
  | negSucc n => show ((hpowNat x (n+1))⁻¹).k = (Int.negSucc n)*x.k
                 rw [H.inv_k, hpowNat_k_zero x hx, hpowNat_i, hx, nsucc, Int.neg_mul]; simp

/-- `GenMem` is closed under the integer power `hpow`. -/
theorem genMem_hpow (c r s i : Nat) {x : H} (hx : GenMem c r s i x) (a : Int) :
    GenMem c r s i (hpow x a) := by
  have hnat : ∀ n, GenMem c r s i (hpowNat x n) := by
    intro n; induction n with
    | zero => exact GenMem.one
    | succ k ih => exact GenMem.mul ih hx
  cases a with
  | ofNat n => exact hnat n
  | negSucc n => exact GenMem.inv (hnat (n+1))


/-! ### ⊇ direction + the full equality. -/

theorem memN_imp_genMem (c r s i : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1)
    (hrs : s < r) (hc : 0 < c) {v : H}
    (h : memN (XShapeGen c r s i α β hαβ hrs hc) v) : GenMem c r s i v := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  obtain ⟨a', b', hi, hj, hk⟩ := h
  simp only [XShapeGen, Int.natCast_mul] at hi hj hk
  have hb1 := intToFinP_dvd_sub c ((XGenB r s α β - XGenA r s α β)*(i:Int))
  have hb2 := intToFinP_dvd_sub c (((r:Int)+(s:Int))*(i:Int))
  have p := XGen_Ar_Bs r s α β hαβ
  have q := XGen_As_Br r s α β hrs
  have hdc := XGen_cast_d r s hrs
  generalize ht1 : ((intToFinP c ((XGenB r s α β - XGenA r s α β)*(i:Int))).val:Int) = t1 at hb1 hk
  generalize ht2 : ((intToFinP c (((r:Int)+(s:Int))*(i:Int))).val:Int) = t2 at hb2 hk
  let a : Int := a'*XGenA r s α β - b'*(s:Int)
  let b : Int := a'*XGenB r s α β + b'*(r:Int)
  let u : H := ⟨(c:Int)*(r:Int), (c:Int)*(s:Int), -(i:Int)⟩
  let su : H := ⟨(c:Int)*(s:Int), (c:Int)*(r:Int), (c:Int)*(c:Int)*(r:Int)*(s:Int) + (i:Int)⟩
  let zc : H := ⟨(0:Int), 0, (c:Int)⟩
  have hcui : (c:Int) ∣ u.i := ⟨(r:Int), rfl⟩
  have hcsui : (c:Int) ∣ su.i := ⟨(s:Int), rfl⟩
  -- plane identities
  have e1 : a*(r:Int) + b*(s:Int) = a' := by
    show (a'*XGenA r s α β - b'*(s:Int))*(r:Int) + (a'*XGenB r s α β + b'*(r:Int))*(s:Int) = a'
    rw [Int.sub_mul, Int.add_mul]
    have m1 : a'*XGenA r s α β*(r:Int) = a'*(XGenA r s α β*(r:Int)) := by ac_rfl
    have m2 : a'*XGenB r s α β*(s:Int) = a'*(XGenB r s α β*(s:Int)) := by ac_rfl
    have m3 : b'*(s:Int)*(r:Int) = b'*(r:Int)*(s:Int) := by ac_rfl
    have hp' : a'*(XGenA r s α β*(r:Int)) + a'*(XGenB r s α β*(s:Int)) = a' := by
      rw [← Int.mul_add, p, Int.mul_one]
    omega
  have e2 : a*(s:Int) + b*(r:Int) = a'*(XGenN r s α β:Int) + b'*(XGenD r s:Int) := by
    show (a'*XGenA r s α β - b'*(s:Int))*(s:Int) + (a'*XGenB r s α β + b'*(r:Int))*(r:Int)
        = a'*(XGenN r s α β:Int) + b'*(XGenD r s:Int)
    rw [Int.sub_mul, Int.add_mul, hdc]
    have m1 : a'*XGenA r s α β*(s:Int) = a'*(XGenA r s α β*(s:Int)) := by ac_rfl
    have m2 : a'*XGenB r s α β*(r:Int) = a'*(XGenB r s α β*(r:Int)) := by ac_rfl
    have m3 : b'*(s:Int)*(s:Int) = b'*((s:Int)*(s:Int)) := by ac_rfl
    have m4 : b'*(r:Int)*(r:Int) = b'*((r:Int)*(r:Int)) := by ac_rfl
    have hq' : a'*(XGenA r s α β*(s:Int)) + a'*(XGenB r s α β*(r:Int)) = a'*(XGenN r s α β:Int) := by
      rw [← Int.mul_add, q]
    have hb2d : b'*((r:Int)*(r:Int) - (s:Int)*(s:Int)) = b'*((r:Int)*(r:Int)) - b'*((s:Int)*(s:Int)) := by
      rw [Int.mul_sub]
    omega
  have hba : b - a = a'*(XGenB r s α β - XGenA r s α β) + b'*((r:Int)+(s:Int)) := by
    show (a'*XGenB r s α β + b'*(r:Int)) - (a'*XGenA r s α β - b'*(s:Int))
        = a'*(XGenB r s α β - XGenA r s α β) + b'*((r:Int)+(s:Int))
    have m1 : a'*(XGenB r s α β - XGenA r s α β) = a'*XGenB r s α β - a'*XGenA r s α β := by rw [Int.mul_sub]
    have m2 : b'*((r:Int)+(s:Int)) = b'*(r:Int) + b'*(s:Int) := by rw [Int.mul_add]
    omega
  -- plane match
  have hwi : (hpow u a * hpow su b).i = v.i := by
    rw [H.mul_i, hpow_i, hpow_i, hi]
    show a*((c:Int)*(r:Int)) + b*((c:Int)*(s:Int)) = a'*(c:Int)
    have l1 : a*((c:Int)*(r:Int)) = (c:Int)*(a*(r:Int)) := by ac_rfl
    have l2 : b*((c:Int)*(s:Int)) = (c:Int)*(b*(s:Int)) := by ac_rfl
    have hfac : (c:Int)*(a*(r:Int)) + (c:Int)*(b*(s:Int)) = a'*(c:Int) := by
      rw [← Int.mul_add, e1]; ac_rfl
    rw [l1, l2]; exact hfac
  have hwj : (hpow u a * hpow su b).j = v.j := by
    rw [H.mul_j, hpow_j, hpow_j, hj]
    show a*((c:Int)*(s:Int)) + b*((c:Int)*(r:Int)) = a'*((c:Int)*(XGenN r s α β:Int)) + b'*((c:Int)*(XGenD r s:Int))
    have l1 : a*((c:Int)*(s:Int)) = (c:Int)*(a*(s:Int)) := by ac_rfl
    have l2 : b*((c:Int)*(r:Int)) = (c:Int)*(b*(r:Int)) := by ac_rfl
    have l3 : a'*((c:Int)*(XGenN r s α β:Int)) = (c:Int)*(a'*(XGenN r s α β:Int)) := by ac_rfl
    have l4 : b'*((c:Int)*(XGenD r s:Int)) = (c:Int)*(b'*(XGenD r s:Int)) := by ac_rfl
    have hfac : (c:Int)*(a*(s:Int)) + (c:Int)*(b*(r:Int)) = (c:Int)*(a'*(XGenN r s α β:Int)) + (c:Int)*(b'*(XGenD r s:Int)) := by
      rw [← Int.mul_add, ← Int.mul_add, e2]
    rw [l1, l2, l3, l4]; exact hfac
  -- divisibility c ∣ (v.k - (hpow u a * hpow su b).k)
  have hua := hpow_k_mod (c:Int) u hcui a
  have hsu := hpow_k_mod (c:Int) su hcsui b
  have hcr : (c:Int) ∣ (hpow u a).i * (hpow su b).j := by
    have hh : (c:Int) ∣ (hpow u a).i := by rw [hpow_i]; exact dvd_mul_left' hcui a
    exact dvd_mul_right' hh _
  have hbai : (c:Int) ∣ ((a'*t1 + b'*t2) - (b-a)*(i:Int)) := by
    have d1 := dvd_mul_left' hb1 a'
    have d2 := dvd_mul_left' hb2 b'
    have hsum := Int.dvd_add d1 d2
    have heq : a'*(t1 - (XGenB r s α β - XGenA r s α β)*(i:Int)) + b'*(t2 - ((r:Int)+(s:Int))*(i:Int))
        = (a'*t1 + b'*t2) - (b-a)*(i:Int) := by
      have ha : a'*(t1 - (XGenB r s α β - XGenA r s α β)*(i:Int))
          = a'*t1 - a'*((XGenB r s α β - XGenA r s α β)*(i:Int)) := by rw [Int.mul_sub]
      have hbb : b'*(t2 - ((r:Int)+(s:Int))*(i:Int))
          = b'*t2 - b'*(((r:Int)+(s:Int))*(i:Int)) := by rw [Int.mul_sub]
      have hbax : (b-a)*(i:Int)
          = a'*((XGenB r s α β - XGenA r s α β)*(i:Int)) + b'*(((r:Int)+(s:Int))*(i:Int)) := by
        rw [hba, Int.add_mul]
        have n1 : a'*(XGenB r s α β - XGenA r s α β)*(i:Int) = a'*((XGenB r s α β - XGenA r s α β)*(i:Int)) := by ac_rfl
        have n2 : b'*((r:Int)+(s:Int))*(i:Int) = b'*(((r:Int)+(s:Int))*(i:Int)) := by ac_rfl
        omega
      omega
    rwa [heq] at hsum
  have hcrsk : (c:Int) ∣ b*((c:Int)*(c:Int)*(r:Int)*(s:Int)) := by
    have : (c:Int) ∣ (c:Int)*(c:Int)*(r:Int)*(s:Int) := ⟨(c:Int)*(r:Int)*(s:Int), by ac_rfl⟩
    exact dvd_mul_left' this b
  have hlin : (c:Int) ∣ (v.k - a*u.k - b*su.k) := by
    have hvk : (c:Int) ∣ (v.k - (b-a)*(i:Int)) := by
      have := Int.dvd_add hk hbai
      have heq : (v.k - (a'*t1 + b'*t2)) + ((a'*t1 + b'*t2) - (b-a)*(i:Int)) = v.k - (b-a)*(i:Int) := by omega
      rwa [heq] at this
    have heq : v.k - a*u.k - b*su.k = (v.k - (b-a)*(i:Int)) - b*((c:Int)*(c:Int)*(r:Int)*(s:Int)) := by
      show v.k - a*(-(i:Int)) - b*((c:Int)*(c:Int)*(r:Int)*(s:Int) + (i:Int))
          = (v.k - (b-a)*(i:Int)) - b*((c:Int)*(c:Int)*(r:Int)*(s:Int))
      have hau : a*(-(i:Int)) = -(a*(i:Int)) := by rw [Int.mul_neg]
      have hbm : b*((c:Int)*(c:Int)*(r:Int)*(s:Int) + (i:Int)) = b*((c:Int)*(c:Int)*(r:Int)*(s:Int)) + b*(i:Int) := by rw [Int.mul_add]
      have hba2 : (b-a)*(i:Int) = b*(i:Int) - a*(i:Int) := by rw [Int.sub_mul]
      omega
    rw [heq]; exact Int.dvd_sub hvk hcrsk
  have hdvd : (c:Int) ∣ (v.k - (hpow u a * hpow su b).k) := by
    rw [H.mul_k]
    have hcomb : v.k - ((hpow u a).k + (hpow su b).k + (hpow u a).i*(hpow su b).j)
        = (v.k - a*u.k - b*su.k) - (((hpow u a).k - a*u.k) + ((hpow su b).k - b*su.k) + (hpow u a).i*(hpow su b).j) := by omega
    rw [hcomb]
    exact Int.dvd_sub hlin (Int.dvd_add (Int.dvd_add hua hsu) hcr)
  obtain ⟨k, hkeq⟩ := hdvd
  -- v = hpow u a * hpow su b * hpow zc k
  have heqv : v = hpow u a * hpow su b * hpow zc k := by
    have hzci : zc.i = 0 := rfl
    apply H.ext
    · rw [H.mul_i, hpow_i]; show v.i = (hpow u a * hpow su b).i + k*(0:Int); rw [hwi]; simp
    · rw [H.mul_j, hpow_j]; show v.j = (hpow u a * hpow su b).j + k*(0:Int); rw [hwj]; simp
    · rw [H.mul_k, hpow_j, hpow_k_zero zc hzci]
      show v.k = (hpow u a * hpow su b).k + k*(c:Int) + (hpow u a * hpow su b).i*(k*(0:Int))
      have hkeq2 : v.k - (hpow u a * hpow su b).k = (c:Int)*k := hkeq
      have hcomm : k*(c:Int) = (c:Int)*k := by ac_rfl
      omega
  rw [heqv]
  exact GenMem.mul (GenMem.mul (genMem_hpow c r s i GenMem.u a) (genMem_hpow c r s i GenMem.su b))
    (genMem_hpow c r s i GenMem.zc k)

/-- **The HNF-vs-generator-lattice equality.** `memN (XShapeGen …)` — the
HNF lattice — equals `GenMem` — the subgroup of `H` generated by the raw
recon X generators `u=⟨cr,cs,−i⟩`, `σu=⟨cs,cr,c²rs+i⟩`, `zc=⟨0,0,c⟩`.
Both directions. This discharges the "XShapeGen's coords are the derived
HNF, not proven = HNF of the generator lattice" caveat. -/
theorem memN_iff_genMem (c r s i : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1)
    (hrs : s < r) (hc : 0 < c) (v : H) :
    memN (XShapeGen c r s i α β hαβ hrs hc) v ↔ GenMem c r s i v :=
  ⟨fun h => memN_imp_genMem c r s i α β hαβ hrs hc h,
   fun h => genMem_imp_memN c r s i α β hαβ hrs hc h⟩


/-! ### B generator-lattice equality — `memN(BShapeGen)` equals the recon
B generator lattice `⟨g1, g2, zc⟩`, `g1=⟨cr,cr,τ⟩`, `g2=⟨cs,−cs,i⟩`,
`zc=⟨0,0,c⟩` (diagonal/antidiagonal plane). Reuses the generator-agnostic
`hpow` machinery. -/

/-- `g1 = ⟨cr,cr,τ⟩ ∈ memN`; witnesses `(r, B)`. -/
theorem g1_mem (c r s i τ : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1)
    (hs : 0 < s) (hrs : s < r) (hc : 0 < c) :
    memN (BShapeGen c r s i τ α β hαβ hs hrs hc) ⟨(c:Int)*(r:Int), (c:Int)*(r:Int), (τ:Int)⟩ := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))
  have hb2 := intToFinP_dvd_sub c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))
  have p := BGen_Ar_Bs r s α β hαβ
  have q := BGen_Ar_sub_Bs r s α β hs hrs
  refine ⟨(r:Int), BGenB r s α β, ?_, ?_, ?_⟩
  · show (c:Int)*(r:Int) = (r:Int) * ((BShapeGen c r s i τ α β hαβ hs hrs hc).e11 : Int)
    rw [BShapeGen_e11]; ac_rfl
  · show (c:Int)*(r:Int) = (r:Int) * ((BShapeGen c r s i τ α β hαβ hs hrs hc).e12 : Int)
        + BGenB r s α β * ((BShapeGen c r s i τ α β hαβ hs hrs hc).e22 : Int)
    rw [BShapeGen_e12, BShapeGen_e22, Int.natCast_mul, Int.natCast_mul, BGen_cast_d]
    have hBdc : BGenB r s α β*((c:Int)*(2*(r:Int)*(s:Int)))
        = (c:Int)*(r:Int) - (c:Int)*((r:Int)*(BGenN r s α β:Int)) := by
      have hh : BGenB r s α β*((c:Int)*(2*(r:Int)*(s:Int)))
          = (c:Int)*((2*(BGenB r s α β*(s:Int)))*(r:Int)) := by ac_rfl
      rw [hh]
      have h2bs : 2*(BGenB r s α β*(s:Int)) = 1 - (BGenN r s α β:Int) := by omega
      rw [h2bs, Int.sub_mul, Int.one_mul, Int.mul_sub]
      have hrn : (BGenN r s α β:Int)*(r:Int) = (r:Int)*(BGenN r s α β:Int) := by ac_rfl
      rw [hrn]
    have hrcn : (r:Int)*((c:Int)*(BGenN r s α β:Int)) = (c:Int)*((r:Int)*(BGenN r s α β:Int)) := by ac_rfl
    rw [hBdc, hrcn]; omega
  · show (c:Int) ∣ ((τ:Int) - ((r:Int) * ((intToFinP c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))).val : Int)
        + BGenB r s α β * ((intToFinP c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))).val : Int)))
    generalize ht1 : ((intToFinP c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))).val:Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))).val:Int) = t2 at hb2 ⊢
    have hcombo : (r:Int)*(BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))
        + BGenB r s α β*((s:Int)*(τ:Int) - (r:Int)*(i:Int)) = (τ:Int) := by
      rw [Int.mul_add, Int.mul_sub]
      have z1 : (r:Int)*(BGenA r s α β*(τ:Int)) = (BGenA r s α β*(r:Int))*(τ:Int) := by ac_rfl
      have z2 : (r:Int)*(BGenB r s α β*(i:Int)) = (BGenB r s α β*(r:Int))*(i:Int) := by ac_rfl
      have z3 : BGenB r s α β*((s:Int)*(τ:Int)) = (BGenB r s α β*(s:Int))*(τ:Int) := by ac_rfl
      have z4 : BGenB r s α β*((r:Int)*(i:Int)) = (BGenB r s α β*(r:Int))*(i:Int) := by ac_rfl
      rw [z1, z2, z3, z4]
      have hps : (BGenA r s α β*(r:Int))*(τ:Int) + (BGenB r s α β*(s:Int))*(τ:Int) = (τ:Int) := by
        rw [← Int.add_mul, p, Int.one_mul]
      omega
    have hd := Int.dvd_add (dvd_mul_left' hb1 (r:Int)) (dvd_mul_left' hb2 (BGenB r s α β))
    have heq : (r:Int)*(t1 - (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)))
        + BGenB r s α β*(t2 - ((s:Int)*(τ:Int) - (r:Int)*(i:Int)))
        = ((r:Int)*t1 + BGenB r s α β*t2) - (τ:Int) := by
      rw [Int.mul_sub, Int.mul_sub]; omega
    rw [heq] at hd
    have hgoal : (τ:Int) - ((r:Int)*t1 + BGenB r s α β*t2)
        = -(((r:Int)*t1 + BGenB r s α β*t2) - (τ:Int)) := by omega
    rw [hgoal]; exact Int.dvd_neg.mpr hd

/-- `g2 = ⟨cs,−cs,i⟩ ∈ memN`; witnesses `(s, −A)`. -/
theorem g2_mem (c r s i τ : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1)
    (hs : 0 < s) (hrs : s < r) (hc : 0 < c) :
    memN (BShapeGen c r s i τ α β hαβ hs hrs hc) ⟨(c:Int)*(s:Int), -((c:Int)*(s:Int)), (i:Int)⟩ := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hb1 := intToFinP_dvd_sub c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))
  have hb2 := intToFinP_dvd_sub c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))
  have p := BGen_Ar_Bs r s α β hαβ
  have q := BGen_Ar_sub_Bs r s α β hs hrs
  refine ⟨(s:Int), -(BGenA r s α β), ?_, ?_, ?_⟩
  · show (c:Int)*(s:Int) = (s:Int) * ((BShapeGen c r s i τ α β hαβ hs hrs hc).e11 : Int)
    rw [BShapeGen_e11]; ac_rfl
  · show -((c:Int)*(s:Int)) = (s:Int) * ((BShapeGen c r s i τ α β hαβ hs hrs hc).e12 : Int)
        + (-(BGenA r s α β)) * ((BShapeGen c r s i τ α β hαβ hs hrs hc).e22 : Int)
    rw [BShapeGen_e12, BShapeGen_e22, Int.natCast_mul, Int.natCast_mul, BGen_cast_d]
    have hAdc : (-(BGenA r s α β))*((c:Int)*(2*(r:Int)*(s:Int)))
        = -((c:Int)*(s:Int)) - (c:Int)*((s:Int)*(BGenN r s α β:Int)) := by
      rw [Int.neg_mul]
      have hh : BGenA r s α β*((c:Int)*(2*(r:Int)*(s:Int)))
          = (c:Int)*((2*(BGenA r s α β*(r:Int)))*(s:Int)) := by ac_rfl
      rw [hh]
      have h2ar : 2*(BGenA r s α β*(r:Int)) = 1 + (BGenN r s α β:Int) := by omega
      rw [h2ar, Int.add_mul, Int.one_mul, Int.mul_add]
      have hsn : (BGenN r s α β:Int)*(s:Int) = (s:Int)*(BGenN r s α β:Int) := by ac_rfl
      rw [hsn]; omega
    have hscn : (s:Int)*((c:Int)*(BGenN r s α β:Int)) = (c:Int)*((s:Int)*(BGenN r s α β:Int)) := by ac_rfl
    rw [hAdc, hscn]; omega
  · show (c:Int) ∣ ((i:Int) - ((s:Int) * ((intToFinP c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))).val : Int)
        + (-(BGenA r s α β)) * ((intToFinP c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))).val : Int)))
    generalize ht1 : ((intToFinP c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))).val:Int) = t1 at hb1 ⊢
    generalize ht2 : ((intToFinP c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))).val:Int) = t2 at hb2 ⊢
    have hcombo : (s:Int)*(BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))
        - BGenA r s α β*((s:Int)*(τ:Int) - (r:Int)*(i:Int)) = (i:Int) := by
      rw [Int.mul_add, Int.mul_sub]
      have z1 : (s:Int)*(BGenA r s α β*(τ:Int)) = (BGenA r s α β*(s:Int))*(τ:Int) := by ac_rfl
      have z2 : (s:Int)*(BGenB r s α β*(i:Int)) = (BGenB r s α β*(s:Int))*(i:Int) := by ac_rfl
      have z3 : BGenA r s α β*((s:Int)*(τ:Int)) = (BGenA r s α β*(s:Int))*(τ:Int) := by ac_rfl
      have z4 : BGenA r s α β*((r:Int)*(i:Int)) = (BGenA r s α β*(r:Int))*(i:Int) := by ac_rfl
      rw [z1, z2, z3, z4]
      have hps : (BGenB r s α β*(s:Int))*(i:Int) + (BGenA r s α β*(r:Int))*(i:Int) = (i:Int) := by
        rw [← Int.add_mul]
        have hc1 : BGenB r s α β*(s:Int) + BGenA r s α β*(r:Int) = 1 := by omega
        rw [hc1, Int.one_mul]
      omega
    have hd := Int.dvd_sub (dvd_mul_left' hb1 (s:Int)) (dvd_mul_left' hb2 (BGenA r s α β))
    have heq : (s:Int)*(t1 - (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)))
        - BGenA r s α β*(t2 - ((s:Int)*(τ:Int) - (r:Int)*(i:Int)))
        = ((s:Int)*t1 - BGenA r s α β*t2) - (i:Int) := by
      rw [Int.mul_sub, Int.mul_sub]; omega
    rw [heq] at hd
    have hAt2 : (-(BGenA r s α β))*t2 = -(BGenA r s α β*t2) := by rw [Int.neg_mul]
    rw [hAt2]
    have hgoal : (i:Int) - ((s:Int)*t1 + -(BGenA r s α β*t2))
        = -(((s:Int)*t1 - BGenA r s α β*t2) - (i:Int)) := by omega
    rw [hgoal]; exact Int.dvd_neg.mpr hd

/-- `zc = ⟨0,0,c⟩ ∈ memN`. -/
theorem bzc_mem (c r s i τ : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1)
    (hs : 0 < s) (hrs : s < r) (hc : 0 < c) :
    memN (BShapeGen c r s i τ α β hαβ hs hrs hc) ⟨0, 0, (c:Int)⟩ :=
  ⟨0, 0, by simp, by simp, by simp [BShapeGen_m]⟩

/-- `1 ∈ memN`. -/
theorem bone_mem (c r s i τ : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1)
    (hs : 0 < s) (hrs : s < r) (hc : 0 < c) :
    memN (BShapeGen c r s i τ α β hαβ hs hrs hc) 1 :=
  ⟨0, 0, by simp, by simp, by simp⟩

/-- **The recon B generator lattice** — the subgroup of `H` generated by
`g1=⟨cr,cr,τ⟩`, `g2=⟨cs,−cs,i⟩`, `zc=⟨0,0,c⟩`. -/
inductive BGenMem (c r s i τ : Nat) : H → Prop
  | g1 : BGenMem c r s i τ ⟨(c:Int)*(r:Int), (c:Int)*(r:Int), (τ:Int)⟩
  | g2 : BGenMem c r s i τ ⟨(c:Int)*(s:Int), -((c:Int)*(s:Int)), (i:Int)⟩
  | zc : BGenMem c r s i τ ⟨0, 0, (c:Int)⟩
  | one : BGenMem c r s i τ 1
  | mul {x y} : BGenMem c r s i τ x → BGenMem c r s i τ y → BGenMem c r s i τ (x * y)
  | inv {x} : BGenMem c r s i τ x → BGenMem c r s i τ x⁻¹

/-- **⊆ direction.** The generator lattice is contained in the HNF
lattice `memN (BShapeGen …)`. -/
theorem bGenMem_imp_memN (c r s i τ : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1)
    (hs : 0 < s) (hrs : s < r) (hc : 0 < c) {v : H} (h : BGenMem c r s i τ v) :
    memN (BShapeGen c r s i τ α β hαβ hs hrs hc) v := by
  induction h with
  | g1 => exact g1_mem c r s i τ α β hαβ hs hrs hc
  | g2 => exact g2_mem c r s i τ α β hαβ hs hrs hc
  | zc => exact bzc_mem c r s i τ α β hαβ hs hrs hc
  | one => exact bone_mem c r s i τ α β hαβ hs hrs hc
  | mul _ _ ih1 ih2 => exact memN_mul ih1 ih2
  | inv _ ih => exact memN_inv ih

/-- `BGenMem` is closed under the integer power `hpow`. -/
theorem bGenMem_hpow (c r s i τ : Nat) {x : H} (hx : BGenMem c r s i τ x) (a : Int) :
    BGenMem c r s i τ (hpow x a) := by
  have hnat : ∀ n, BGenMem c r s i τ (hpowNat x n) := by
    intro n; induction n with
    | zero => exact BGenMem.one
    | succ k ih => exact BGenMem.mul ih hx
  cases a with
  | ofNat n => exact hnat n
  | negSucc n => exact BGenMem.inv (hnat (n+1))

/-- **⊇ direction.** `memN (BShapeGen …) v → BGenMem v`: plane witnesses
`a = a'A + b's`, `b = a'B − b'r`; the central by the same telescoping as
X (the τ rides along: `aτ+bi = a'(Aτ+Bi)+b'(sτ−ri)`). -/
theorem memN_imp_bGenMem (c r s i τ : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1)
    (hs : 0 < s) (hrs : s < r) (hc : 0 < c) {v : H}
    (h : memN (BShapeGen c r s i τ α β hαβ hs hrs hc) v) : BGenMem c r s i τ v := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  obtain ⟨a', b', hi, hj, hk⟩ := h
  simp only [BShapeGen, Int.natCast_mul] at hi hj hk
  have hb1 := intToFinP_dvd_sub c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))
  have hb2 := intToFinP_dvd_sub c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))
  have p := BGen_Ar_Bs r s α β hαβ
  have q := BGen_Ar_sub_Bs r s α β hs hrs
  have hdc := BGen_cast_d r s
  generalize ht1 : ((intToFinP c (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))).val:Int) = t1 at hb1 hk
  generalize ht2 : ((intToFinP c ((s:Int)*(τ:Int) - (r:Int)*(i:Int))).val:Int) = t2 at hb2 hk
  let a : Int := a'*BGenA r s α β + b'*(s:Int)
  let b : Int := a'*BGenB r s α β - b'*(r:Int)
  let g1 : H := ⟨(c:Int)*(r:Int), (c:Int)*(r:Int), (τ:Int)⟩
  let g2 : H := ⟨(c:Int)*(s:Int), -((c:Int)*(s:Int)), (i:Int)⟩
  let zc : H := ⟨(0:Int), 0, (c:Int)⟩
  have hcg1i : (c:Int) ∣ g1.i := ⟨(r:Int), rfl⟩
  have hcg2i : (c:Int) ∣ g2.i := ⟨(s:Int), rfl⟩
  -- plane identities
  have e1 : a*(r:Int) + b*(s:Int) = a' := by
    show (a'*BGenA r s α β + b'*(s:Int))*(r:Int) + (a'*BGenB r s α β - b'*(r:Int))*(s:Int) = a'
    rw [Int.add_mul, Int.sub_mul]
    have m1 : a'*BGenA r s α β*(r:Int) = a'*(BGenA r s α β*(r:Int)) := by ac_rfl
    have m2 : a'*BGenB r s α β*(s:Int) = a'*(BGenB r s α β*(s:Int)) := by ac_rfl
    have m3 : b'*(s:Int)*(r:Int) = b'*(r:Int)*(s:Int) := by ac_rfl
    have hp' : a'*(BGenA r s α β*(r:Int)) + a'*(BGenB r s α β*(s:Int)) = a' := by
      rw [← Int.mul_add, p, Int.mul_one]
    omega
  have e2 : a*(r:Int) - b*(s:Int) = a'*(BGenN r s α β:Int) + b'*(BGenD r s:Int) := by
    show (a'*BGenA r s α β + b'*(s:Int))*(r:Int) - (a'*BGenB r s α β - b'*(r:Int))*(s:Int)
        = a'*(BGenN r s α β:Int) + b'*(BGenD r s:Int)
    rw [Int.add_mul, Int.sub_mul, hdc]
    have m1 : a'*BGenA r s α β*(r:Int) = a'*(BGenA r s α β*(r:Int)) := by ac_rfl
    have m2 : a'*BGenB r s α β*(s:Int) = a'*(BGenB r s α β*(s:Int)) := by ac_rfl
    have m3 : b'*(s:Int)*(r:Int) = b'*((r:Int)*(s:Int)) := by ac_rfl
    have m4 : b'*(r:Int)*(s:Int) = b'*((r:Int)*(s:Int)) := by ac_rfl
    have hq' : a'*(BGenA r s α β*(r:Int)) - a'*(BGenB r s α β*(s:Int)) = a'*(BGenN r s α β:Int) := by
      rw [← Int.mul_sub, q]
    have h2rs : b'*(2*(r:Int)*(s:Int)) = b'*((r:Int)*(s:Int)) + b'*((r:Int)*(s:Int)) := by
      have hh : b'*(2*(r:Int)*(s:Int)) = 2*(b'*((r:Int)*(s:Int))) := by ac_rfl
      rw [hh]; omega
    omega
  have hab : a*(τ:Int) + b*(i:Int)
      = a'*(BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)) + b'*((s:Int)*(τ:Int) - (r:Int)*(i:Int)) := by
    show (a'*BGenA r s α β + b'*(s:Int))*(τ:Int) + (a'*BGenB r s α β - b'*(r:Int))*(i:Int)
        = a'*(BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int)) + b'*((s:Int)*(τ:Int) - (r:Int)*(i:Int))
    rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have m1 : a'*BGenA r s α β*(τ:Int) = a'*(BGenA r s α β*(τ:Int)) := by ac_rfl
    have m2 : a'*BGenB r s α β*(i:Int) = a'*(BGenB r s α β*(i:Int)) := by ac_rfl
    have m3 : b'*(s:Int)*(τ:Int) = b'*((s:Int)*(τ:Int)) := by ac_rfl
    have m4 : b'*(r:Int)*(i:Int) = b'*((r:Int)*(i:Int)) := by ac_rfl
    omega
  -- plane match
  have hwi : (hpow g1 a * hpow g2 b).i = v.i := by
    rw [H.mul_i, hpow_i, hpow_i, hi]
    show a*((c:Int)*(r:Int)) + b*((c:Int)*(s:Int)) = a'*(c:Int)
    have l1 : a*((c:Int)*(r:Int)) = (c:Int)*(a*(r:Int)) := by ac_rfl
    have l2 : b*((c:Int)*(s:Int)) = (c:Int)*(b*(s:Int)) := by ac_rfl
    have hfac : (c:Int)*(a*(r:Int)) + (c:Int)*(b*(s:Int)) = a'*(c:Int) := by
      rw [← Int.mul_add, e1]; ac_rfl
    rw [l1, l2]; exact hfac
  have hwj : (hpow g1 a * hpow g2 b).j = v.j := by
    rw [H.mul_j, hpow_j, hpow_j, hj]
    show a*((c:Int)*(r:Int)) + b*(-((c:Int)*(s:Int))) = a'*((c:Int)*(BGenN r s α β:Int)) + b'*((c:Int)*(BGenD r s:Int))
    have l1 : a*((c:Int)*(r:Int)) = (c:Int)*(a*(r:Int)) := by ac_rfl
    have l2 : b*(-((c:Int)*(s:Int))) = -((c:Int)*(b*(s:Int))) := by rw [Int.mul_neg]; ac_rfl
    have l3 : a'*((c:Int)*(BGenN r s α β:Int)) = (c:Int)*(a'*(BGenN r s α β:Int)) := by ac_rfl
    have l4 : b'*((c:Int)*(BGenD r s:Int)) = (c:Int)*(b'*(BGenD r s:Int)) := by ac_rfl
    have hfac : (c:Int)*(a*(r:Int)) + -((c:Int)*(b*(s:Int))) = (c:Int)*(a'*(BGenN r s α β:Int)) + (c:Int)*(b'*(BGenD r s:Int)) := by
      have hsub : (c:Int)*(a*(r:Int)) - (c:Int)*(b*(s:Int)) = (c:Int)*(a'*(BGenN r s α β:Int) + b'*(BGenD r s:Int)) := by
        rw [← Int.mul_sub, e2]
      rw [Int.mul_add] at hsub; omega
    rw [l1, l2, l3, l4]; exact hfac
  -- central
  have hua := hpow_k_mod (c:Int) g1 hcg1i a
  have hg2 := hpow_k_mod (c:Int) g2 hcg2i b
  have hcr : (c:Int) ∣ (hpow g1 a).i * (hpow g2 b).j := by
    have hh : (c:Int) ∣ (hpow g1 a).i := by rw [hpow_i]; exact dvd_mul_left' hcg1i a
    exact dvd_mul_right' hh _
  have hbai : (c:Int) ∣ ((a'*t1 + b'*t2) - (a*(τ:Int) + b*(i:Int))) := by
    have d1 := dvd_mul_left' hb1 a'
    have d2 := dvd_mul_left' hb2 b'
    have hsum := Int.dvd_add d1 d2
    have heq : a'*(t1 - (BGenA r s α β*(τ:Int) + BGenB r s α β*(i:Int))) + b'*(t2 - ((s:Int)*(τ:Int) - (r:Int)*(i:Int)))
        = (a'*t1 + b'*t2) - (a*(τ:Int) + b*(i:Int)) := by
      rw [Int.mul_sub, Int.mul_sub, hab]; omega
    rwa [heq] at hsum
  have hlin : (c:Int) ∣ (v.k - a*g1.k - b*g2.k) := by
    have hvk : (c:Int) ∣ (v.k - (a*(τ:Int) + b*(i:Int))) := by
      have := Int.dvd_add hk hbai
      have heq : (v.k - (a'*t1 + b'*t2)) + ((a'*t1 + b'*t2) - (a*(τ:Int) + b*(i:Int))) = v.k - (a*(τ:Int) + b*(i:Int)) := by omega
      rwa [heq] at this
    have heq : v.k - a*g1.k - b*g2.k = v.k - (a*(τ:Int) + b*(i:Int)) := by
      show v.k - a*(τ:Int) - b*(i:Int) = v.k - (a*(τ:Int) + b*(i:Int))
      omega
    rw [heq]; exact hvk
  have hdvd : (c:Int) ∣ (v.k - (hpow g1 a * hpow g2 b).k) := by
    rw [H.mul_k]
    have hcomb : v.k - ((hpow g1 a).k + (hpow g2 b).k + (hpow g1 a).i*(hpow g2 b).j)
        = (v.k - a*g1.k - b*g2.k) - (((hpow g1 a).k - a*g1.k) + ((hpow g2 b).k - b*g2.k) + (hpow g1 a).i*(hpow g2 b).j) := by omega
    rw [hcomb]
    exact Int.dvd_sub hlin (Int.dvd_add (Int.dvd_add hua hg2) hcr)
  obtain ⟨k, hkeq⟩ := hdvd
  have heqv : v = hpow g1 a * hpow g2 b * hpow zc k := by
    have hzci : zc.i = 0 := rfl
    apply H.ext
    · rw [H.mul_i, hpow_i]; show v.i = (hpow g1 a * hpow g2 b).i + k*(0:Int); rw [hwi]; simp
    · rw [H.mul_j, hpow_j]; show v.j = (hpow g1 a * hpow g2 b).j + k*(0:Int); rw [hwj]; simp
    · rw [H.mul_k, hpow_j, hpow_k_zero zc hzci]
      show v.k = (hpow g1 a * hpow g2 b).k + k*(c:Int) + (hpow g1 a * hpow g2 b).i*(k*(0:Int))
      have hkeq2 : v.k - (hpow g1 a * hpow g2 b).k = (c:Int)*k := hkeq
      have hcomm : k*(c:Int) = (c:Int)*k := by ac_rfl
      omega
  rw [heqv]
  exact BGenMem.mul (BGenMem.mul (bGenMem_hpow c r s i τ BGenMem.g1 a) (bGenMem_hpow c r s i τ BGenMem.g2 b))
    (bGenMem_hpow c r s i τ BGenMem.zc k)

/-- **The HNF-vs-generator-lattice equality for B.** `memN (BShapeGen …)`
— the HNF lattice — equals `BGenMem` — the subgroup of `H` generated by
the raw recon B generators `g1=⟨cr,cr,τ⟩`, `g2=⟨cs,−cs,i⟩`, `zc=⟨0,0,c⟩`.
Both directions. -/
theorem memN_iff_BGenMem (c r s i τ : Nat) (α β : Int) (hαβ : α*(r:Int)+β*(s:Int)=1)
    (hs : 0 < s) (hrs : s < r) (hc : 0 < c) (v : H) :
    memN (BShapeGen c r s i τ α β hαβ hs hrs hc) v ↔ BGenMem c r s i τ v :=
  ⟨fun h => memN_imp_bGenMem c r s i τ α β hαβ hs hrs hc h,
   fun h => bGenMem_imp_memN c r s i τ α β hαβ hs hrs hc h⟩


/-! ### Exhaustion, step 1 — the σ-stability slope congruence.

Every σ-stable census shape has its plane lattice forced into the
`ω²≡1` shadow: `e11 ∣ e12`, `e11 ∣ e22`, and the slope `n = e12/e11`,
index `d = e22/e11` satisfy `d ∣ (n²−1)` (`n² ≡ 1 mod d`). This is the
common root of BOTH families — it is what splits, by the two square
roots of 1 mod d, into the rhombic (X) and rectangular (B) cases. Pure
extraction from the two swap-row memberships. -/
theorem isXB_slope_congruence (P : Shape) (hXB : IsXB P) :
    ∃ n d : Int, (P.e12 : Int) = n * (P.e11 : Int)
      ∧ (P.e22 : Int) = d * (P.e11 : Int) ∧ d ∣ (n*n - 1) := by
  have he11 : (P.e11 : Int) ≠ 0 := by have := P.pos11; omega
  rw [isXB_iff_rows] at hXB
  obtain ⟨⟨a, b, ha1, hb1, _⟩, ⟨a', b', ha2, hb2, _⟩⟩ := hXB
  simp only [row1H, row2H, frameH] at ha1 hb1 ha2 hb2
  refine ⟨a, a', ha1, ha2, -b, ?_⟩
  have hexp : a*(a*(P.e11:Int)) + b*(a'*(P.e11:Int)) = (a*a + b*a')*(P.e11:Int) := by
    have l1 : a*(a*(P.e11:Int)) = (a*a)*(P.e11:Int) := by ac_rfl
    have l2 : b*(a'*(P.e11:Int)) = (b*a')*(P.e11:Int) := by ac_rfl
    rw [l1, l2, ← Int.add_mul]
  rw [ha1, ha2] at hb1
  have hkey : (P.e11 : Int) = (a*a + b*a') * (P.e11 : Int) := hb1.trans hexp
  have h1 : (1 - (a*a + b*a')) * (P.e11:Int) = 0 := by rw [Int.sub_mul, Int.one_mul]; omega
  rcases Int.mul_eq_zero.mp h1 with h | h
  · have hsum : a*a + b*a' = 1 := by omega
    have hcm : a' * (-b) = -(a' * b) := by rw [Int.mul_neg]
    have hcm2 : a' * b = b * a' := by ac_rfl
    rw [hcm, hcm2]; omega
  · exact absurd h he11

/-- **Exhaustion, central conditions.** The two swap-row `.k` memberships
(the parts the slope congruence discards) give, with `c = m = e11`,
`n = e12/e11`, `d = e22/e11`, and `B` the plane coefficient `1 = n²+B·d`:
`c ∣ (1+n)·t1 + B·t2` (row1) and `c ∣ (n−1)·t2 − d·t1` (row2). -/
theorem isXB_central_conditions (P : Shape) (hXB : IsXB P) (hm : P.m = P.e11) :
    ∃ n d B : Int,
      (P.e12 : Int) = n * (P.e11 : Int) ∧
      (P.e22 : Int) = d * (P.e11 : Int) ∧
      1 = n * n + B * d ∧
      (P.e11 : Int) ∣ ((1 + n) * (P.t1 : Int) + B * (P.t2 : Int)) ∧
      (P.e11 : Int) ∣ ((n - 1) * (P.t2 : Int) - d * (P.t1 : Int)) := by
  have he11 : (P.e11 : Int) ≠ 0 := by have := P.pos11; omega
  rw [isXB_iff_rows] at hXB
  obtain ⟨⟨a, b, ha1, hb1, hk1⟩, ⟨a', b', ha2, hb2, hk2⟩⟩ := hXB
  simp only [row1H, row2H, frameH] at ha1 hb1 ha2 hb2 hk1 hk2
  -- a' ≠ 0 (since e22 = a'·e11 > 0)
  have ha'0 : a' ≠ 0 := by
    intro h0; rw [h0, Int.zero_mul] at ha2
    have : (0 : Int) < (P.e22 : Int) := by have := P.pos22; exact_mod_cast this
    omega
  -- b' = −a (from the row2 .j membership)
  have hb'eq : b' = -a := by
    rw [ha1, ha2] at hb2
    have hfac : a' * (a * (P.e11 : Int)) + b' * (a' * (P.e11 : Int))
        = (a' * (a + b')) * (P.e11 : Int) := by
      have l1 : a' * (a * (P.e11 : Int)) = (a' * a) * (P.e11 : Int) := by ac_rfl
      have l2 : b' * (a' * (P.e11 : Int)) = (a' * b') * (P.e11 : Int) := by ac_rfl
      rw [l1, l2, ← Int.add_mul, Int.mul_add]
    rw [hfac] at hb2
    have hz : a' * (a + b') = 0 := by
      rcases Int.mul_eq_zero.mp hb2.symm with h | h
      · exact h
      · exact absurd h he11
    rcases Int.mul_eq_zero.mp hz with h | h
    · exact absurd h ha'0
    · omega
  refine ⟨a, a', b, ha1, ha2, ?_, ?_, ?_⟩
  · -- 1 = a·a + b·a'
    rw [ha1, ha2] at hb1
    have hexp : a * (a * (P.e11 : Int)) + b * (a' * (P.e11 : Int))
        = (a * a + b * a') * (P.e11 : Int) := by
      have l1 : a * (a * (P.e11 : Int)) = (a * a) * (P.e11 : Int) := by ac_rfl
      have l2 : b * (a' * (P.e11 : Int)) = (b * a') * (P.e11 : Int) := by ac_rfl
      rw [l1, l2, ← Int.add_mul]
    have hkey : (P.e11 : Int) = (a * a + b * a') * (P.e11 : Int) := hb1.trans hexp
    have h1 : (1 - (a * a + b * a')) * (P.e11 : Int) = 0 := by
      rw [Int.sub_mul, Int.one_mul]; omega
    rcases Int.mul_eq_zero.mp h1 with h | h
    · omega
    · exact absurd h he11
  · -- c ∣ (1+a)·t1 + b·t2
    rw [hm, ha1] at hk1
    have hYZ : (P.e11 : Int) * (a * (P.e11 : Int)) - (P.t1 : Int) - (a * (P.t1 : Int) + b * (P.t2 : Int))
        = (P.e11 : Int) * (a * (P.e11 : Int)) - ((1 + a) * (P.t1 : Int) + b * (P.t2 : Int)) := by
      rw [Int.add_mul, Int.one_mul]; omega
    rw [hYZ] at hk1
    have hY : (P.e11 : Int) ∣ (P.e11 : Int) * (a * (P.e11 : Int)) := Int.dvd_mul_right _ _
    have hsub := Int.dvd_sub hY hk1
    have hZ : (P.e11 : Int) * (a * (P.e11 : Int))
        - ((P.e11 : Int) * (a * (P.e11 : Int)) - ((1 + a) * (P.t1 : Int) + b * (P.t2 : Int)))
        = (1 + a) * (P.t1 : Int) + b * (P.t2 : Int) := by omega
    rwa [hZ] at hsub
  · -- c ∣ (a−1)·t2 − a'·t1
    rw [hm, hb'eq] at hk2
    have hZ : (0 : Int) * (P.e22 : Int) - (P.t2 : Int) - (a' * (P.t1 : Int) + (-a) * (P.t2 : Int))
        = (a - 1) * (P.t2 : Int) - a' * (P.t1 : Int) := by
      rw [Int.zero_mul, Int.sub_mul, Int.one_mul, Int.neg_mul]; omega
    rwa [hZ] at hk2

/-- **Central conditions mod `m`** (no `m=e11` hypothesis). Same plane data
`n,d,B` (via `e11`), but the two central divisibilities are mod `P.m` (the
`.k` memberships unrewritten; `m ∣ e11·e12` via `dvd11`). The cover for the
`m < e11` reduction uses this. -/
theorem isXB_central_conditions_m (P : Shape) (hXB : IsXB P) :
    ∃ n d B : Int,
      (P.e12 : Int) = n * (P.e11 : Int) ∧
      (P.e22 : Int) = d * (P.e11 : Int) ∧
      1 = n * n + B * d ∧
      (P.m : Int) ∣ ((1 + n) * (P.t1 : Int) + B * (P.t2 : Int)) ∧
      (P.m : Int) ∣ ((n - 1) * (P.t2 : Int) - d * (P.t1 : Int)) := by
  have he11 : (P.e11 : Int) ≠ 0 := by have := P.pos11; omega
  rw [isXB_iff_rows] at hXB
  obtain ⟨⟨a, b, ha1, hb1, hk1⟩, ⟨a', b', ha2, hb2, hk2⟩⟩ := hXB
  simp only [row1H, row2H, frameH] at ha1 hb1 ha2 hb2 hk1 hk2
  have ha'0 : a' ≠ 0 := by
    intro h0; rw [h0, Int.zero_mul] at ha2
    have : (0 : Int) < (P.e22 : Int) := by have := P.pos22; exact_mod_cast this
    omega
  have hb'eq : b' = -a := by
    rw [ha1, ha2] at hb2
    have hfac : a' * (a * (P.e11 : Int)) + b' * (a' * (P.e11 : Int))
        = (a' * (a + b')) * (P.e11 : Int) := by
      have l1 : a' * (a * (P.e11 : Int)) = (a' * a) * (P.e11 : Int) := by ac_rfl
      have l2 : b' * (a' * (P.e11 : Int)) = (a' * b') * (P.e11 : Int) := by ac_rfl
      rw [l1, l2, ← Int.add_mul, Int.mul_add]
    rw [hfac] at hb2
    have hz : a' * (a + b') = 0 := by
      rcases Int.mul_eq_zero.mp hb2.symm with h | h
      · exact h
      · exact absurd h he11
    rcases Int.mul_eq_zero.mp hz with h | h
    · exact absurd h ha'0
    · omega
  refine ⟨a, a', b, ha1, ha2, ?_, ?_, ?_⟩
  · rw [ha1, ha2] at hb1
    have hexp : a * (a * (P.e11 : Int)) + b * (a' * (P.e11 : Int))
        = (a * a + b * a') * (P.e11 : Int) := by
      have l1 : a * (a * (P.e11 : Int)) = (a * a) * (P.e11 : Int) := by ac_rfl
      have l2 : b * (a' * (P.e11 : Int)) = (b * a') * (P.e11 : Int) := by ac_rfl
      rw [l1, l2, ← Int.add_mul]
    have hkey : (P.e11 : Int) = (a * a + b * a') * (P.e11 : Int) := hb1.trans hexp
    have h1 : (1 - (a * a + b * a')) * (P.e11 : Int) = 0 := by
      rw [Int.sub_mul, Int.one_mul]; omega
    rcases Int.mul_eq_zero.mp h1 with h | h
    · omega
    · exact absurd h he11
  · -- P.m ∣ (1+a)·t1 + b·t2
    have hmdvd : (P.m : Int) ∣ ((P.e11 : Int) * (P.e12 : Int)) :=
      dvd_mul_right' (by exact_mod_cast P.dvd11) _
    have hYZ : (P.e11 : Int) * (P.e12 : Int) - (P.t1 : Int) - (a * (P.t1 : Int) + b * (P.t2 : Int))
        = (P.e11 : Int) * (P.e12 : Int) - ((1 + a) * (P.t1 : Int) + b * (P.t2 : Int)) := by
      rw [Int.add_mul, Int.one_mul]; omega
    rw [hYZ] at hk1
    have hsub := Int.dvd_sub hmdvd hk1
    have hZ : (P.e11 : Int) * (P.e12 : Int)
        - ((P.e11 : Int) * (P.e12 : Int) - ((1 + a) * (P.t1 : Int) + b * (P.t2 : Int)))
        = (1 + a) * (P.t1 : Int) + b * (P.t2 : Int) := by omega
    rwa [hZ] at hsub
  · -- P.m ∣ (a−1)·t2 − a'·t1
    rw [hb'eq] at hk2
    have hZ : (0 : Int) * (P.e22 : Int) - (P.t2 : Int) - (a' * (P.t1 : Int) + (-a) * (P.t2 : Int))
        = (a - 1) * (P.t2 : Int) - a' * (P.t1 : Int) := by
      rw [Int.zero_mul, Int.sub_mul, Int.one_mul, Int.neg_mul]; omega
    rwa [hZ] at hk2

/-! ### Exhaustion, central recovery — generic algebra helpers
(`int_dsq`/`dsq_id1` moved up to the signed-identity block). -/

/-- **Bézout-combine divisibility.** With an explicit Bézout `p·x+q·y=1`,
`c ∣ x·W` and `c ∣ y·W` give `c ∣ W` (since `W = p·(x·W)+q·(y·W)`). -/
theorem combo_dvd (c x y W p q : Int) (hpq : p * x + q * y = 1)
    (hx : c ∣ x * W) (hy : c ∣ y * W) : c ∣ W := by
  have hW : W = p * (x * W) + q * (y * W) := by
    have e : p * (x * W) + q * (y * W) = (p * x + q * y) * W := by
      rw [Int.add_mul]
      have a1 : p * (x * W) = (p * x) * W := by ac_rfl
      have a2 : q * (y * W) = (q * y) * W := by ac_rfl
      rw [a1, a2]
    rw [e, hpq, Int.one_mul]
  rw [hW]
  exact Int.dvd_add (dvd_mul_left' hx p) (dvd_mul_left' hy q)

/-- **X central recovery, the line.** From the two central divisibilities
and the recovered plane data (`A·r+B·s=1`, `A·s+B·r=n`, `d=r²−s²`, `d≠0`,
plane `1=n²+B'·d`), the σ-stable central line `c ∣ (r+s)·T1 − (B−A)·T2`.
The two conditions give `c∣(A+B)·W` (via id1: `B'=A²−B²`) and `c∣(r−s)·W`,
and `s·(A+B)+A·(r−s)=1` (just `A·r+B·s=1` rearranged) Bézout-combines them. -/
theorem central_recover_line (c A B r s n d B' T1 T2 : Int)
    (h1 : A * r + B * s = 1) (hn : A * s + B * r = n) (hdrs : d = r * r - s * s)
    (hd0 : d ≠ 0) (hBeq : 1 = n * n + B' * d)
    (hc1 : c ∣ ((1 + n) * T1 + B' * T2))
    (hc2 : c ∣ ((n - 1) * T2 - d * T1)) :
    c ∣ ((r + s) * T1 - (B - A) * T2) := by
  have hBval : B' = A * A - B * B := by
    have hid := dsq_id1 A B r s n d h1 hn hdrs
    have h0 : ((A * A - B * B) - B') * d = 0 := by rw [Int.sub_mul]; omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · omega
    · exact absurd h hd0
  have P1 : (A + B) * (r + s) = 1 + n := by
    have e : (A + B) * (r + s) = (A * r + B * s) + (A * s + B * r) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [e, h1, hn]
  have P2 : (A + B) * (B - A) = B * B - A * A := by
    have hd := int_dsq B A
    have hc : (A + B) * (B - A) = (B - A) * (B + A) := by ac_rfl
    rw [hc]; exact hd
  have hL1eq : (1 + n) * T1 + (A * A - B * B) * T2
      = (A + B) * ((r + s) * T1 - (B - A) * T2) := by
    rw [Int.mul_sub]
    have a1 : (A + B) * ((r + s) * T1) = ((A + B) * (r + s)) * T1 := by ac_rfl
    have a2 : (A + B) * ((B - A) * T2) = ((A + B) * (B - A)) * T2 := by ac_rfl
    rw [a1, a2, P1, P2]
    have a3 : (A * A - B * B) * T2 = -((B * B - A * A) * T2) := by
      rw [show A * A - B * B = -(B * B - A * A) by omega, Int.neg_mul]
    omega
  have hAW : c ∣ (A + B) * ((r + s) * T1 - (B - A) * T2) := by
    rw [hBval] at hc1; rw [hL1eq] at hc1; exact hc1
  have hd2 : (r - s) * (r + s) = d := by rw [int_dsq r s, ← hdrs]
  have hru : (r - s) * (B - A) = n - 1 := by
    have e : (r - s) * (B - A) = (A * s + B * r) - (A * r + B * s) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have b1 : r * B = B * r := by ac_rfl
      have b2 : r * A = A * r := by ac_rfl
      have b3 : s * B = B * s := by ac_rfl
      have b4 : s * A = A * s := by ac_rfl
      omega
    rw [e, h1, hn]
  have hL2eq : (n - 1) * T2 - d * T1
      = -((r - s) * ((r + s) * T1 - (B - A) * T2)) := by
    rw [Int.mul_sub]
    have a1 : (r - s) * ((r + s) * T1) = ((r - s) * (r + s)) * T1 := by ac_rfl
    have a2 : (r - s) * ((B - A) * T2) = ((r - s) * (B - A)) * T2 := by ac_rfl
    rw [a1, a2, hd2, hru]; omega
  have hRW : c ∣ (r - s) * ((r + s) * T1 - (B - A) * T2) := by
    rw [hL2eq] at hc2
    exact (Int.dvd_neg).mp hc2
  have hbez : s * (A + B) + A * (r - s) = 1 := by
    rw [Int.mul_add, Int.mul_sub]
    have c1 : s * A = A * s := by ac_rfl
    have c2 : s * B = B * s := by ac_rfl
    omega
  exact combo_dvd c (A + B) (r - s) ((r + s) * T1 - (B - A) * T2) s A hbez hAW hRW

/-- **X central recovery, the index.** With the line `c ∣ W` (W = the
σ-stable central line) and the unimodular relation `s·(B−A)+A·(r+s)=1`,
the raw index `i = s·T1 + A·T2` satisfies `c ∣ T1−(B−A)·i` (=`A·W`) and
`c ∣ T2−(r+s)·i` (=`−s·W`). -/
theorem central_recover_i (c A B r s T1 T2 : Int)
    (hsu : s * (B - A) + A * (r + s) = 1)
    (hW : c ∣ ((r + s) * T1 - (B - A) * T2)) :
    c ∣ (T1 - (B - A) * (s * T1 + A * T2)) ∧
    c ∣ (T2 - (r + s) * (s * T1 + A * T2)) := by
  have hsuc : (B - A) * s + A * (r + s) = 1 := by
    have hcomm : s * (B - A) = (B - A) * s := by ac_rfl
    omega
  refine ⟨?_, ?_⟩
  · have key : T1 - (B - A) * (s * T1 + A * T2)
        = A * ((r + s) * T1 - (B - A) * T2) := by
      rw [Int.mul_add, Int.mul_sub]
      have e1 : (B - A) * (s * T1) = ((B - A) * s) * T1 := by ac_rfl
      have e2 : A * ((r + s) * T1) = (A * (r + s)) * T1 := by ac_rfl
      have e3 : (B - A) * (A * T2) = (A * (B - A)) * T2 := by ac_rfl
      have e4 : A * ((B - A) * T2) = (A * (B - A)) * T2 := by ac_rfl
      rw [e1, e2, e3, e4]
      have hmulT1 : ((B - A) * s) * T1 + (A * (r + s)) * T1 = T1 := by
        calc ((B - A) * s) * T1 + (A * (r + s)) * T1
            = ((B - A) * s + A * (r + s)) * T1 := by rw [Int.add_mul]
          _ = 1 * T1 := by rw [hsuc]
          _ = T1 := by rw [Int.one_mul]
      omega
    rw [key]; exact dvd_mul_left' hW A
  · have key : T2 - (r + s) * (s * T1 + A * T2)
        = (-s) * ((r + s) * T1 - (B - A) * T2) := by
      rw [Int.mul_add, Int.mul_sub]
      have e1 : (r + s) * (s * T1) = (s * (r + s)) * T1 := by ac_rfl
      have e2 : (r + s) * (A * T2) = (A * (r + s)) * T2 := by ac_rfl
      have e3 : (-s) * ((r + s) * T1) = -((s * (r + s)) * T1) := by
        rw [Int.neg_mul]; have h : s * ((r + s) * T1) = (s * (r + s)) * T1 := by ac_rfl
        rw [h]
      have e4 : (-s) * ((B - A) * T2) = -((s * (B - A)) * T2) := by
        rw [Int.neg_mul]; have h : s * ((B - A) * T2) = (s * (B - A)) * T2 := by ac_rfl
        rw [h]
      rw [e1, e2, e3, e4]
      have hmulT2 : T2 - (A * (r + s)) * T2 = (s * (B - A)) * T2 := by
        have hco : s * (B - A) = 1 - A * (r + s) := by omega
        rw [hco, Int.sub_mul, Int.one_mul]
      omega
    rw [key]; exact dvd_mul_left' hW (-s)

/-- **Shape equality from the 6 data fields** (no `@[ext]` on `Shape`; the
proof fields are irrelevant by the kernel's definitional proof
irrelevance). -/
theorem shape_ext_data {P Q : Shape}
    (h11 : P.e11 = Q.e11) (h12 : P.e12 = Q.e12) (h22 : P.e22 = Q.e22)
    (hm : P.m = Q.m) (ht1 : P.t1 = Q.t1) (ht2 : P.t2 = Q.t2) : P = Q := by
  cases P; cases Q
  simp only at h11 h12 h22 hm ht1 ht2
  subst h11; subst h12; subst h22; subst hm; subst ht1; subst ht2
  rfl

/-- `intToFinP` reduces mod `n`: `n ∣ (↑(intToFinP n a).val − a)`. -/
theorem intToFinP_val_dvd (n : Nat) [NeZero n] (a : Int) :
    (n : Int) ∣ (((intToFinP n a).val : Int) - a) := by
  have hv : ((intToFinP n a).val : Int) = a - (n : Int) * (a.ediv (n : Int)) := by
    rw [intToFinP_val_int]; exact Int.emod_def a (n : Int)
  rw [hv]
  exact ⟨-(a.ediv (n : Int)), by rw [Int.mul_neg]; omega⟩

/-- **The twist-field bridge.** If `n ∣ (t − x·a)` then the reduced index
`i = (intToFinP n a).val` satisfies `n ∣ (x·i − t)` — so a raw central
congruence transports to the `intToFinP` field. -/
theorem twist_field_dvd (n : Nat) [NeZero n] (x t a : Int)
    (hr : (n : Int) ∣ (t - x * a)) :
    (n : Int) ∣ (x * ((intToFinP n a).val : Int) - t) := by
  have hb := intToFinP_val_dvd n a
  have step1 : (n : Int) ∣ x * (((intToFinP n a).val : Int) - a) := dvd_mul_left' hb x
  have hcombo := Int.dvd_sub step1 hr
  have heq : x * (((intToFinP n a).val : Int) - a) - (t - x * a)
      = x * ((intToFinP n a).val : Int) - t := by rw [Int.mul_sub]; omega
  rwa [heq] at hcombo

/-- **X assembly from matched data.** Given a slope-matched signed family
(`e12=XGenNS·c`, `e22=XGenDS·c`) and a `Nat` index `i` whose two twist
congruences hold mod `c=e11`, `P = XShapeGenS …`. (Just `shape_ext_data`:
the data fields match by the casts and `intToFinP_eq_of_dvd_sub`.) -/
theorem xshape_fields (P : Shape) (hm : P.m = P.e11) (hc : 0 < P.e11)
    (r : Nat) (s α β : Int) (hrs : s.natAbs < r) (hαβ : α * (r : Int) + β * s = 1)
    (hn : (P.e12 : Int) = (XGenNS r s α β : Int) * (P.e11 : Int))
    (hd : (P.e22 : Int) = (XGenDS r s : Int) * (P.e11 : Int))
    (i : Nat)
    (hdi1 : (P.e11 : Int) ∣ ((XGenBS r s α β - XGenAS r s α β) * (i : Int) - (P.t1 : Int)))
    (hdi2 : (P.e11 : Int) ∣ (((r : Int) + s) * (i : Int) - (P.t2 : Int))) :
    P = XShapeGenS P.e11 r i s α β hαβ hrs hc := by
  letI : NeZero P.e11 := ⟨by omega⟩
  apply shape_ext_data
  · rfl
  · show P.e12 = P.e11 * XGenNS r s α β
    have h : (P.e12 : Int) = ((P.e11 * XGenNS r s α β : Nat) : Int) := by
      rw [Int.natCast_mul, hn]; exact Int.mul_comm _ _
    exact_mod_cast h
  · show P.e22 = P.e11 * XGenDS r s
    have h : (P.e22 : Int) = ((P.e11 * XGenDS r s : Nat) : Int) := by
      rw [Int.natCast_mul, hd]; exact Int.mul_comm _ _
    exact_mod_cast h
  · show P.m = P.e11; exact hm
  · show P.t1 = (intToFinP P.e11 ((XGenBS r s α β - XGenAS r s α β) * (i : Int))).val
    symm
    rw [intToFinP_eq_of_dvd_sub P.e11 hdi1]
    apply intToFinP_val_eq_of_emod
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le P.t1)
      (by have := P.t1_lt; rw [hm] at this; exact_mod_cast this)
  · show P.t2 = (intToFinP P.e11 (((r : Int) + s) * (i : Int))).val
    symm
    rw [intToFinP_eq_of_dvd_sub P.e11 hdi2]
    apply intToFinP_val_eq_of_emod
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le P.t2)
      (by have := P.t2_lt; rw [hm] at this; exact_mod_cast this)

/-- **X exhaustion, the matched branch.** Given `IsXB P`, `P.m=P.e11`, and a
slope-matched signed family (`e12=XGenNS·e11`, `e22=XGenDS·e11`), there is a
`Nat` index `i` with `P = XShapeGenS …`. (Central conditions → recover the
line → recover `i` → `twist_field_dvd` → `xshape_fields`.) -/
theorem xshape_match (P : Shape) (hXB : IsXB P) (hm : P.m = P.e11)
    (r : Nat) (s α β : Int) (hrs : s.natAbs < r) (hαβ : α * (r : Int) + β * s = 1)
    (hn : (P.e12 : Int) = (XGenNS r s α β : Int) * (P.e11 : Int))
    (hd : (P.e22 : Int) = (XGenDS r s : Int) * (P.e11 : Int)) :
    ∃ i : Nat, P = XShapeGenS P.e11 r i s α β hαβ hrs P.pos11 := by
  letI : NeZero P.e11 := ⟨by have := P.pos11; omega⟩
  have he11 : (P.e11 : Int) ≠ 0 := by have := P.pos11; exact_mod_cast (by omega : P.e11 ≠ 0)
  obtain ⟨n', d', B', hn', hd', hBeq, hcc1, hcc2⟩ := isXB_central_conditions P hXB hm
  have hn'eq : n' = (XGenNS r s α β : Int) := by
    have heq : n' * (P.e11 : Int) = (XGenNS r s α β : Int) * (P.e11 : Int) := by
      rw [← hn', ← hn]
    have h0 : (n' - (XGenNS r s α β : Int)) * (P.e11 : Int) = 0 := by rw [Int.sub_mul]; omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · omega
    · exact absurd h he11
  have hd'eq : d' = (XGenDS r s : Int) := by
    have heq : d' * (P.e11 : Int) = (XGenDS r s : Int) * (P.e11 : Int) := by
      rw [← hd', ← hd]
    have h0 : (d' - (XGenDS r s : Int)) * (P.e11 : Int) = 0 := by rw [Int.sub_mul]; omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · omega
    · exact absurd h he11
  subst hn'eq; subst hd'eq
  have hd0 : (XGenDS r s : Int) ≠ 0 := by
    have h : XGenDS r s ≠ 0 := by have := XGenDS_pos hrs; omega
    exact_mod_cast h
  have hW := central_recover_line (P.e11 : Int) (XGenAS r s α β) (XGenBS r s α β)
      (r : Int) s (XGenNS r s α β : Int) (XGenDS r s : Int) B' (P.t1 : Int) (P.t2 : Int)
      (XGenS_Ar_Bs r s α β hαβ) (XGenS_As_Br r s α β hrs) (XGenS_cast_d r s hrs)
      hd0 hBeq hcc1 hcc2
  obtain ⟨hri1, hri2⟩ := central_recover_i (P.e11 : Int) (XGenAS r s α β) (XGenBS r s α β)
      (r : Int) s (P.t1 : Int) (P.t2 : Int) (XGenS_su_Av r s α β hαβ) hW
  refine ⟨(intToFinP P.e11 (s * (P.t1 : Int) + XGenAS r s α β * (P.t2 : Int))).val, ?_⟩
  apply xshape_fields P hm P.pos11 r s α β hrs hαβ hn hd
  · exact twist_field_dvd P.e11 (XGenBS r s α β - XGenAS r s α β) (P.t1 : Int)
      (s * (P.t1 : Int) + XGenAS r s α β * (P.t2 : Int)) hri1
  · exact twist_field_dvd P.e11 ((r : Int) + s) (P.t2 : Int)
      (s * (P.t1 : Int) + XGenAS r s α β * (P.t2 : Int)) hri2

/-! ### Exhaustion, step 2 — the plane dichotomy (number theory).

From `n² ≡ 1 mod d`, recover coprime `(r,s)` with `d = r²−s²` (rhombic/X)
or `d = 2rs` (rectangular/B). The split is decided by `g₊·g₋` where
`g₊ = gcd(d,n+1)`, `g₋ = gcd(d,n−1)`: `= d` is X, `= 2d` is B. -/

/-- **Key lemma.** `d ∣ a·b ⟹ d ∣ gcd(d,a)·gcd(d,b)`. (With `g=gcd(d,a)`,
`d/g` is coprime to `a/g` and divides `b`, hence divides `gcd(d,b)`; then
`d = g·(d/g) ∣ g·gcd(d,b)`.) -/
theorem dvd_gcd_mul_gcd (d a b : Nat) (hd : 0 < d) (h : d ∣ a * b) :
    d ∣ Nat.gcd d a * Nat.gcd d b := by
  have hg : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_left a hd
  have hdvd : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
  have hdvda : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
  have hcop : (d / Nat.gcd d a).Coprime (a / Nat.gcd d a) := Nat.coprime_div_gcd_div_gcd hg
  have hd_eq : d = Nat.gcd d a * (d / Nat.gcd d a) := (Nat.mul_div_cancel' hdvd).symm
  have ha_eq : a = Nat.gcd d a * (a / Nat.gcd d a) := (Nat.mul_div_cancel' hdvda).symm
  have hd'b : (d / Nat.gcd d a) ∣ b := by
    apply hcop.dvd_of_dvd_mul_left
    have h2 : Nat.gcd d a * (d / Nat.gcd d a) ∣ Nat.gcd d a * ((a / Nat.gcd d a) * b) := by
      rw [← hd_eq]
      calc d ∣ a * b := h
        _ = Nat.gcd d a * ((a / Nat.gcd d a) * b) := by rw [← Nat.mul_assoc, ← ha_eq]
    exact (Nat.mul_dvd_mul_iff_left hg).mp h2
  have hd'gcd : (d / Nat.gcd d a) ∣ Nat.gcd d b := Nat.dvd_gcd (Nat.div_dvd_of_dvd hdvd) hd'b
  calc d = Nat.gcd d a * (d / Nat.gcd d a) := hd_eq
    _ ∣ Nat.gcd d a * Nat.gcd d b := Nat.mul_dvd_mul_left (Nat.gcd d a) hd'gcd

/-- **The `g₊·g₋ ∈ {d, 2d}` dichotomy.** With `n²≡1 mod d` (`d ∣
(n−1)(n+1)`), `g₋ = gcd(d,n−1)`, `g₊ = gcd(d,n+1)`: `d ∣ g₋·g₊` (key
lemma) and `g₋·g₊ ∣ 2d` (lcm∣d, gcd(g₋,g₊)∣2), so `g₋·g₊` is `d` (X) or
`2d` (B). -/
theorem gcd_prod_dichotomy (d n : Nat) (hd : 0 < d) (hn : 1 ≤ n)
    (h : d ∣ (n-1)*(n+1)) :
    Nat.gcd d (n-1) * Nat.gcd d (n+1) = d ∨ Nat.gcd d (n-1) * Nat.gcd d (n+1) = 2*d := by
  have hgm_pos : 0 < Nat.gcd d (n-1) := Nat.gcd_pos_of_pos_left (n-1) hd
  have hgp_pos : 0 < Nat.gcd d (n+1) := Nat.gcd_pos_of_pos_left (n+1) hd
  have hd_dvd : d ∣ Nat.gcd d (n-1) * Nat.gcd d (n+1) := dvd_gcd_mul_gcd d (n-1) (n+1) hd h
  have hgcd2 : Nat.gcd (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) ∣ 2 := by
    have h1 : Nat.gcd (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) ∣ (n-1) :=
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d (n-1))
    have h2 : Nat.gcd (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) ∣ (n+1) :=
      Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d (n+1))
    have h3 : (n+1) - (n-1) = 2 := by omega
    have := Nat.dvd_sub h2 h1
    rwa [h3] at this
  have hgmgp_2d : Nat.gcd d (n-1) * Nat.gcd d (n+1) ∣ 2 * d := by
    have hprod : Nat.gcd (Nat.gcd d (n-1)) (Nat.gcd d (n+1))
          * Nat.lcm (Nat.gcd d (n-1)) (Nat.gcd d (n+1))
        = Nat.gcd d (n-1) * Nat.gcd d (n+1) := Nat.gcd_mul_lcm _ _
    have hlcm_d : Nat.lcm (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) ∣ d :=
      Nat.lcm_dvd (Nat.gcd_dvd_left d (n-1)) (Nat.gcd_dvd_left d (n+1))
    rw [← hprod]
    exact Nat.mul_dvd_mul hgcd2 hlcm_d
  obtain ⟨k, hk⟩ := hd_dvd
  have hkdvd : k ∣ 2 := by
    have hx : d * k ∣ d * 2 := by rw [← hk, Nat.mul_comm d 2]; exact hgmgp_2d
    exact (Nat.mul_dvd_mul_iff_left hd).mp hx
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero] at hk
      have hpos : 0 < Nat.gcd d (n-1) * Nat.gcd d (n+1) := Nat.mul_pos hgm_pos hgp_pos
      omega
    · exact h0
  have hk2 : k ≤ 2 := Nat.le_of_dvd (by omega) hkdvd
  have hkv : k = 1 ∨ k = 2 := by omega
  rcases hkv with h1 | h2
  · left; rw [hk, h1, Nat.mul_one]
  · right; rw [hk, h2, Nat.mul_comm]

/-- **Int Bézout by hand-rolled extended Euclid** (core Lean has no
`Nat.gcdA`). `∃ x y, x·m + y·n = gcd m n`, by well-founded recursion on
`m` (mirrors `Nat.gcd m n = gcd (n % m) m`). -/
theorem exists_bezout : ∀ (m n : Nat),
    ∃ x y : Int, x * (m : Int) + y * (n : Int) = (Nat.gcd m n : Int)
  | 0, n => ⟨0, 1, by simp⟩
  | (m+1), n => by
    obtain ⟨x, y, hxy⟩ := exists_bezout (n % (m+1)) (m+1)
    have hgcd : Nat.gcd (m+1) n = Nat.gcd (n % (m+1)) (m+1) := Nat.gcd_succ m n
    have hqr : (n : Int) = ((m+1 : Nat) : Int) * (↑(n/(m+1)) : Int) + (↑(n%(m+1)) : Int) := by
      exact_mod_cast (Nat.div_add_mod n (m+1)).symm
    refine ⟨y - (↑(n/(m+1)) : Int) * x, x, ?_⟩
    rw [hgcd, ← hxy, hqr, Int.sub_mul, Int.mul_add]
    have hac : x * (((m+1 : Nat) : Int) * (↑(n/(m+1)) : Int))
        = (↑(n/(m+1)) : Int) * x * ((m+1 : Nat) : Int) := by ac_rfl
    rw [hac]; omega
  termination_by m _ => m
  decreasing_by exact Nat.mod_lt n (Nat.succ_pos m)

/-- Int Bézout from coprimality: `∃ α β, α·r + β·s = 1`. -/
theorem exists_int_bezout_of_coprime {r s : Nat} (h : Nat.Coprime r s) :
    ∃ α β : Int, α * (r : Int) + β * (s : Int) = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_bezout r s
  refine ⟨x, y, ?_⟩
  rw [hxy]
  have : Nat.gcd r s = 1 := h
  rw [this]; rfl

/-- Difference of squares in `Nat`, in the form used by plane recovery. -/
theorem add_mul_sub_eq_sq_sub_sq {r s : Nat} (h : s ≤ r) :
    (r + s) * (r - s) = r * r - s * s := by
  rw [Nat.add_mul, Nat.mul_sub, Nat.mul_sub]
  have hrs : r * s ≤ r * r := Nat.mul_le_mul_left r h
  have hss : s * s ≤ r * s := Nat.mul_le_mul_right s h
  have hcomm : s * r = r * s := Nat.mul_comm s r
  omega

/-- Plane recovery, rhombic branch.  This is the `g₋·g₊ = d` case of the
exhaustion argument: the two gcd factors are the same-parity factors
`r-s` and `r+s`, and the coprimality crack removes their common factor. -/
theorem isXB_plane_recovery_X_of_gcd_prod (d n : Nat) (hd : 0 < d) (hn : 1 ≤ n)
    (hroot : d ∣ (n-1)*(n+1))
    (hprod : Nat.gcd d (n-1) * Nat.gcd d (n+1) = d) :
    ∃ r s : Nat, Nat.Coprime r s ∧ s < r ∧ d = r*r - s*s := by
  have hgm1 : 1 ≤ Nat.gcd d (n-1) := Nat.gcd_pos_of_pos_left _ hd
  have hgp1 : 1 ≤ Nat.gcd d (n+1) := Nat.gcd_pos_of_pos_left _ hd
  have key2 : ∀ x, (2 ∣ Nat.gcd d x) ↔ (2 ∣ d ∧ 2 ∣ x) := fun x =>
    ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left d x), Nat.dvd_trans h (Nat.gcd_dvd_right d x)⟩,
     fun h => Nat.dvd_gcd h.1 h.2⟩
  have key4 : ∀ x, (4 ∣ Nat.gcd d x) ↔ (4 ∣ d ∧ 4 ∣ x) := fun x =>
    ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left d x), Nat.dvd_trans h (Nat.gcd_dvd_right d x)⟩,
     fun h => Nat.dvd_gcd h.1 h.2⟩
  have hHL : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) * min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = d := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h, Nat.mul_comm]; exact hprod
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]; exact hprod
  have hpar' : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) % 2
      = min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) % 2 := by
    have e1 := key2 (n-1); have e2 := key2 (n+1)
    have hp2 : (2 ∣ (n-1)) ↔ (2 ∣ (n+1)) := by omega
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h]; omega
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]; omega
  have hle : min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) ≤ max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h]; exact h
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]; exact h
  have hlo1 : 1 ≤ min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.min_eq_left h]; exact hgm1
    · rw [Nat.min_eq_right h]; exact hgp1
  have hHsplit : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n+1) ∧
        min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n-1)
      ∨ max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n-1) ∧
        min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n+1) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · exact Or.inl ⟨Nat.max_eq_right h, Nat.min_eq_left h⟩
    · exact Or.inr ⟨Nat.max_eq_left h, Nat.min_eq_right h⟩
  generalize hHdef : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = H at hHL hpar' hle hHsplit
  generalize hLdef : min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = L at hHL hpar' hle hlo1 hHsplit
  have h2H : 2 ∣ (H + L) := by omega
  have h2Hm : 2 ∣ (H - L) := by omega
  refine ⟨(H+L)/2, (H-L)/2, ?_, ?_, ?_⟩
  · have hrs1 : (H+L)/2 + (H-L)/2 = H := by omega
    have hrs2 : (H+L)/2 - (H-L)/2 = L := by omega
    have ha := Nat.gcd_dvd_left ((H+L)/2) ((H-L)/2)
    have hb := Nat.gcd_dvd_right ((H+L)/2) ((H-L)/2)
    have hg2 : Nat.gcd ((H+L)/2) ((H-L)/2) ∣ 2 := by
      have hHd : Nat.gcd ((H+L)/2) ((H-L)/2) ∣ H := by
        have h := Nat.dvd_add ha hb; rwa [hrs1] at h
      have hLd : Nat.gcd ((H+L)/2) ((H-L)/2) ∣ L := by
        have h := Nat.dvd_sub ha hb; rwa [hrs2] at h
      have hgHL : Nat.gcd ((H+L)/2) ((H-L)/2) ∣ Nat.gcd H L := Nat.dvd_gcd hHd hLd
      have hgmgp2 : Nat.gcd H L ∣ 2 := by
        have hd1 : Nat.gcd H L ∣ (n-1) := by
          rcases hHsplit with ⟨hH, hL⟩ | ⟨hH, hL⟩
          · rw [hL]; exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d (n-1))
          · rw [hH]; exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d (n-1))
        have hd2 : Nat.gcd H L ∣ (n+1) := by
          rcases hHsplit with ⟨hH, hL⟩ | ⟨hH, hL⟩
          · rw [hH]; exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d (n+1))
          · rw [hL]; exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d (n+1))
        have hsub := Nat.dvd_sub hd2 hd1
        have h2eq : (n+1) - (n-1) = 2 := by omega
        rwa [h2eq] at hsub
      exact Nat.dvd_trans hgHL hgmgp2
    have hne : Nat.gcd ((H+L)/2) ((H-L)/2) ≠ 2 := by
      intro h2eq
      have h2r : 2 ∣ (H+L)/2 := by have h := ha; rw [h2eq] at h; exact h
      have h2s : 2 ∣ (H-L)/2 := by have h := hb; rw [h2eq] at h; exact h
      have h2HH : 2 ∣ H := by omega
      have h2LL : 2 ∣ L := by omega
      have h4d : 4 ∣ d := by
        have h := Nat.mul_dvd_mul h2HH h2LL; rw [hHL] at h; exact h
      have hcase : (H % 4 = 0 ∧ L % 4 = 0) ∨ (H % 4 = 2 ∧ L % 4 = 2) := by omega
      rcases hHsplit with ⟨hH, hL⟩ | ⟨hH, hL⟩
      · have h2np : 2 ∣ (n+1) := ((key2 (n+1)).mp (hH ▸ h2HH)).2
        have h2nm : 2 ∣ (n-1) := ((key2 (n-1)).mp (hL ▸ h2LL)).2
        rcases hcase with ⟨hH0, hL0⟩ | ⟨hH2, hL2⟩
        · have h4np : 4 ∣ (n+1) := ((key4 (n+1)).mp (hH ▸ (by omega : 4 ∣ H))).2
          have h4nm : 4 ∣ (n-1) := ((key4 (n-1)).mp (hL ▸ (by omega : 4 ∣ L))).2
          omega
        · rcases (by omega : (4 ∣ (n+1)) ∨ (4 ∣ (n-1))) with h4 | h4
          · have hg := (key4 (n+1)).mpr ⟨h4d, h4⟩; rw [← hH] at hg; omega
          · have hg := (key4 (n-1)).mpr ⟨h4d, h4⟩; rw [← hL] at hg; omega
      · have h2nm : 2 ∣ (n-1) := ((key2 (n-1)).mp (hH ▸ h2HH)).2
        have h2np : 2 ∣ (n+1) := ((key2 (n+1)).mp (hL ▸ h2LL)).2
        rcases hcase with ⟨hH0, hL0⟩ | ⟨hH2, hL2⟩
        · have h4nm : 4 ∣ (n-1) := ((key4 (n-1)).mp (hH ▸ (by omega : 4 ∣ H))).2
          have h4np : 4 ∣ (n+1) := ((key4 (n+1)).mp (hL ▸ (by omega : 4 ∣ L))).2
          omega
        · rcases (by omega : (4 ∣ (n+1)) ∨ (4 ∣ (n-1))) with h4 | h4
          · have hg := (key4 (n+1)).mpr ⟨h4d, h4⟩; rw [← hL] at hg; omega
          · have hg := (key4 (n-1)).mpr ⟨h4d, h4⟩; rw [← hH] at hg; omega
    have hge : 1 ≤ Nat.gcd ((H+L)/2) ((H-L)/2) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hle2 := Nat.le_of_dvd (by omega) hg2
    show Nat.gcd ((H+L)/2) ((H-L)/2) = 1
    omega
  · omega
  · have hsr : (H-L)/2 ≤ (H+L)/2 := by omega
    have hrs1 : (H+L)/2 + (H-L)/2 = H := by omega
    have hrs2 : (H+L)/2 - (H-L)/2 = L := by omega
    have hexp := add_mul_sub_eq_sq_sub_sq hsr
    rw [hrs1, hrs2] at hexp
    omega

/-- Plane recovery, rectangular branch.  This is the `g₋·g₊ = 2d` case of
the exhaustion argument: after ordering the gcd factors, both are even and
`r = hi/2`, `s = lo/2`; the same coprimality crack gives `gcd r s = 1`. -/
theorem isXB_plane_recovery_B_of_gcd_prod (d n : Nat) (hd : 0 < d) (hn : 1 ≤ n)
    (hroot : d ∣ (n-1)*(n+1))
    (hprod : Nat.gcd d (n-1) * Nat.gcd d (n+1) = 2*d) :
    ∃ r s : Nat, Nat.Coprime r s ∧ 0 < s ∧ s ≤ r ∧ d = 2*r*s := by
  have hgm1 : 1 ≤ Nat.gcd d (n-1) := Nat.gcd_pos_of_pos_left _ hd
  have hgp1 : 1 ≤ Nat.gcd d (n+1) := Nat.gcd_pos_of_pos_left _ hd
  have key2 : ∀ x, (2 ∣ Nat.gcd d x) ↔ (2 ∣ d ∧ 2 ∣ x) := fun x =>
    ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left d x), Nat.dvd_trans h (Nat.gcd_dvd_right d x)⟩,
     fun h => Nat.dvd_gcd h.1 h.2⟩
  have hpar : Nat.gcd d (n-1) % 2 = Nat.gcd d (n+1) % 2 := by
    have e1 := key2 (n-1); have e2 := key2 (n+1)
    have hp2 : (2 ∣ (n-1)) ↔ (2 ∣ (n+1)) := by omega
    omega
  have hgmev : 2 ∣ Nat.gcd d (n-1) := by
    have hev : 2 ∣ (Nat.gcd d (n-1) * Nat.gcd d (n+1)) := ⟨d, hprod⟩
    rcases (by omega : Nat.gcd d (n-1) % 2 = 0 ∨ Nat.gcd d (n-1) % 2 = 1) with h0 | h1
    · omega
    · exfalso
      have hp1 : Nat.gcd d (n+1) % 2 = 1 := by omega
      have hm := Nat.mul_mod (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) 2
      rw [h1, hp1] at hm; omega
  have hgpev : 2 ∣ Nat.gcd d (n+1) := by omega
  have hHL : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) * min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = 2*d := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h, Nat.mul_comm]; exact hprod
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]; exact hprod
  have hHev : 2 ∣ max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h]; exact hgpev
    · rw [Nat.max_eq_left h]; exact hgmev
  have hLev : 2 ∣ min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.min_eq_left h]; exact hgmev
    · rw [Nat.min_eq_right h]; exact hgpev
  have hle : min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) ≤ max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h]; exact h
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]; exact h
  have hlo1 : 1 ≤ min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.min_eq_left h]; exact hgm1
    · rw [Nat.min_eq_right h]; exact hgp1
  have hHsplit : (max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n+1) ∧
        min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n-1))
      ∨ (max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n-1) ∧
        min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · exact Or.inl ⟨Nat.max_eq_right h, Nat.min_eq_left h⟩
    · exact Or.inr ⟨Nat.max_eq_left h, Nat.min_eq_right h⟩
  generalize hHdef : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = H at hHL hHev hle hHsplit
  generalize hLdef : min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = L at hHL hLev hle hlo1 hHsplit
  have h2Hc : 2*(H/2) = H := Nat.mul_div_cancel' hHev
  have h2Lc : 2*(L/2) = L := Nat.mul_div_cancel' hLev
  refine ⟨H/2, L/2, ?_, ?_, ?_, ?_⟩
  · have ha := Nat.gcd_dvd_left (H/2) (L/2)
    have hb := Nat.gcd_dvd_right (H/2) (L/2)
    have hgmgp2 : Nat.gcd H L ∣ 2 := by
      have hd1 : Nat.gcd H L ∣ (n-1) := by
        rcases hHsplit with ⟨hH, hL⟩ | ⟨hH, hL⟩
        · rw [hL]; exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d (n-1))
        · rw [hH]; exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d (n-1))
      have hd2 : Nat.gcd H L ∣ (n+1) := by
        rcases hHsplit with ⟨hH, hL⟩ | ⟨hH, hL⟩
        · rw [hH]; exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d (n+1))
        · rw [hL]; exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d (n+1))
      have hsub := Nat.dvd_sub hd2 hd1
      have h2eq : (n+1) - (n-1) = 2 := by omega
      rwa [h2eq] at hsub
    have hH2 : 2 * Nat.gcd (H/2) (L/2) ∣ H := by
      have h := Nat.mul_dvd_mul_left 2 ha; rwa [h2Hc] at h
    have hL2 : 2 * Nat.gcd (H/2) (L/2) ∣ L := by
      have h := Nat.mul_dvd_mul_left 2 hb; rwa [h2Lc] at h
    have hdvd2 : 2 * Nat.gcd (H/2) (L/2) ∣ 2 := Nat.dvd_trans (Nat.dvd_gcd hH2 hL2) hgmgp2
    have hle2 := Nat.le_of_dvd (by omega) hdvd2
    have hge : 1 ≤ Nat.gcd (H/2) (L/2) := Nat.gcd_pos_of_pos_left _ (by omega)
    show Nat.gcd (H/2) (L/2) = 1
    omega
  · omega
  · omega
  · have hexp : 2 * (2*(H/2)*(L/2)) = H * L := by
      have h1 : 2 * (2*(H/2)*(L/2)) = (2*(H/2)) * (2*(L/2)) := by ac_rfl
      rw [h1, h2Hc, h2Lc]
    omega

theorem isXB_plane_recovery (d n : Nat) (hd : 0 < d) (hn : 1 ≤ n)
    (hroot : d ∣ (n-1)*(n+1)) :
    (∃ r s : Nat, Nat.Coprime r s ∧ s < r ∧ d = r*r - s*s) ∨
    (∃ r s : Nat, Nat.Coprime r s ∧ 0 < s ∧ s ≤ r ∧ d = 2*r*s) := by
  by_cases hd1 : d = 1
  · subst d
    left
    refine ⟨1, 0, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
  · have hcases := gcd_prod_dichotomy d n hd hn hroot
    rcases hcases with hX | hB
    · left
      exact isXB_plane_recovery_X_of_gcd_prod d n hd hn hroot hX
    · right
      exact isXB_plane_recovery_B_of_gcd_prod d n hd hn hroot hB

/-! ### Slope-matching injectivity — a root of 1 mod d is determined by its
exact gcd pair `(gcd(d,x−1), gcd(d,x+1))`. The half-shift `x+d/2` cannot
preserve both exact gcds (it forces `A,B` both even, contra `gcd(A,B)=1`). -/

theorem root_gcd_pair_le {a b d x y : Nat} (ha : 0 < a) (hb : 0 < b)
    (hd : d = a * b) (hx1 : 1 ≤ x) (hyd : y < d) (hxy : x ≤ y)
    (hxa : Nat.gcd d (x-1) = a) (hxb : Nat.gcd d (x+1) = b)
    (hya : Nat.gcd d (y-1) = a) (hyb : Nat.gcd d (y+1) = b) : x = y := by
  have hax1 : a ∣ (x-1) := hxa ▸ Nat.gcd_dvd_right d (x-1)
  have hbx1 : b ∣ (x+1) := hxb ▸ Nat.gcd_dvd_right d (x+1)
  have hay1 : a ∣ (y-1) := hya ▸ Nat.gcd_dvd_right d (y-1)
  have hby1 : b ∣ (y+1) := hyb ▸ Nat.gcd_dvd_right d (y+1)
  have hadiff : a ∣ (y - x) := by
    have h := Nat.dvd_sub hay1 hax1; have he : (y-1) - (x-1) = y - x := by omega
    rwa [he] at h
  have hbdiff : b ∣ (y - x) := by
    have h := Nat.dvd_sub hby1 hbx1; have he : (y+1) - (x+1) = y - x := by omega
    rwa [he] at h
  have hg2 : Nat.gcd a b ∣ 2 := by
    have h1 : Nat.gcd a b ∣ (x-1) := Nat.dvd_trans (Nat.gcd_dvd_left a b) hax1
    have h2 : Nat.gcd a b ∣ (x+1) := Nat.dvd_trans (Nat.gcd_dvd_right a b) hbx1
    have h := Nat.dvd_sub h2 h1; have he : (x+1)-(x-1) = 2 := by omega
    rwa [he] at h
  have hgge : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  have hgle := Nat.le_of_dvd (by omega) hg2
  have hdiff_lt : y - x < d := by omega
  rcases (by omega : Nat.gcd a b = 1 ∨ Nat.gcd a b = 2) with hg1 | hg2'
  · -- coprime: a*b = d ∣ (y-x), y-x < d ⟹ 0
    have hcop : Nat.Coprime a b := hg1
    have habdvd : a * b ∣ (y - x) := hcop.mul_dvd_of_dvd_of_dvd hadiff hbdiff
    rw [← hd] at habdvd
    have : y - x = 0 := Nat.eq_zero_of_dvd_of_lt habdvd hdiff_lt
    omega
  · -- gcd = 2: lcm = d/2 ∣ (y-x); exclude the half-shift by parity
    obtain ⟨A, hA⟩ : 2 ∣ a := hg2' ▸ Nat.gcd_dvd_left a b
    obtain ⟨B, hB⟩ : 2 ∣ b := hg2' ▸ Nat.gcd_dvd_right a b
    have hApos : 0 < A := by omega
    have hBpos : 0 < B := by omega
    have hAB : Nat.gcd A B = 1 := by
      have h := Nat.gcd_mul_left 2 A B
      rw [← hA, ← hB, hg2'] at h; omega
    have hlcm : Nat.lcm a b ∣ (y - x) := Nat.lcm_dvd hadiff hbdiff
    have hab2 : a * b = 2*(2*A*B) := by rw [hA, hB]; ac_rfl
    have hlcmval : Nat.lcm a b = 2*A*B := by
      have h := Nat.gcd_mul_lcm a b
      rw [hg2', hab2] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
    have hd2L : d = 2*(2*A*B) := by rw [hd]; exact hab2
    rw [hlcmval] at hlcm
    obtain ⟨k, hk⟩ := hlcm
    have hk2 : k ≤ 1 := by
      rcases Nat.lt_or_ge k 2 with h | h
      · omega
      · exfalso
        have hkk : (2*A*B)*2 ≤ (2*A*B)*k := Nat.mul_le_mul (Nat.le_refl _) h
        omega
    rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
    · subst hk0; omega
    · subst hk1
      exfalso
      obtain ⟨t, ht⟩ := hax1
      obtain ⟨u, hu⟩ := hbx1
      have hbt : Nat.gcd b t = 1 := by
        have h := hxa; rw [hd, ht, Nat.gcd_mul_left] at h
        have h2 : a * Nat.gcd b t = a * 1 := by rw [Nat.mul_one]; exact h
        exact Nat.eq_of_mul_eq_mul_left ha h2
      have hau : Nat.gcd a u = 1 := by
        have h := hxb; rw [hd, hu, Nat.mul_comm a b, Nat.gcd_mul_left] at h
        have h2 : b * Nat.gcd a u = b * 1 := by rw [Nat.mul_one]; exact h
        exact Nat.eq_of_mul_eq_mul_left hb h2
      have htodd : ¬ 2 ∣ t := fun h2t => by
        have h : (2:Nat) ∣ Nat.gcd b t := Nat.dvd_gcd ⟨B, hB⟩ h2t
        rw [hbt] at h; omega
      have huodd : ¬ 2 ∣ u := fun h2u => by
        have h : (2:Nat) ∣ Nat.gcd a u := Nat.dvd_gcd ⟨A, hA⟩ h2u
        rw [hau] at h; omega
      have hy1eq : y - 1 = (2*A) * (t + B) := by
        have ht' : x - 1 = (2*A) * t := by rw [ht, hA]
        have e1 : (2*A)*(t+B) = (2*A)*t + (2*A)*B := by rw [Nat.mul_add]
        omega
      have hdABB : d = (2*A) * (2*B) := by rw [hd, hA, hB]
      have hgy1 : Nat.gcd ((2*A)*(2*B)) ((2*A)*(t+B)) = 2*A := by
        rw [← hdABB, ← hy1eq, hya, hA]
      rw [Nat.gcd_mul_left] at hgy1
      have hBtB : Nat.gcd (2*B) (t+B) = 1 := by
        have h2 : (2*A) * Nat.gcd (2*B) (t+B) = (2*A) * 1 := by rw [Nat.mul_one]; exact hgy1
        exact Nat.eq_of_mul_eq_mul_left (by omega) h2
      have hBeven : 2 ∣ B := by
        by_cases hBodd : 2 ∣ B
        · exact hBodd
        · exfalso
          have htB : (2:Nat) ∣ (t+B) := by omega
          have h : (2:Nat) ∣ Nat.gcd (2*B) (t+B) := Nat.dvd_gcd ⟨B, rfl⟩ htB
          rw [hBtB] at h; omega
      have hy1eqp : y + 1 = (2*B) * (u + A) := by
        have hu' : x + 1 = (2*B) * u := by rw [hu, hB]
        have e2 : (2*B)*(u+A) = (2*B)*u + (2*B)*A := by rw [Nat.mul_add]
        have ec : (2*B)*A = 2*A*B := by ac_rfl
        omega
      have hgy2 : Nat.gcd ((2*B)*(2*A)) ((2*B)*(u+A)) = 2*B := by
        have hcomm : (2*B)*(2*A) = (2*A)*(2*B) := by ac_rfl
        rw [hcomm, ← hdABB, ← hy1eqp, hyb, hB]
      rw [Nat.gcd_mul_left] at hgy2
      have hAuA : Nat.gcd (2*A) (u+A) = 1 := by
        have h2 : (2*B) * Nat.gcd (2*A) (u+A) = (2*B) * 1 := by rw [Nat.mul_one]; exact hgy2
        exact Nat.eq_of_mul_eq_mul_left (by omega) h2
      have hAeven : 2 ∣ A := by
        by_cases hAodd : 2 ∣ A
        · exact hAodd
        · exfalso
          have huA : (2:Nat) ∣ (u+A) := by omega
          have h : (2:Nat) ∣ Nat.gcd (2*A) (u+A) := Nat.dvd_gcd ⟨A, rfl⟩ huA
          rw [hAuA] at h; omega
      have hfin : (2:Nat) ∣ Nat.gcd A B := Nat.dvd_gcd hAeven hBeven
      rw [hAB] at hfin; omega

theorem root_gcd_pair_inj {a b d x y : Nat} (ha : 0 < a) (hb : 0 < b)
    (hd : d = a * b) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hxd : x < d) (hyd : y < d)
    (hxa : Nat.gcd d (x-1) = a) (hxb : Nat.gcd d (x+1) = b)
    (hya : Nat.gcd d (y-1) = a) (hyb : Nat.gcd d (y+1) = b) : x = y := by
  rcases Nat.le_total x y with hxy | hxy
  · exact root_gcd_pair_le ha hb hd hx1 hyd hxy hxa hxb hya hyb
  · exact (root_gcd_pair_le ha hb hd hy1 hxd hxy hya hyb hxa hxb).symm

/-- If `e = c·gm` (Int) and `gcd(gp, |c|)=1` and `d = gm·gp`, then
`gcd(d, |e|) = gm`. (The exact gcd from a factored multiple.) -/
theorem exact_gcd_of_factored {d gm gp : Nat} {e c : Int}
    (hd : d = gm * gp) (he : e = c * (gm : Int)) (hcop : Nat.gcd gp c.natAbs = 1) :
    Nat.gcd d e.natAbs = gm := by
  have h1 : e.natAbs = c.natAbs * gm := by
    rw [he, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hd, h1, Nat.mul_comm c.natAbs gm, Nat.gcd_mul_left, hcop, Nat.mul_one]

/-- `gcd(gp, β−α) = 1` when `gp = r+s` and `αr+βs=1` — because
`(β−α)s − 1 = −α·gp`, so any common divisor of `gp` and `β−α` divides 1. -/
theorem cofactor_coprime_gp {gp : Nat} {r s α β : Int}
    (hgp : (gp : Int) = r + s) (hαβ : α*r + β*s = 1) :
    Nat.gcd gp (β-α).natAbs = 1 := by
  have hdvd : (gp : Int) ∣ ((β-α)*s - 1) := by
    refine ⟨-α, ?_⟩
    rw [hgp]
    have e1 : (β-α)*s = β*s - α*s := by rw [Int.sub_mul]
    have e2 : (r+s)*(-α) = r*(-α) + s*(-α) := by rw [Int.add_mul]
    have e3 : r*(-α) = -(α*r) := by rw [Int.mul_neg, Int.mul_comm r α]
    have e4 : s*(-α) = -(α*s) := by rw [Int.mul_neg, Int.mul_comm s α]
    rw [e1, e2, e3, e4]; omega
  have hg_gp : ((Nat.gcd gp (β-α).natAbs : Nat) : Int) ∣ (gp : Int) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hg_c : ((Nat.gcd gp (β-α).natAbs : Nat) : Int) ∣ (β-α) :=
    (Int.dvd_natAbs).mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right gp (β-α).natAbs))
  have h1 : ((Nat.gcd gp (β-α).natAbs : Nat) : Int) ∣ ((β-α)*s - 1) := Int.dvd_trans hg_gp hdvd
  have h2 : ((Nat.gcd gp (β-α).natAbs : Nat) : Int) ∣ ((β-α)*s) := dvd_mul_right' hg_c s
  have h3 : ((Nat.gcd gp (β-α).natAbs : Nat) : Int) ∣ 1 := by
    have hsub := Int.dvd_sub h2 h1
    have he : (β-α)*s - ((β-α)*s - 1) = 1 := by omega
    rwa [he] at hsub
  have h4 : Nat.gcd gp (β-α).natAbs ∣ 1 := Int.ofNat_dvd.mp (by exact_mod_cast h3)
  exact Nat.dvd_one.mp h4

/-- `gcd(gm, α+β) = 1` when `gm = r−s` and `αr+βs=1` — `(α+β)s − 1 = −α·gm`. -/
theorem cofactor_coprime_gm {gm : Nat} {r s α β : Int}
    (hgm : (gm : Int) = r - s) (hαβ : α*r + β*s = 1) :
    Nat.gcd gm (α+β).natAbs = 1 := by
  have hdvd : (gm : Int) ∣ ((α+β)*s - 1) := by
    refine ⟨-α, ?_⟩
    rw [hgm]
    have e1 : (α+β)*s = α*s + β*s := by rw [Int.add_mul]
    have e2 : (r-s)*(-α) = r*(-α) - s*(-α) := by rw [Int.sub_mul]
    have e3 : r*(-α) = -(α*r) := by rw [Int.mul_neg, Int.mul_comm r α]
    have e4 : s*(-α) = -(α*s) := by rw [Int.mul_neg, Int.mul_comm s α]
    rw [e1, e2, e3, e4]; omega
  have hg_gp : ((Nat.gcd gm (α+β).natAbs : Nat) : Int) ∣ (gm : Int) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hg_c : ((Nat.gcd gm (α+β).natAbs : Nat) : Int) ∣ (α+β) :=
    (Int.dvd_natAbs).mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right gm (α+β).natAbs))
  have h1 : ((Nat.gcd gm (α+β).natAbs : Nat) : Int) ∣ ((α+β)*s - 1) := Int.dvd_trans hg_gp hdvd
  have h2 : ((Nat.gcd gm (α+β).natAbs : Nat) : Int) ∣ ((α+β)*s) := dvd_mul_right' hg_c s
  have h3 : ((Nat.gcd gm (α+β).natAbs : Nat) : Int) ∣ 1 := by
    have hsub := Int.dvd_sub h2 h1
    have he : (α+β)*s - ((α+β)*s - 1) = 1 := by omega
    rwa [he] at hsub
  have h4 : Nat.gcd gm (α+β).natAbs ∣ 1 := Int.ofNat_dvd.mp (by exact_mod_cast h3)
  exact Nat.dvd_one.mp h4

/-- `Nat.gcd d k = Int.gcd d k`, the Nat/Int gcd bridge. -/
theorem gcd_natCast_bridge (d k : Nat) : Nat.gcd d k = Int.gcd (d : Int) (k : Int) := by
  show Nat.gcd d k = Nat.gcd (d : Int).natAbs (k : Int).natAbs
  rw [Int.natAbs_natCast, Int.natAbs_natCast]

theorem gcd_int_natAbs_bridge (d : Nat) (m : Int) :
    Nat.gcd d m.natAbs = Int.gcd (d : Int) m := by
  show Nat.gcd d m.natAbs = Nat.gcd (d : Int).natAbs m.natAbs
  rw [Int.natAbs_natCast]

/-- Bridge: `gcd(d, (q mod d).toNat − 1) = gcd(d, (q−1).natAbs)`. -/
theorem gcd_emod_sub {d : Nat} (hd : 0 < d) {q : Int} (hge : 1 ≤ (q.emod d).toNat) :
    Nat.gcd d ((q.emod d).toNat - 1) = Nat.gcd d (q - 1).natAbs := by
  have hdne : (d : Int) ≠ 0 := by omega
  have hnn : 0 ≤ q.emod d := Int.emod_nonneg q hdne
  have htoNat : ((q.emod d).toNat : Int) = q.emod d := Int.toNat_of_nonneg hnn
  have hk : (((q.emod d).toNat - 1 : Nat) : Int) = q.emod d - 1 := by omega
  have hrel : q.emod d = q - (d : Int) * (q.ediv d) := Int.emod_def q d
  have hemod : q.emod d - 1 = (q - 1) + (-(q.ediv d)) * (d : Int) := by
    have hneg : (-(q.ediv d)) * (d : Int) = -((d : Int) * (q.ediv d)) := by rw [Int.neg_mul, Int.mul_comm]
    rw [hrel, hneg]; omega
  calc Nat.gcd d ((q.emod d).toNat - 1)
      = Int.gcd (d : Int) (((q.emod d).toNat - 1 : Nat) : Int) := gcd_natCast_bridge _ _
    _ = Int.gcd (d : Int) (q.emod d - 1) := by rw [hk]
    _ = Int.gcd (d : Int) (q - 1) := by rw [hemod, Int.gcd_add_mul_right_right]
    _ = Nat.gcd d (q - 1).natAbs := (gcd_int_natAbs_bridge d (q - 1)).symm

/-- Bridge: `gcd(d, (q mod d).toNat + 1) = gcd(d, (q+1).natAbs)`. -/
theorem gcd_emod_add {d : Nat} (hd : 0 < d) {q : Int} :
    Nat.gcd d ((q.emod d).toNat + 1) = Nat.gcd d (q + 1).natAbs := by
  have hdne : (d : Int) ≠ 0 := by omega
  have hnn : 0 ≤ q.emod d := Int.emod_nonneg q hdne
  have htoNat : ((q.emod d).toNat : Int) = q.emod d := Int.toNat_of_nonneg hnn
  have hk : (((q.emod d).toNat + 1 : Nat) : Int) = q.emod d + 1 := by omega
  have hrel : q.emod d = q - (d : Int) * (q.ediv d) := Int.emod_def q d
  have hemod : q.emod d + 1 = (q + 1) + (-(q.ediv d)) * (d : Int) := by
    have hneg : (-(q.ediv d)) * (d : Int) = -((d : Int) * (q.ediv d)) := by rw [Int.neg_mul, Int.mul_comm]
    rw [hrel, hneg]; omega
  calc Nat.gcd d ((q.emod d).toNat + 1)
      = Int.gcd (d : Int) (((q.emod d).toNat + 1 : Nat) : Int) := gcd_natCast_bridge _ _
    _ = Int.gcd (d : Int) (q.emod d + 1) := by rw [hk]
    _ = Int.gcd (d : Int) (q + 1) := by rw [hemod, Int.gcd_add_mul_right_right]
    _ = Nat.gcd d (q + 1).natAbs := (gcd_int_natAbs_bridge d (q + 1)).symm

/-- **Slope-matching.** With the recovered signed `(r,s)`, a Bézout
`αr+βs=1`, and the sign convention `r−s = gcd(d,n−1)`, `r+s = gcd(d,n+1)`
(`d = XGenDS r s`), the family slope `XGenNS r s α β` equals `n`. -/
theorem XGenNS_eq_of_recovery (r : Nat) (s α β : Int) (n : Nat)
    (hsr : s.natAbs < r) (hαβ : α*(r:Int) + β*s = 1)
    (hd2 : 2 ≤ XGenDS r s) (hnlt : n < XGenDS r s) (hn1 : 1 ≤ n)
    (hgm : (r:Int) - s = (Nat.gcd (XGenDS r s) (n-1) : Int))
    (hgp : (r:Int) + s = (Nat.gcd (XGenDS r s) (n+1) : Int))
    (hprod : Nat.gcd (XGenDS r s) (n-1) * Nat.gcd (XGenDS r s) (n+1) = XGenDS r s) :
    XGenNS r s α β = n := by
  have hd0 : 0 < XGenDS r s := by omega
  have hdne : ((XGenDS r s : Nat) : Int) ≠ 0 := by omega
  -- the q∓1 factorizations
  have hq1 : XGenQS r s α β - 1 = (β-α) * ((r:Int) - s) := by
    show α*s + β*(r:Int) - 1 = (β-α) * ((r:Int) - s)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hq2 : XGenQS r s α β + 1 = (α+β) * ((r:Int) + s) := by
    show α*s + β*(r:Int) + 1 = (α+β) * ((r:Int) + s)
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  -- exact gcds of q∓1
  have hgcdm : Nat.gcd (XGenDS r s) (XGenQS r s α β - 1).natAbs = Nat.gcd (XGenDS r s) (n-1) :=
    exact_gcd_of_factored hprod.symm (by rw [hq1, hgm]) (cofactor_coprime_gp hgp.symm hαβ)
  have hgcdp : Nat.gcd (XGenDS r s) (XGenQS r s α β + 1).natAbs = Nat.gcd (XGenDS r s) (n+1) :=
    exact_gcd_of_factored (by rw [Nat.mul_comm]; exact hprod.symm) (by rw [hq2, hgp])
      (cofactor_coprime_gm hgm.symm hαβ)
  -- q² ≡ 1 mod d, so XGenNS ≥ 1
  have hd_qq : (XGenDS r s : Int) ∣ ((XGenQS r s α β - 1) * (XGenQS r s α β + 1)) := by
    refine ⟨(β-α)*(α+β), ?_⟩
    rw [hq1, hq2, hgm, hgp]
    have hdd : ((Nat.gcd (XGenDS r s) (n-1) : Int)) * ((Nat.gcd (XGenDS r s) (n+1) : Int))
        = (XGenDS r s : Int) := by rw [← Int.natCast_mul, hprod]
    rw [← hdd]; ac_rfl
  have hge1 : 1 ≤ XGenNS r s α β := by
    rcases Nat.eq_zero_or_pos (XGenNS r s α β) with h0 | h0
    · exfalso
      have hemod0 : XGenQS r s α β % (XGenDS r s : Int) = 0 := by
        have hnn : 0 ≤ XGenQS r s α β % (XGenDS r s : Int) := Int.emod_nonneg _ hdne
        have : ((XGenQS r s α β % (XGenDS r s : Int)).toNat : Int)
            = XGenQS r s α β % (XGenDS r s : Int) := Int.toNat_of_nonneg hnn
        have hx0 : (XGenQS r s α β % (XGenDS r s : Int)).toNat = 0 := h0
        rw [hx0] at this; omega
      have hdq : (XGenDS r s : Int) ∣ XGenQS r s α β := Int.dvd_of_emod_eq_zero hemod0
      have hdq2 : (XGenDS r s : Int) ∣ (XGenQS r s α β * XGenQS r s α β) := dvd_mul_right' hdq _
      have hqq : (XGenQS r s α β - 1) * (XGenQS r s α β + 1)
          = XGenQS r s α β * XGenQS r s α β - 1 := by
        have e1 : (XGenQS r s α β - 1) * (XGenQS r s α β + 1)
            = XGenQS r s α β * (XGenQS r s α β + 1) - 1 * (XGenQS r s α β + 1) := by rw [Int.sub_mul]
        have e2 : XGenQS r s α β * (XGenQS r s α β + 1)
            = XGenQS r s α β * XGenQS r s α β + XGenQS r s α β * 1 := by rw [Int.mul_add]
        rw [e1, e2, Int.mul_one, Int.one_mul]; omega
      rw [hqq] at hd_qq
      have hd1 : (XGenDS r s : Int) ∣ 1 := by
        have h := Int.dvd_sub hdq2 hd_qq
        have he : XGenQS r s α β * XGenQS r s α β - (XGenQS r s α β * XGenQS r s α β - 1) = 1 := by omega
        rwa [he] at h
      have : XGenDS r s ∣ 1 := Int.ofNat_dvd.mp (by exact_mod_cast hd1)
      have := Nat.le_of_dvd (by omega) this
      omega
    · exact h0
  -- apply injectivity
  have hxlt : XGenNS r s α β < XGenDS r s := XGenNS_lt_DS α β hsr
  have hgm_pos : 0 < Nat.gcd (XGenDS r s) (n-1) := Nat.gcd_pos_of_pos_left _ hd0
  have hgp_pos : 0 < Nat.gcd (XGenDS r s) (n+1) := Nat.gcd_pos_of_pos_left _ hd0
  have hxa : Nat.gcd (XGenDS r s) (XGenNS r s α β - 1) = Nat.gcd (XGenDS r s) (n-1) :=
    (gcd_emod_sub (q := XGenQS r s α β) hd0 hge1).trans hgcdm
  have hxb : Nat.gcd (XGenDS r s) (XGenNS r s α β + 1) = Nat.gcd (XGenDS r s) (n+1) :=
    (gcd_emod_add (q := XGenQS r s α β) hd0).trans hgcdp
  exact root_gcd_pair_inj hgm_pos hgp_pos hprod.symm hge1 hn1 hxlt hnlt hxa hxb rfl rfl

/-- **Signed plane recovery (X).** The `g₋·g₊=d` branch, but keeping the
gcd factors `gm=gcd(d,n−1)`, `gp=gcd(d,n+1)` distinct so the SIGNED radius
`s` satisfies `r−s=gm`, `r+s=gp` exactly (what `XGenNS_eq_of_recovery`
needs). `r=(gm+gp)/2`; `s=±(|gm−gp|)/2` with sign from which gcd is larger.
Coprimality is the same mod-4 crack as the unsigned recovery. -/
theorem signed_recovery_X (d n : Nat) (hd : 0 < d) (hn : 1 ≤ n)
    (hroot : d ∣ (n-1)*(n+1))
    (hprod : Nat.gcd d (n-1) * Nat.gcd d (n+1) = d) :
    ∃ (r : Nat) (s : Int), Nat.Coprime r s.natAbs ∧ s.natAbs < r ∧
      (r : Int) - s = (Nat.gcd d (n-1) : Int) ∧
      (r : Int) + s = (Nat.gcd d (n+1) : Int) := by
  have hgm1 : 1 ≤ Nat.gcd d (n-1) := Nat.gcd_pos_of_pos_left _ hd
  have hgp1 : 1 ≤ Nat.gcd d (n+1) := Nat.gcd_pos_of_pos_left _ hd
  have key2 : ∀ x, (2 ∣ Nat.gcd d x) ↔ (2 ∣ d ∧ 2 ∣ x) := fun x =>
    ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left d x), Nat.dvd_trans h (Nat.gcd_dvd_right d x)⟩,
     fun h => Nat.dvd_gcd h.1 h.2⟩
  have key4 : ∀ x, (4 ∣ Nat.gcd d x) ↔ (4 ∣ d ∧ 4 ∣ x) := fun x =>
    ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left d x), Nat.dvd_trans h (Nat.gcd_dvd_right d x)⟩,
     fun h => Nat.dvd_gcd h.1 h.2⟩
  have hHL : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) * min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = d := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h, Nat.mul_comm]; exact hprod
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]; exact hprod
  have hpar' : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) % 2
      = min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) % 2 := by
    have e1 := key2 (n-1); have e2 := key2 (n+1)
    have hp2 : (2 ∣ (n-1)) ↔ (2 ∣ (n+1)) := by omega
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h]; omega
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]; omega
  have hle : min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) ≤ max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h]; exact h
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]; exact h
  have hlo1 : 1 ≤ min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.min_eq_left h]; exact hgm1
    · rw [Nat.min_eq_right h]; exact hgp1
  have hHsplit : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n+1) ∧
        min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n-1)
      ∨ max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n-1) ∧
        min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n+1) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · exact Or.inl ⟨Nat.max_eq_right h, Nat.min_eq_left h⟩
    · exact Or.inr ⟨Nat.max_eq_left h, Nat.min_eq_right h⟩
  generalize hHdef : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = H at hHL hpar' hle hHsplit
  generalize hLdef : min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = L at hHL hpar' hle hlo1 hHsplit
  have h2H : 2 ∣ (H + L) := by omega
  have h2Hm : 2 ∣ (H - L) := by omega
  have ha := Nat.gcd_dvd_left ((H+L)/2) ((H-L)/2)
  have hb := Nat.gcd_dvd_right ((H+L)/2) ((H-L)/2)
  have hg2 : Nat.gcd ((H+L)/2) ((H-L)/2) ∣ 2 := by
    have hHd : Nat.gcd ((H+L)/2) ((H-L)/2) ∣ H := by
      have h := Nat.dvd_add ha hb; rwa [(by omega : (H+L)/2 + (H-L)/2 = H)] at h
    have hLd : Nat.gcd ((H+L)/2) ((H-L)/2) ∣ L := by
      have h := Nat.dvd_sub ha hb; rwa [(by omega : (H+L)/2 - (H-L)/2 = L)] at h
    have hgHL : Nat.gcd ((H+L)/2) ((H-L)/2) ∣ Nat.gcd H L := Nat.dvd_gcd hHd hLd
    have hgmgp2 : Nat.gcd H L ∣ 2 := by
      have hd1 : Nat.gcd H L ∣ (n-1) := by
        rcases hHsplit with ⟨hH, hL⟩ | ⟨hH, hL⟩
        · rw [hL]; exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d (n-1))
        · rw [hH]; exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d (n-1))
      have hd2 : Nat.gcd H L ∣ (n+1) := by
        rcases hHsplit with ⟨hH, hL⟩ | ⟨hH, hL⟩
        · rw [hH]; exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d (n+1))
        · rw [hL]; exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d (n+1))
      have hsub := Nat.dvd_sub hd2 hd1
      have h2eq : (n+1) - (n-1) = 2 := by omega
      rwa [h2eq] at hsub
    exact Nat.dvd_trans hgHL hgmgp2
  have hne : Nat.gcd ((H+L)/2) ((H-L)/2) ≠ 2 := by
    intro h2eq
    have h2r : 2 ∣ (H+L)/2 := by have h := ha; rw [h2eq] at h; exact h
    have h2s : 2 ∣ (H-L)/2 := by have h := hb; rw [h2eq] at h; exact h
    have h2HH : 2 ∣ H := by omega
    have h2LL : 2 ∣ L := by omega
    have h4d : 4 ∣ d := by
      have h := Nat.mul_dvd_mul h2HH h2LL; rw [hHL] at h; exact h
    have hcase : (H % 4 = 0 ∧ L % 4 = 0) ∨ (H % 4 = 2 ∧ L % 4 = 2) := by omega
    rcases hHsplit with ⟨hH, hL⟩ | ⟨hH, hL⟩
    · have h2np : 2 ∣ (n+1) := ((key2 (n+1)).mp (hH ▸ h2HH)).2
      have h2nm : 2 ∣ (n-1) := ((key2 (n-1)).mp (hL ▸ h2LL)).2
      rcases hcase with ⟨hH0, hL0⟩ | ⟨hH2, hL2⟩
      · have h4np : 4 ∣ (n+1) := ((key4 (n+1)).mp (hH ▸ (by omega : 4 ∣ H))).2
        have h4nm : 4 ∣ (n-1) := ((key4 (n-1)).mp (hL ▸ (by omega : 4 ∣ L))).2
        omega
      · rcases (by omega : (4 ∣ (n+1)) ∨ (4 ∣ (n-1))) with h4 | h4
        · have hg := (key4 (n+1)).mpr ⟨h4d, h4⟩; rw [← hH] at hg; omega
        · have hg := (key4 (n-1)).mpr ⟨h4d, h4⟩; rw [← hL] at hg; omega
    · have h2nm : 2 ∣ (n-1) := ((key2 (n-1)).mp (hH ▸ h2HH)).2
      have h2np : 2 ∣ (n+1) := ((key2 (n+1)).mp (hL ▸ h2LL)).2
      rcases hcase with ⟨hH0, hL0⟩ | ⟨hH2, hL2⟩
      · have h4nm : 4 ∣ (n-1) := ((key4 (n-1)).mp (hH ▸ (by omega : 4 ∣ H))).2
        have h4np : 4 ∣ (n+1) := ((key4 (n+1)).mp (hL ▸ (by omega : 4 ∣ L))).2
        omega
      · rcases (by omega : (4 ∣ (n+1)) ∨ (4 ∣ (n-1))) with h4 | h4
        · have hg := (key4 (n+1)).mpr ⟨h4d, h4⟩; rw [← hL] at hg; omega
        · have hg := (key4 (n-1)).mpr ⟨h4d, h4⟩; rw [← hH] at hg; omega
  have hge : 1 ≤ Nat.gcd ((H+L)/2) ((H-L)/2) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hle2 := Nat.le_of_dvd (by omega) hg2
  have hcop : Nat.gcd ((H+L)/2) ((H-L)/2) = 1 := by omega
  have hsltr : (H-L)/2 < (H+L)/2 := by omega
  have hcastsub : (((H+L)/2 : Nat) : Int) - (((H-L)/2 : Nat) : Int) = (L : Int) := by
    rw [← Int.ofNat_sub (by omega : (H-L)/2 ≤ (H+L)/2)]
    exact_mod_cast (by omega : (H+L)/2 - (H-L)/2 = L)
  have hcastadd : (((H+L)/2 : Nat) : Int) + (((H-L)/2 : Nat) : Int) = (H : Int) := by
    rw [← Int.natCast_add]; exact_mod_cast (by omega : (H+L)/2 + (H-L)/2 = H)
  rcases hHsplit with ⟨hHgp, hLgm⟩ | ⟨hHgm, hLgp⟩
  · refine ⟨(H+L)/2, (((H-L)/2 : Nat) : Int), ?_, ?_, ?_, ?_⟩
    · show Nat.Coprime ((H+L)/2) ((((H-L)/2 : Nat) : Int)).natAbs
      rw [Int.natAbs_natCast]; exact hcop
    · show ((((H-L)/2 : Nat) : Int)).natAbs < (H+L)/2
      rw [Int.natAbs_natCast]; exact hsltr
    · rw [hcastsub]; exact_mod_cast hLgm
    · rw [hcastadd]; exact_mod_cast hHgp
  · refine ⟨(H+L)/2, (-(((H-L)/2 : Nat) : Int)), ?_, ?_, ?_, ?_⟩
    · show Nat.Coprime ((H+L)/2) ((-(((H-L)/2 : Nat) : Int))).natAbs
      rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hcop
    · show ((-(((H-L)/2 : Nat) : Int))).natAbs < (H+L)/2
      rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hsltr
    · rw [Int.sub_neg, hcastadd]; exact_mod_cast hHgm
    · show (((H+L)/2 : Nat) : Int) + (-(((H-L)/2 : Nat) : Int)) = (Nat.gcd d (n+1) : Int)
      rw [← Int.sub_eq_add_neg, hcastsub]; exact_mod_cast hLgp

/-- **X exhaustion branch (`d ≥ 2`).** From `IsXB P`, `P.m=P.e11`, the
slope/index `n,d` (`e12=n·e11`, `e22=d·e11`, `1≤n<d`, `2≤d`, `n²≡1 mod d`)
and the X dichotomy `gcd(d,n−1)·gcd(d,n+1)=d`, the shape is a signed
`XShapeGenS`. (signed plane recovery → Bézout → `XGenNS_eq_of_recovery`
slope-match → `xshape_match`.) -/
theorem isXB_X_slopematch (P : Shape) (hXB : IsXB P) (hm : P.m = P.e11)
    (d n : Nat) (hd2 : 2 ≤ d) (hn1 : 1 ≤ n) (hnlt : n < d)
    (he12 : (P.e12 : Int) = (n : Int) * (P.e11 : Int))
    (he22 : (P.e22 : Int) = (d : Int) * (P.e11 : Int))
    (hroot : d ∣ (n-1)*(n+1))
    (hprodX : Nat.gcd d (n-1) * Nat.gcd d (n+1) = d) :
    ∃ (r : Nat) (s α β : Int) (hrs : s.natAbs < r) (hαβ : α * (r : Int) + β * s = 1) (i : Nat),
      P = XShapeGenS P.e11 r i s α β hαβ hrs P.pos11 := by
  obtain ⟨r, s, hcop, hsr, hgm, hgp⟩ := signed_recovery_X d n (by omega) hn1 hroot hprodX
  obtain ⟨α, β, hαβ⟩ : ∃ α β : Int, α * (r : Int) + β * s = 1 := by
    obtain ⟨x, y, hxy⟩ := exists_int_bezout_of_coprime hcop
    rcases Int.natAbs_eq s with hs | hs
    · exact ⟨x, y, by rw [hs]; exact hxy⟩
    · exact ⟨x, -y, by rw [hs, Int.neg_mul_neg]; exact hxy⟩
  have hprodInt : ((r : Int) - s) * ((r : Int) + s) = (d : Int) := by
    rw [hgm, hgp, ← Int.natCast_mul, hprodX]
  have hXGenDS : XGenDS r s = d := by
    have h : (XGenDS r s : Int) = (d : Int) := by
      rw [XGenS_cast_d r s hsr, ← int_dsq (r : Int) s]; exact hprodInt
    exact_mod_cast h
  have hslope : XGenNS r s α β = n := by
    apply XGenNS_eq_of_recovery r s α β n hsr hαβ
    · rw [hXGenDS]; exact hd2
    · rw [hXGenDS]; exact hnlt
    · exact hn1
    · rw [hXGenDS]; exact hgm
    · rw [hXGenDS]; exact hgp
    · rw [hXGenDS]; exact hprodX
  have hn' : (P.e12 : Int) = (XGenNS r s α β : Int) * (P.e11 : Int) := by rw [hslope]; exact he12
  have hd' : (P.e22 : Int) = (XGenDS r s : Int) * (P.e11 : Int) := by rw [hXGenDS]; exact he22
  obtain ⟨i, hi⟩ := xshape_match P hXB hm r s α β hsr hαβ hn' hd'
  exact ⟨r, s, α, β, hsr, hαβ, i, hi⟩

/-! ### B central recovery — the unimodular twist inverse.

Unlike X (one central index `i`, an over-determined line needing the
σ-stable central conditions), the B twist `t1≡Aτ+Bi, t2≡sτ−ri` is a
unimodular 2×2 system (det `−(Ar+Bs)=−1`), so `(τ,i)` invert FREELY from
`(t1,t2)` using only `Ar+Bs=1`. -/

/-- The B twist inverse: with `A·r+B·s=1`, `τ0=r·T1+B·T2`, `i0=s·T1−A·T2`
recover `A·τ0+B·i0=T1` and `s·τ0−r·i0=T2`. -/
theorem bgen_twist_inv (A B r s T1 T2 : Int) (h1 : A * r + B * s = 1) :
    A * (r * T1 + B * T2) + B * (s * T1 - A * T2) = T1 ∧
    s * (r * T1 + B * T2) - r * (s * T1 - A * T2) = T2 := by
  refine ⟨?_, ?_⟩
  · rw [Int.mul_add, Int.mul_sub]
    have c1 : A * (r * T1) = (A * r) * T1 := by ac_rfl
    have c2 : B * (s * T1) = (B * s) * T1 := by ac_rfl
    have c3 : A * (B * T2) = (A * B) * T2 := by ac_rfl
    have c4 : B * (A * T2) = (A * B) * T2 := by ac_rfl
    rw [c1, c2, c3, c4]
    have hh : (A * r) * T1 + (B * s) * T1 = T1 := by rw [← Int.add_mul, h1, Int.one_mul]
    omega
  · rw [Int.mul_add, Int.mul_sub]
    have c1 : s * (r * T1) = (r * s) * T1 := by ac_rfl
    have c2 : r * (s * T1) = (r * s) * T1 := by ac_rfl
    have c3 : s * (B * T2) = (B * s) * T2 := by ac_rfl
    have c4 : r * (A * T2) = (A * r) * T2 := by ac_rfl
    rw [c1, c2, c3, c4]
    have hh : (A * r) * T2 + (B * s) * T2 = T2 := by rw [← Int.add_mul, h1, Int.one_mul]
    omega

/-- **The two-index twist bridge.** If `n ∣ (x·a + y·b − t)` then the
reduced indices `(intToFinP n a).val, (intToFinP n b).val` satisfy
`n ∣ (x·↑va + y·↑vb − t)`. -/
theorem twist_field_dvd2 (n : Nat) [NeZero n] (x y t a b : Int)
    (hr : (n : Int) ∣ (x * a + y * b - t)) :
    (n : Int) ∣ (x * ((intToFinP n a).val : Int) + y * ((intToFinP n b).val : Int) - t) := by
  have hba := intToFinP_val_dvd n a
  have hbb := intToFinP_val_dvd n b
  have s1 : (n : Int) ∣ x * (((intToFinP n a).val : Int) - a) := dvd_mul_left' hba x
  have s2 : (n : Int) ∣ y * (((intToFinP n b).val : Int) - b) := dvd_mul_left' hbb y
  have hsum := Int.dvd_add (Int.dvd_add s1 s2) hr
  have heq : x * (((intToFinP n a).val : Int) - a) + y * (((intToFinP n b).val : Int) - b)
      + (x * a + y * b - t)
      = x * ((intToFinP n a).val : Int) + y * ((intToFinP n b).val : Int) - t := by
    rw [Int.mul_sub, Int.mul_sub]; omega
  rwa [heq] at hsum

/-- The difference-form two-index twist bridge (for `t2 = s·τ − r·i`). -/
theorem twist_field_dvd2_sub (n : Nat) [NeZero n] (x y t a b : Int)
    (hr : (n : Int) ∣ (x * a - y * b - t)) :
    (n : Int) ∣ (x * ((intToFinP n a).val : Int) - y * ((intToFinP n b).val : Int) - t) := by
  have hba := intToFinP_val_dvd n a
  have hbb := intToFinP_val_dvd n b
  have s1 : (n : Int) ∣ x * (((intToFinP n a).val : Int) - a) := dvd_mul_left' hba x
  have s2 : (n : Int) ∣ y * (((intToFinP n b).val : Int) - b) := dvd_mul_left' hbb y
  have hsum := Int.dvd_sub (Int.dvd_add hr s1) s2
  have heq : (x * a - y * b - t) + x * (((intToFinP n a).val : Int) - a)
      - y * (((intToFinP n b).val : Int) - b)
      = x * ((intToFinP n a).val : Int) - y * ((intToFinP n b).val : Int) - t := by
    rw [Int.mul_sub, Int.mul_sub]; omega
  rwa [heq] at hsum

/-- **B assembly from matched data.** Given a slope-matched B family
(`e12=BGenN·c`, `e22=BGenD·c`) and `Nat` indices `i,τ` whose twist
congruences hold mod `c=e11`, `P = BShapeGen …`. -/
theorem bshape_fields (P : Shape) (hm : P.m = P.e11) (hc : 0 < P.e11)
    (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r)
    (hn : (P.e12 : Int) = (BGenN r s α β : Int) * (P.e11 : Int))
    (hd : (P.e22 : Int) = (BGenD r s : Int) * (P.e11 : Int))
    (i τ : Nat)
    (hdτ : (P.e11 : Int) ∣ (BGenA r s α β * (τ : Int) + BGenB r s α β * (i : Int) - (P.t1 : Int)))
    (hdi : (P.e11 : Int) ∣ ((s : Int) * (τ : Int) - (r : Int) * (i : Int) - (P.t2 : Int))) :
    P = BShapeGen P.e11 r s i τ α β hαβ hs hrs hc := by
  letI : NeZero P.e11 := ⟨by omega⟩
  apply shape_ext_data
  · rfl
  · show P.e12 = P.e11 * BGenN r s α β
    have h : (P.e12 : Int) = ((P.e11 * BGenN r s α β : Nat) : Int) := by
      rw [Int.natCast_mul, hn]; exact Int.mul_comm _ _
    exact_mod_cast h
  · show P.e22 = P.e11 * BGenD r s
    have h : (P.e22 : Int) = ((P.e11 * BGenD r s : Nat) : Int) := by
      rw [Int.natCast_mul, hd]; exact Int.mul_comm _ _
    exact_mod_cast h
  · show P.m = P.e11; exact hm
  · show P.t1 = (intToFinP P.e11 (BGenA r s α β * (τ : Int) + BGenB r s α β * (i : Int))).val
    symm
    rw [intToFinP_eq_of_dvd_sub P.e11 hdτ]
    apply intToFinP_val_eq_of_emod
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le P.t1)
      (by have := P.t1_lt; rw [hm] at this; exact_mod_cast this)
  · show P.t2 = (intToFinP P.e11 ((s : Int) * (τ : Int) - (r : Int) * (i : Int))).val
    symm
    rw [intToFinP_eq_of_dvd_sub P.e11 hdi]
    apply intToFinP_val_eq_of_emod
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le P.t2)
      (by have := P.t2_lt; rw [hm] at this; exact_mod_cast this)

/-- **B exhaustion, the matched branch.** A slope-matched B family
(`e12=BGenN·e11`, `e22=BGenD·e11`) recovers the twist `(i,τ)` and gives
`P = BShapeGen …`. (No `IsXB` needed: the 2×2 twist inverts freely.) -/
theorem bshape_match (P : Shape) (hm : P.m = P.e11) (hc : 0 < P.e11)
    (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r)
    (hn : (P.e12 : Int) = (BGenN r s α β : Int) * (P.e11 : Int))
    (hd : (P.e22 : Int) = (BGenD r s : Int) * (P.e11 : Int)) :
    ∃ (i τ : Nat), P = BShapeGen P.e11 r s i τ α β hαβ hs hrs hc := by
  letI : NeZero P.e11 := ⟨by omega⟩
  obtain ⟨hinv1, hinv2⟩ := bgen_twist_inv (BGenA r s α β) (BGenB r s α β) (r : Int) (s : Int)
    (P.t1 : Int) (P.t2 : Int) (BGen_Ar_Bs r s α β hαβ)
  refine ⟨(intToFinP P.e11 ((s : Int) * (P.t1 : Int) - BGenA r s α β * (P.t2 : Int))).val,
          (intToFinP P.e11 ((r : Int) * (P.t1 : Int) + BGenB r s α β * (P.t2 : Int))).val, ?_⟩
  apply bshape_fields P hm hc r s α β hαβ hs hrs hn hd
  · -- c ∣ (A·τ + B·i − T1)
    have hr1 : (P.e11 : Int) ∣ (BGenA r s α β * ((r : Int) * (P.t1 : Int) + BGenB r s α β * (P.t2 : Int))
        + BGenB r s α β * ((s : Int) * (P.t1 : Int) - BGenA r s α β * (P.t2 : Int)) - (P.t1 : Int)) := by
      rw [hinv1, Int.sub_self]; exact Int.dvd_zero _
    exact twist_field_dvd2 P.e11 (BGenA r s α β) (BGenB r s α β) (P.t1 : Int)
      ((r : Int) * (P.t1 : Int) + BGenB r s α β * (P.t2 : Int))
      ((s : Int) * (P.t1 : Int) - BGenA r s α β * (P.t2 : Int)) hr1
  · -- c ∣ (s·τ − r·i − T2)
    have hr2 : (P.e11 : Int) ∣ ((s : Int) * ((r : Int) * (P.t1 : Int) + BGenB r s α β * (P.t2 : Int))
        - (r : Int) * ((s : Int) * (P.t1 : Int) - BGenA r s α β * (P.t2 : Int)) - (P.t2 : Int)) := by
      rw [hinv2, Int.sub_self]; exact Int.dvd_zero _
    exact twist_field_dvd2_sub P.e11 (s : Int) (r : Int) (P.t2 : Int)
      ((r : Int) * (P.t1 : Int) + BGenB r s α β * (P.t2 : Int))
      ((s : Int) * (P.t1 : Int) - BGenA r s α β * (P.t2 : Int)) hr2

/-! ### B slope-match — `BGenN = n`.

The B exact gcds `gcd(2rs,N−1)=2s`, `gcd(2rs,N+1)=2r` multiply to `4rs=2d`,
so `root_gcd_pair_inj` (which needs the pair to multiply to `d`) does NOT
apply. But `lcm(2s,2r)=2rs=D` (since `gcd(2s,2r)=2`), so the
DIVISIBILITIES `2s∣(N−1)`, `2r∣(N+1)` plus `Coprime r s` already pin the
root — a cleaner injectivity than X. -/

/-- `r ∣ s·k` with `Coprime r s` gives `r ∣ k` (via a Bézout combination). -/
theorem int_dvd_of_coprime_mul {r s : Nat} (hcop : Nat.Coprime r s) {k : Int}
    (h : (r : Int) ∣ ((s : Int) * k)) : (r : Int) ∣ k := by
  obtain ⟨u, v, huv⟩ := exists_int_bezout_of_coprime hcop
  have hk : k = (u * (r : Int)) * k + v * ((s : Int) * k) := by
    have e : (u * (r : Int) + v * (s : Int)) * k = (u * (r : Int)) * k + v * ((s : Int) * k) := by
      rw [Int.add_mul]
      have h2 : (v * (s : Int)) * k = v * ((s : Int) * k) := by ac_rfl
      rw [h2]
    rw [← e, huv, Int.one_mul]
  rw [hk]
  exact Int.dvd_add ⟨u * k, by ac_rfl⟩ (dvd_mul_left' h v)

/-- **B root injectivity.** Two roots `N,n ∈ [0,D)` (`D=2rs`, `Coprime r s`)
with the same divisibilities `2s∣(·−1)`, `2r∣(·+1)` are equal: `2s` and `2r`
both divide `N−n`, and `lcm(2s,2r)=D` forces `D∣(N−n)`, hence `N=n`. -/
theorem b_root_inj (r s : Nat) (N n : Int) (hcop : Nat.Coprime r s) (hr : 0 < r) (hs : 0 < s)
    (hNnn : 0 ≤ N) (hNlt : N < 2 * (r : Int) * (s : Int))
    (hnnn : 0 ≤ n) (hnlt : n < 2 * (r : Int) * (s : Int))
    (h2sN : (2 * (s : Int)) ∣ (N - 1)) (h2rN : (2 * (r : Int)) ∣ (N + 1))
    (h2sn : (2 * (s : Int)) ∣ (n - 1)) (h2rn : (2 * (r : Int)) ∣ (n + 1)) : N = n := by
  have hd2s : (2 * (s : Int)) ∣ (N - n) := by
    have h := Int.dvd_sub h2sN h2sn
    have he : (N - 1) - (n - 1) = N - n := by omega
    rwa [he] at h
  have hd2r : (2 * (r : Int)) ∣ (N - n) := by
    have h := Int.dvd_sub h2rN h2rn
    have he : (N + 1) - (n + 1) = N - n := by omega
    rwa [he] at h
  obtain ⟨k, hk⟩ := hd2s
  have hrk : (r : Int) ∣ ((s : Int) * k) := by
    have h2 : (2 * (r : Int)) ∣ (2 * ((s : Int) * k)) := by
      have he : (2 * (s : Int)) * k = 2 * ((s : Int) * k) := by ac_rfl
      rw [hk, he] at hd2r; exact hd2r
    obtain ⟨m, hm⟩ := h2
    refine ⟨m, ?_⟩
    have heq : 2 * ((s : Int) * k) = 2 * ((r : Int) * m) := by rw [hm]; ac_rfl
    exact Int.eq_of_mul_eq_mul_left (by omega) heq
  obtain ⟨j, hj⟩ := int_dvd_of_coprime_mul hcop hrk
  have hDdvd : N - n = 2 * (r : Int) * (s : Int) * j := by rw [hk, hj]; ac_rfl
  have hr' : (0 : Int) < (r : Int) := by exact_mod_cast hr
  have hs' : (0 : Int) < (s : Int) := by exact_mod_cast hs
  have hDpos : (0 : Int) < 2 * (r : Int) * (s : Int) :=
    Int.mul_pos (Int.mul_pos (by omega) hr') hs'
  -- N−n = D·j with |N−n| < D and D > 0 ⟹ j = 0
  have hj0 : j = 0 := by
    rcases (by omega : j ≤ -1 ∨ j = 0 ∨ 1 ≤ j) with hjl | hj0 | hjg
    · have := Int.mul_le_mul_of_nonneg_left hjl (by omega : (0:Int) ≤ 2*(r:Int)*(s:Int))
      rw [Int.mul_neg, Int.mul_one] at this
      omega
    · exact hj0
    · have := Int.mul_le_mul_of_nonneg_left hjg (by omega : (0:Int) ≤ 2*(r:Int)*(s:Int))
      rw [Int.mul_one] at this
      omega
  rw [hj0, Int.mul_zero] at hDdvd
  omega

/-- `BGenQ − 1 = (2s)·(−β)` (from `αr+βs=1`). -/
theorem BGenQ_sub_one (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1) :
    BGenQ r s α β - 1 = (2 * (s : Int)) * (-β) := by
  unfold BGenQ
  have h : (2 * (s : Int)) * (-β) = -((2 * (s : Int)) * β) := Int.mul_neg _ _
  have h2 : (2 * (s : Int)) * β = 2 * (β * (s : Int)) := by ac_rfl
  rw [h, h2]; omega

/-- `BGenQ + 1 = (2r)·α` (from `αr+βs=1`). -/
theorem BGenQ_add_one (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1) :
    BGenQ r s α β + 1 = (2 * (r : Int)) * α := by
  unfold BGenQ
  have h2 : (2 * (r : Int)) * α = 2 * (α * (r : Int)) := by ac_rfl
  rw [h2]; omega

/-- **B slope-match.** With `D=2rs`, `Coprime r s`, `αr+βs=1`, and `n` a
root sharing the B divisibilities `2s∣(n−1)`, `2r∣(n+1)`, the family slope
`BGenN = n`. (`2s∣(N−1)`, `2r∣(N+1)` from `BGenQ∓1 = (2s)(−β)/(2r)α`, then
`b_root_inj`.) -/
theorem BGenN_eq_of_recovery (r s : Nat) (α β : Int) (n : Nat)
    (hs : 0 < s) (hrs : s < r) (hcop : Nat.Coprime r s) (hαβ : α * (r : Int) + β * (s : Int) = 1)
    (hnlt : n < BGenD r s) (hn1 : 1 ≤ n)
    (h2sn : (2 * (s : Int)) ∣ ((n : Int) - 1)) (h2rn : (2 * (r : Int)) ∣ ((n : Int) + 1)) :
    BGenN r s α β = n := by
  have hr : 0 < r := Nat.lt_trans hs hrs
  have hDpos : 0 < BGenD r s := BGenD_pos hs hrs
  have hdne : (BGenD r s : Int) ≠ 0 := by omega
  have hBN : (BGenN r s α β : Int)
      = BGenQ r s α β - (BGenD r s : Int) * ((BGenQ r s α β).ediv (BGenD r s : Int)) := by
    have hnn : 0 ≤ (BGenQ r s α β).emod (BGenD r s : Int) := Int.emod_nonneg _ hdne
    have h1 : (BGenN r s α β : Int) = (BGenQ r s α β).emod (BGenD r s : Int) := by
      unfold BGenN; rw [Int.toNat_of_nonneg hnn]
    rw [h1]; exact Int.emod_def _ _
  have hD : (BGenD r s : Int) = 2 * (r : Int) * (s : Int) := BGen_cast_d r s
  have h2sN : (2 * (s : Int)) ∣ ((BGenN r s α β : Int) - 1) := by
    rw [hBN]
    have hq := BGenQ_sub_one r s α β hαβ
    generalize (BGenQ r s α β).ediv (BGenD r s : Int) = e
    rw [hD]
    refine ⟨-β - (r : Int) * e, ?_⟩
    have e1 : (2 * (r : Int) * (s : Int)) * e = (2 * (s : Int)) * ((r : Int) * e) := by ac_rfl
    rw [Int.mul_sub]; omega
  have h2rN : (2 * (r : Int)) ∣ ((BGenN r s α β : Int) + 1) := by
    rw [hBN]
    have hq := BGenQ_add_one r s α β hαβ
    generalize (BGenQ r s α β).ediv (BGenD r s : Int) = e
    rw [hD]
    refine ⟨α - (s : Int) * e, ?_⟩
    have e1 : (2 * (r : Int) * (s : Int)) * e = (2 * (r : Int)) * ((s : Int) * e) := by ac_rfl
    rw [Int.mul_sub]; omega
  have hBNlt : BGenN r s α β < BGenD r s := BGenN_lt_D α β hs hrs
  have key : (BGenN r s α β : Int) = (n : Int) := by
    apply b_root_inj r s (BGenN r s α β : Int) (n : Int) hcop hr hs
    · exact_mod_cast Nat.zero_le _
    · rw [← BGen_cast_d]; exact_mod_cast hBNlt
    · exact_mod_cast Nat.zero_le _
    · rw [← BGen_cast_d]; exact_mod_cast hnlt
    · exact h2sN
    · exact h2rN
    · exact h2sn
    · exact h2rn
  exact_mod_cast key

/-- **Oriented B plane recovery.** The `gcd(d,n−1)·gcd(d,n+1)=2d` branch,
exposing the gcd ORIENTATION: `r=hi/2, s=lo/2` (`hi=max, lo=min`), and the
divisibilities `{2s∣(n−1), 2r∣(n+1)}` (non-mirror) OR `{2r∣(n−1), 2s∣(n+1)}`
(mirror), per which gcd is larger. (`{2r,2s}={gcd(d,n±1)}` by construction —
the committed B recovery's `(r,s)` with the orientation made explicit.) -/
theorem b_recovery_oriented (d n : Nat) (hd : 0 < d) (hn : 1 ≤ n)
    (hprod : Nat.gcd d (n-1) * Nat.gcd d (n+1) = 2*d) :
    ∃ r s : Nat, Nat.Coprime r s ∧ 0 < s ∧ s ≤ r ∧ d = 2*r*s ∧
      (((2*(s:Int)) ∣ ((n:Int)-1) ∧ (2*(r:Int)) ∣ ((n:Int)+1)) ∨
       ((2*(r:Int)) ∣ ((n:Int)-1) ∧ (2*(s:Int)) ∣ ((n:Int)+1))) := by
  have hgm1 : 1 ≤ Nat.gcd d (n-1) := Nat.gcd_pos_of_pos_left _ hd
  have hgp1 : 1 ≤ Nat.gcd d (n+1) := Nat.gcd_pos_of_pos_left _ hd
  have key2 : ∀ x, (2 ∣ Nat.gcd d x) ↔ (2 ∣ d ∧ 2 ∣ x) := fun x =>
    ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left d x), Nat.dvd_trans h (Nat.gcd_dvd_right d x)⟩,
     fun h => Nat.dvd_gcd h.1 h.2⟩
  have hpar : Nat.gcd d (n-1) % 2 = Nat.gcd d (n+1) % 2 := by
    have e1 := key2 (n-1); have e2 := key2 (n+1)
    have hp2 : (2 ∣ (n-1)) ↔ (2 ∣ (n+1)) := by omega
    omega
  have hgmev : 2 ∣ Nat.gcd d (n-1) := by
    have hev : 2 ∣ (Nat.gcd d (n-1) * Nat.gcd d (n+1)) := ⟨d, hprod⟩
    rcases (by omega : Nat.gcd d (n-1) % 2 = 0 ∨ Nat.gcd d (n-1) % 2 = 1) with h0 | h1
    · omega
    · exfalso
      have hp1 : Nat.gcd d (n+1) % 2 = 1 := by omega
      have hm := Nat.mul_mod (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) 2
      rw [h1, hp1] at hm; omega
  have hgpev : 2 ∣ Nat.gcd d (n+1) := by omega
  have hgmdvd : Nat.gcd d (n-1) ∣ (n-1) := Nat.gcd_dvd_right d (n-1)
  have hgpdvd : Nat.gcd d (n+1) ∣ (n+1) := Nat.gcd_dvd_right d (n+1)
  have hHL : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) * min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = 2*d := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h, Nat.mul_comm]; exact hprod
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]; exact hprod
  have hHev : 2 ∣ max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h]; exact hgpev
    · rw [Nat.max_eq_left h]; exact hgmev
  have hLev : 2 ∣ min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.min_eq_left h]; exact hgmev
    · rw [Nat.min_eq_right h]; exact hgpev
  have hle : min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) ≤ max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h]; exact h
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]; exact h
  have hlo1 : 1 ≤ min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · rw [Nat.min_eq_left h]; exact hgm1
    · rw [Nat.min_eq_right h]; exact hgp1
  have hHsplit : (max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n+1) ∧
        min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n-1))
      ∨ (max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n-1) ∧
        min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = Nat.gcd d (n+1)) := by
    rcases Nat.le_total (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) with h | h
    · exact Or.inl ⟨Nat.max_eq_right h, Nat.min_eq_left h⟩
    · exact Or.inr ⟨Nat.max_eq_left h, Nat.min_eq_right h⟩
  generalize hHdef : max (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = H at hHL hHev hle hHsplit
  generalize hLdef : min (Nat.gcd d (n-1)) (Nat.gcd d (n+1)) = L at hHL hLev hle hlo1 hHsplit
  have h2Hc : 2*(H/2) = H := Nat.mul_div_cancel' hHev
  have h2Lc : 2*(L/2) = L := Nat.mul_div_cancel' hLev
  have hcop : Nat.gcd (H/2) (L/2) = 1 := by
    have ha := Nat.gcd_dvd_left (H/2) (L/2)
    have hb := Nat.gcd_dvd_right (H/2) (L/2)
    have hgmgp2 : Nat.gcd H L ∣ 2 := by
      have hd1 : Nat.gcd H L ∣ (n-1) := by
        rcases hHsplit with ⟨hH, hL⟩ | ⟨hH, hL⟩
        · rw [hL]; exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d (n-1))
        · rw [hH]; exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d (n-1))
      have hd2 : Nat.gcd H L ∣ (n+1) := by
        rcases hHsplit with ⟨hH, hL⟩ | ⟨hH, hL⟩
        · rw [hH]; exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d (n+1))
        · rw [hL]; exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d (n+1))
      have hsub := Nat.dvd_sub hd2 hd1
      have h2eq : (n+1) - (n-1) = 2 := by omega
      rwa [h2eq] at hsub
    have hH2 : 2 * Nat.gcd (H/2) (L/2) ∣ H := by
      have h := Nat.mul_dvd_mul_left 2 ha; rwa [h2Hc] at h
    have hL2 : 2 * Nat.gcd (H/2) (L/2) ∣ L := by
      have h := Nat.mul_dvd_mul_left 2 hb; rwa [h2Lc] at h
    have hdvd2 : 2 * Nat.gcd (H/2) (L/2) ∣ 2 := Nat.dvd_trans (Nat.dvd_gcd hH2 hL2) hgmgp2
    have hle2 := Nat.le_of_dvd (by omega) hdvd2
    have hge : 1 ≤ Nat.gcd (H/2) (L/2) := Nat.gcd_pos_of_pos_left _ (by omega)
    omega
  refine ⟨H/2, L/2, hcop, by omega, by omega, ?_, ?_⟩
  · have hexp : 2 * (2*(H/2)*(L/2)) = H * L := by
      have h1 : 2 * (2*(H/2)*(L/2)) = (2*(H/2)) * (2*(L/2)) := by ac_rfl
      rw [h1, h2Hc, h2Lc]
    omega
  · -- divisibility orientation
    have hcastm : ((n-1:Nat):Int) = (n:Int)-1 := by omega
    have hcastp : ((n+1:Nat):Int) = (n:Int)+1 := by omega
    rcases hHsplit with ⟨hHgp, hLgm⟩ | ⟨hHgm, hLgp⟩
    · left
      refine ⟨?_, ?_⟩
      · have hN : 2*(L/2) ∣ (n-1) := by rw [h2Lc, hLgm]; exact hgmdvd
        have := Int.natCast_dvd_natCast.mpr hN
        rw [hcastm] at this; exact_mod_cast this
      · have hN : 2*(H/2) ∣ (n+1) := by rw [h2Hc, hHgp]; exact hgpdvd
        have := Int.natCast_dvd_natCast.mpr hN
        rw [hcastp] at this; exact_mod_cast this
    · right
      refine ⟨?_, ?_⟩
      · have hN : 2*(H/2) ∣ (n-1) := by rw [h2Hc, hHgm]; exact hgmdvd
        have := Int.natCast_dvd_natCast.mpr hN
        rw [hcastm] at this; exact_mod_cast this
      · have hN : 2*(L/2) ∣ (n+1) := by rw [h2Lc, hLgp]; exact hgpdvd
        have := Int.natCast_dvd_natCast.mpr hN
        rw [hcastp] at this; exact_mod_cast this

/-! ### The MIRROR B branch — slope-match + twist inverse. -/

/-- **Mirror B slope-match.** `BGenNMirror = n` when `n` shares the mirror
divisibilities `2r∣(n−1)`, `2s∣(n+1)` (the swapped order). Via
`(−BGenQ)∓1 = (2r)(−α)/(2s)β` and `b_root_inj` with `r,s` swapped. -/
theorem BGenNMirror_eq_of_recovery (r s : Nat) (α β : Int) (n : Nat)
    (hs : 0 < s) (hrs : s < r) (hcop : Nat.Coprime r s) (hαβ : α * (r : Int) + β * (s : Int) = 1)
    (hnlt : n < BGenD r s) (hn1 : 1 ≤ n)
    (h2rn : (2 * (r : Int)) ∣ ((n : Int) - 1)) (h2sn : (2 * (s : Int)) ∣ ((n : Int) + 1)) :
    BGenNMirror r s α β = n := by
  have hr : 0 < r := Nat.lt_trans hs hrs
  have hDpos : 0 < BGenD r s := BGenD_pos hs hrs
  have hdne : (BGenD r s : Int) ≠ 0 := by omega
  have hBNM : (BGenNMirror r s α β : Int)
      = (-(BGenQ r s α β)) - (BGenD r s : Int) * ((-(BGenQ r s α β)).ediv (BGenD r s : Int)) := by
    have hnn : 0 ≤ (-(BGenQ r s α β)).emod (BGenD r s : Int) := Int.emod_nonneg _ hdne
    have h1 : (BGenNMirror r s α β : Int) = (-(BGenQ r s α β)).emod (BGenD r s : Int) := by
      unfold BGenNMirror; rw [Int.toNat_of_nonneg hnn]
    rw [h1]; exact Int.emod_def _ _
  have hD : (BGenD r s : Int) = 2 * (r : Int) * (s : Int) := BGen_cast_d r s
  have hDsr : 2 * (s : Int) * (r : Int) = (BGenD r s : Int) := by rw [hD]; ac_rfl
  have h2rN : (2 * (r : Int)) ∣ ((BGenNMirror r s α β : Int) - 1) := by
    rw [hBNM]
    have hq := BGenQ_add_one r s α β hαβ
    generalize (-(BGenQ r s α β)).ediv (BGenD r s : Int) = e
    rw [hD]
    refine ⟨-α - (s : Int) * e, ?_⟩
    have e1 : (2 * (r : Int) * (s : Int)) * e = (2 * (r : Int)) * ((s : Int) * e) := by ac_rfl
    have hneg : (2 * (r : Int)) * (-α) = -((2 * (r : Int)) * α) := Int.mul_neg _ _
    rw [Int.mul_sub]; omega
  have h2sN : (2 * (s : Int)) ∣ ((BGenNMirror r s α β : Int) + 1) := by
    rw [hBNM]
    have hq := BGenQ_sub_one r s α β hαβ
    generalize (-(BGenQ r s α β)).ediv (BGenD r s : Int) = e
    rw [hD]
    refine ⟨β - (r : Int) * e, ?_⟩
    have e1 : (2 * (r : Int) * (s : Int)) * e = (2 * (s : Int)) * ((r : Int) * e) := by ac_rfl
    have hneg : (2 * (s : Int)) * (-β) = -((2 * (s : Int)) * β) := Int.mul_neg _ _
    rw [Int.mul_sub]; omega
  have hBNMlt : BGenNMirror r s α β < BGenD r s := BGenNMirror_lt_D α β hs hrs
  have key : (BGenNMirror r s α β : Int) = (n : Int) := by
    apply b_root_inj s r (BGenNMirror r s α β : Int) (n : Int) hcop.symm hs hr
    · exact_mod_cast Nat.zero_le _
    · rw [hDsr]; exact_mod_cast hBNMlt
    · exact_mod_cast Nat.zero_le _
    · rw [hDsr]; exact_mod_cast hnlt
    · exact h2rN
    · exact h2sN
    · exact h2rn
    · exact h2sn
  exact_mod_cast key

/-- The mirror B twist inverse: with `A·r+B·s=1`, `τ0M=r·T1−(B+r)·T2`,
`i0M=s·T1+(A−s)·T2` recover `(A−s)·τ0M+(B+r)·i0M=T1` and
`r·i0M−s·τ0M=T2`. -/
theorem bgen_twist_inv_mirror (A B r s T1 T2 : Int) (h1 : A * r + B * s = 1) :
    (A - s) * (r * T1 - (B + r) * T2) + (B + r) * (s * T1 + (A - s) * T2) = T1 ∧
    r * (s * T1 + (A - s) * T2) - s * (r * T1 - (B + r) * T2) = T2 := by
  refine ⟨?_, ?_⟩
  · rw [Int.mul_sub, Int.mul_add]
    have c1 : (A - s) * (r * T1) = ((A - s) * r) * T1 := by ac_rfl
    have c2 : (B + r) * (s * T1) = ((B + r) * s) * T1 := by ac_rfl
    have c3 : (A - s) * ((B + r) * T2) = ((A - s) * (B + r)) * T2 := by ac_rfl
    have c4 : (B + r) * ((A - s) * T2) = ((A - s) * (B + r)) * T2 := by ac_rfl
    rw [c1, c2, c3, c4]
    have hh : ((A - s) * r) * T1 + ((B + r) * s) * T1 = T1 := by
      have e : (A - s) * r + (B + r) * s = 1 := by
        have hx1 : (A - s) * r = A * r - s * r := by rw [Int.sub_mul]
        have hx2 : (B + r) * s = B * s + r * s := by rw [Int.add_mul]
        have hc : s * r = r * s := by ac_rfl
        omega
      rw [← Int.add_mul, e, Int.one_mul]
    omega
  · rw [Int.mul_add, Int.mul_sub]
    have c1 : r * (s * T1) = (r * s) * T1 := by ac_rfl
    have c2 : s * (r * T1) = (r * s) * T1 := by ac_rfl
    have c3 : r * ((A - s) * T2) = (r * (A - s)) * T2 := by ac_rfl
    have c4 : s * ((B + r) * T2) = (s * (B + r)) * T2 := by ac_rfl
    rw [c1, c2, c3, c4]
    have hh : (r * (A - s)) * T2 + (s * (B + r)) * T2 = T2 := by
      have e : r * (A - s) + s * (B + r) = 1 := by
        have hx1 : r * (A - s) = r * A - r * s := by rw [Int.mul_sub]
        have hx2 : s * (B + r) = s * B + s * r := by rw [Int.mul_add]
        have hc1 : r * A = A * r := by ac_rfl
        have hc2 : s * B = B * s := by ac_rfl
        have hc3 : s * r = r * s := by ac_rfl
        omega
      rw [← Int.add_mul, e, Int.one_mul]
    omega

/-- **Mirror B assembly from matched data.** -/
theorem bshape_fields_mirror (P : Shape) (hm : P.m = P.e11) (hc : 0 < P.e11)
    (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r)
    (hn : (P.e12 : Int) = (BGenNMirror r s α β : Int) * (P.e11 : Int))
    (hd : (P.e22 : Int) = (BGenD r s : Int) * (P.e11 : Int))
    (i τ : Nat)
    (hdτ : (P.e11 : Int) ∣ ((BGenA r s α β - (s : Int)) * (τ : Int)
        + (BGenB r s α β + (r : Int)) * (i : Int) - (P.t1 : Int)))
    (hdi : (P.e11 : Int) ∣ ((r : Int) * (i : Int) - (s : Int) * (τ : Int) - (P.t2 : Int))) :
    P = BShapeGenMirror P.e11 r s i τ α β hαβ hs hrs hc := by
  letI : NeZero P.e11 := ⟨by omega⟩
  apply shape_ext_data
  · rfl
  · show P.e12 = P.e11 * BGenNMirror r s α β
    have h : (P.e12 : Int) = ((P.e11 * BGenNMirror r s α β : Nat) : Int) := by
      rw [Int.natCast_mul, hn]; exact Int.mul_comm _ _
    exact_mod_cast h
  · show P.e22 = P.e11 * BGenD r s
    have h : (P.e22 : Int) = ((P.e11 * BGenD r s : Nat) : Int) := by
      rw [Int.natCast_mul, hd]; exact Int.mul_comm _ _
    exact_mod_cast h
  · show P.m = P.e11; exact hm
  · show P.t1 = (intToFinP P.e11 ((BGenA r s α β - (s : Int)) * (τ : Int)
        + (BGenB r s α β + (r : Int)) * (i : Int))).val
    symm; rw [intToFinP_eq_of_dvd_sub P.e11 hdτ]
    apply intToFinP_val_eq_of_emod
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le P.t1)
      (by have := P.t1_lt; rw [hm] at this; exact_mod_cast this)
  · show P.t2 = (intToFinP P.e11 ((r : Int) * (i : Int) - (s : Int) * (τ : Int))).val
    symm; rw [intToFinP_eq_of_dvd_sub P.e11 hdi]
    apply intToFinP_val_eq_of_emod
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le P.t2)
      (by have := P.t2_lt; rw [hm] at this; exact_mod_cast this)

/-- **Mirror B exhaustion, the matched branch.** -/
theorem bshape_match_mirror (P : Shape) (hm : P.m = P.e11) (hc : 0 < P.e11)
    (r s : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r)
    (hn : (P.e12 : Int) = (BGenNMirror r s α β : Int) * (P.e11 : Int))
    (hd : (P.e22 : Int) = (BGenD r s : Int) * (P.e11 : Int)) :
    ∃ (i τ : Nat), P = BShapeGenMirror P.e11 r s i τ α β hαβ hs hrs hc := by
  letI : NeZero P.e11 := ⟨by omega⟩
  obtain ⟨hinv1, hinv2⟩ := bgen_twist_inv_mirror (BGenA r s α β) (BGenB r s α β) (r : Int) (s : Int)
    (P.t1 : Int) (P.t2 : Int) (BGen_Ar_Bs r s α β hαβ)
  refine ⟨(intToFinP P.e11 ((s : Int) * (P.t1 : Int)
            + (BGenA r s α β - (s : Int)) * (P.t2 : Int))).val,
          (intToFinP P.e11 ((r : Int) * (P.t1 : Int)
            - (BGenB r s α β + (r : Int)) * (P.t2 : Int))).val, ?_⟩
  apply bshape_fields_mirror P hm hc r s α β hαβ hs hrs hn hd
  · have hr1 : (P.e11 : Int) ∣ ((BGenA r s α β - (s : Int))
        * ((r : Int) * (P.t1 : Int) - (BGenB r s α β + (r : Int)) * (P.t2 : Int))
        + (BGenB r s α β + (r : Int))
        * ((s : Int) * (P.t1 : Int) + (BGenA r s α β - (s : Int)) * (P.t2 : Int))
        - (P.t1 : Int)) := by
      rw [hinv1, Int.sub_self]; exact Int.dvd_zero _
    exact twist_field_dvd2 P.e11 (BGenA r s α β - (s : Int)) (BGenB r s α β + (r : Int)) (P.t1 : Int)
      ((r : Int) * (P.t1 : Int) - (BGenB r s α β + (r : Int)) * (P.t2 : Int))
      ((s : Int) * (P.t1 : Int) + (BGenA r s α β - (s : Int)) * (P.t2 : Int)) hr1
  · have hr2 : (P.e11 : Int) ∣ ((r : Int)
        * ((s : Int) * (P.t1 : Int) + (BGenA r s α β - (s : Int)) * (P.t2 : Int))
        - (s : Int) * ((r : Int) * (P.t1 : Int) - (BGenB r s α β + (r : Int)) * (P.t2 : Int))
        - (P.t2 : Int)) := by
      rw [hinv2, Int.sub_self]; exact Int.dvd_zero _
    exact twist_field_dvd2_sub P.e11 (r : Int) (s : Int) (P.t2 : Int)
      ((s : Int) * (P.t1 : Int) + (BGenA r s α β - (s : Int)) * (P.t2 : Int))
      ((r : Int) * (P.t1 : Int) - (BGenB r s α β + (r : Int)) * (P.t2 : Int)) hr2

/-- **Square B (`d=2`).** The Bouwer square `(r,s)=(1,1)`: `e12=e11`,
`e22=2·e11` matches `BShape e11 τ i` with `τ=t1`, `i=intToFinP c (t1−t2)`. -/
theorem bshape_match_square (P : Shape) (hm : P.m = P.e11) (hc : 0 < P.e11)
    (he12 : P.e12 = P.e11) (he22 : P.e22 = 2 * P.e11) :
    ∃ (τ i : Nat), P = BShape P.e11 τ i P.pos11 := by
  letI : NeZero P.e11 := ⟨by omega⟩
  refine ⟨P.t1, (intToFinP P.e11 ((P.t1 : Int) - (P.t2 : Int))).val, ?_⟩
  apply shape_ext_data
  · rfl
  · show P.e12 = P.e11; exact he12
  · show P.e22 = 2 * P.e11; exact he22
  · show P.m = P.e11; exact hm
  · show P.t1 = (intToFinP P.e11 (P.t1 : Int)).val
    symm; apply intToFinP_val_eq_of_emod
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le P.t1)
      (by have := P.t1_lt; rw [hm] at this; exact_mod_cast this)
  · show P.t2 = (intToFinP P.e11 ((P.t1 : Int)
        - ((intToFinP P.e11 ((P.t1 : Int) - (P.t2 : Int))).val : Int))).val
    symm
    have hdvd : (P.e11 : Int) ∣ (((P.t1 : Int)
        - ((intToFinP P.e11 ((P.t1 : Int) - (P.t2 : Int))).val : Int)) - (P.t2 : Int)) := by
      have hb := intToFinP_val_dvd P.e11 ((P.t1 : Int) - (P.t2 : Int))
      have heq : ((P.t1 : Int) - ((intToFinP P.e11 ((P.t1 : Int) - (P.t2 : Int))).val : Int))
          - (P.t2 : Int)
          = -(((intToFinP P.e11 ((P.t1 : Int) - (P.t2 : Int))).val : Int)
              - ((P.t1 : Int) - (P.t2 : Int))) := by omega
      rw [heq]; exact (Int.dvd_neg).mpr hb
    rw [intToFinP_eq_of_dvd_sub P.e11 hdvd]
    apply intToFinP_val_eq_of_emod
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le P.t2)
      (by have := P.t2_lt; rw [hm] at this; exact_mod_cast this)

/-! ### The exhaustion dispatch. -/

/-- **THE EXHAUSTION.** Every `σ`-stable census shape `P` with `m = e11`
is one of: a signed rhombic `XShapeGenS`, a rectangular `BShapeGen`, its
mirror `BShapeGenMirror`, or the square `BShape` (`d=2`). The slope
congruence gives `n,d` (`n²≡1 mod d`); `d=1` is the square X
(`(r,s,α,β)=(1,0,1,0)`), `d≥2` splits by `gcd_prod_dichotomy` (`=d`→X,
`=2d`→B), and the B side splits further by the gcd orientation
(`b_recovery_oriented`) into non-mirror / mirror / square. -/
theorem isXB_exhaustion (P : Shape) (hXB : IsXB P) (hm : P.m = P.e11) :
    (∃ (r i : Nat) (s α β : Int) (hrs : s.natAbs < r) (hαβ : α * (r : Int) + β * s = 1),
        P = XShapeGenS P.e11 r i s α β hαβ hrs P.pos11)
    ∨ (∃ (r s i τ : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1)
          (hs : 0 < s) (hrs : s < r),
        P = BShapeGen P.e11 r s i τ α β hαβ hs hrs P.pos11)
    ∨ (∃ (r s i τ : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1)
          (hs : 0 < s) (hrs : s < r),
        P = BShapeGenMirror P.e11 r s i τ α β hαβ hs hrs P.pos11)
    ∨ (∃ (τ i : Nat), P = BShape P.e11 τ i P.pos11) := by
  have hc : 0 < P.e11 := P.pos11
  have he11I : (0 : Int) < (P.e11 : Int) := by exact_mod_cast hc
  obtain ⟨n, d, hne, hde, hdvd⟩ := isXB_slope_congruence P hXB
  have hn0 : 0 ≤ n := by
    rcases (by omega : n ≤ -1 ∨ 0 ≤ n) with h | h
    · exfalso
      have hle := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ (P.e11 : Int))
      rw [Int.neg_one_mul] at hle
      have h0 : (0 : Int) ≤ n * (P.e11 : Int) := by rw [← hne]; exact_mod_cast Nat.zero_le _
      omega
    · exact h
  have hd1 : 1 ≤ d := by
    rcases (by omega : d ≤ 0 ∨ 1 ≤ d) with h | h
    · exfalso
      have hle := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ (P.e11 : Int))
      rw [Int.zero_mul] at hle
      have h0 : (0 : Int) < d * (P.e11 : Int) := by
        rw [← hde]; have := P.pos22; exact_mod_cast this
      omega
    · exact h
  have hnd : n < d := by
    have h12 : (P.e12 : Int) < (P.e22 : Int) := by have := P.e12_lt; exact_mod_cast this
    rw [hne, hde] at h12
    rcases (by omega : n < d ∨ d ≤ n) with h | h
    · exact h
    · exfalso
      have := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ (P.e11 : Int))
      omega
  -- Nat slope/index
  obtain ⟨N, hNI⟩ : ∃ N : Nat, (N : Int) = n := ⟨n.toNat, Int.toNat_of_nonneg hn0⟩
  obtain ⟨D, hDI⟩ : ∃ D : Nat, (D : Int) = d := ⟨d.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hND : N < D := by
    have h : (N : Int) < (D : Int) := by rw [hNI, hDI]; exact hnd
    exact_mod_cast h
  have hD1 : 1 ≤ D := by
    have h : (1 : Int) ≤ (D : Int) := by rw [hDI]; exact hd1
    exact_mod_cast h
  have he12N : (P.e12 : Int) = (N : Int) * (P.e11 : Int) := by rw [hNI]; exact hne
  have he22D : (P.e22 : Int) = (D : Int) * (P.e11 : Int) := by rw [hDI]; exact hde
  -- d = 1: square X
  rcases (by omega : D = 1 ∨ 2 ≤ D) with hD1' | hD2
  · -- N = 0 (N < D = 1)
    have hN0 : N = 0 := by omega
    letI : NeZero P.e11 := ⟨by omega⟩
    have hsr : (0 : Int).natAbs < 1 := by decide
    have hαβ : (1 : Int) * ((1 : Nat) : Int) + (0 : Int) * (0 : Int) = 1 := by decide
    have hXN : XGenNS 1 0 1 0 = 0 := by decide
    have hXD : XGenDS 1 0 = 1 := by decide
    have hn' : (P.e12 : Int) = (XGenNS 1 0 1 0 : Int) * (P.e11 : Int) := by
      rw [he12N, hN0, hXN]
    have hd' : (P.e22 : Int) = (XGenDS 1 0 : Int) * (P.e11 : Int) := by
      rw [he22D, hD1', hXD]
    obtain ⟨i, hi⟩ := xshape_match P hXB hm 1 0 1 0 hsr hαβ hn' hd'
    exact Or.inl ⟨1, i, 0, 1, 0, hsr, hαβ, hi⟩
  · -- d ≥ 2: N ≥ 1
    have hd2I : (2 : Int) ≤ d := by rw [← hDI]; exact_mod_cast hD2
    have he12Nat : P.e12 = N * P.e11 := by exact_mod_cast he12N
    have he22Nat : P.e22 = D * P.e11 := by exact_mod_cast he22D
    have hN1 : 1 ≤ N := by
      rcases (by omega : N = 0 ∨ 1 ≤ N) with h | h
      · exfalso
        have hn0' : n = 0 := by omega
        rw [hn0'] at hdvd
        have he : (0 : Int) * 0 - 1 = -(1 : Int) := by omega
        rw [he] at hdvd
        have hd1' : d ∣ (1 : Int) := (Int.dvd_neg).mp hdvd
        have := Int.le_of_dvd (by omega) hd1'; omega
      · exact h
    have hroot : D ∣ (N - 1) * (N + 1) := by
      have hI : (D : Int) ∣ ((N : Int) - 1) * ((N : Int) + 1) := by
        rw [hNI, hDI]
        have he : (n - 1) * (n + 1) = n * n - 1 := by
          have := int_dsq n 1; rwa [Int.mul_one] at this
        rw [he]; exact hdvd
      have hcast : (((N - 1) * (N + 1) : Nat) : Int) = ((N : Int) - 1) * ((N : Int) + 1) := by
        have : ((N - 1 : Nat) : Int) = (N : Int) - 1 := by omega
        have h2 : ((N + 1 : Nat) : Int) = (N : Int) + 1 := by omega
        rw [Int.natCast_mul, this, h2]
      have : (D : Int) ∣ (((N - 1) * (N + 1) : Nat) : Int) := by rw [hcast]; exact hI
      exact_mod_cast this
    rcases gcd_prod_dichotomy D N (by omega) hN1 hroot with hX | hB
    · -- X branch
      obtain ⟨r, s, α, β, hrs, hαβ, i, hi⟩ :=
        isXB_X_slopematch P hXB hm D N hD2 hN1 hND he12N he22D hroot hX
      exact Or.inl ⟨r, i, s, α, β, hrs, hαβ, hi⟩
    · -- B branch
      obtain ⟨r, s, hcop, hs, hsr, hd2rs, hdisj⟩ := b_recovery_oriented D N (by omega) hN1 hB
      have hDe : (D : Int) = (BGenD r s : Int) := by rw [hd2rs]; rw [BGen_cast_d]; ac_rfl
      obtain ⟨α, β, hαβ⟩ := exists_int_bezout_of_coprime hcop
      rcases (by omega : s < r ∨ s = r) with hsr' | hseq
      · -- s < r : non-mirror or mirror
        rcases hdisj with ⟨hd1', hd2'⟩ | ⟨hd1', hd2'⟩
        · -- non-mirror → BShapeGen
          have hbn : BGenN r s α β = N := by
            apply BGenN_eq_of_recovery r s α β N hs hsr' hcop hαβ
            · have hBD : BGenD r s = D := hd2rs.symm
              rw [hBD]; exact hND
            · exact hN1
            · exact hd1'
            · exact hd2'
          have hn' : (P.e12 : Int) = (BGenN r s α β : Int) * (P.e11 : Int) := by
            rw [he12N, hbn]
          have hd' : (P.e22 : Int) = (BGenD r s : Int) * (P.e11 : Int) := by
            rw [he22D, ← hDe]
          obtain ⟨i, τ, hi⟩ := bshape_match P hm hc r s α β hαβ hs hsr' hn' hd'
          exact Or.inr (Or.inl ⟨r, s, i, τ, α, β, hαβ, hs, hsr', hi⟩)
        · -- mirror → BShapeGenMirror
          have hbn : BGenNMirror r s α β = N := by
            apply BGenNMirror_eq_of_recovery r s α β N hs hsr' hcop hαβ
            · have hBD : BGenD r s = D := hd2rs.symm
              rw [hBD]; exact hND
            · exact hN1
            · exact hd1'
            · exact hd2'
          have hn' : (P.e12 : Int) = (BGenNMirror r s α β : Int) * (P.e11 : Int) := by
            rw [he12N, hbn]
          have hd' : (P.e22 : Int) = (BGenD r s : Int) * (P.e11 : Int) := by
            rw [he22D, ← hDe]
          obtain ⟨i, τ, hi⟩ := bshape_match_mirror P hm hc r s α β hαβ hs hsr' hn' hd'
          exact Or.inr (Or.inr (Or.inl ⟨r, s, i, τ, α, β, hαβ, hs, hsr', hi⟩))
      · -- s = r : the square (r=s=1, D=2)
        have hr1 : r = 1 := by
          have hg : Nat.gcd r r = 1 := by have h := hcop; rw [hseq] at h; exact h
          rwa [Nat.gcd_self] at hg
        have hs1 : s = 1 := by rw [hseq]; exact hr1
        have hD2eq : D = 2 := by have h := hd2rs; rw [hr1, hs1] at h; omega
        have hN1eq : N = 1 := by omega
        have he12' : P.e12 = P.e11 := by rw [he12Nat, hN1eq, Nat.one_mul]
        have he22' : P.e22 = 2 * P.e11 := by rw [he22Nat, hD2eq]
        obtain ⟨τ, i, hi⟩ := bshape_match_square P hm hc he12' he22'
        exact Or.inr (Or.inr (Or.inr ⟨τ, i, hi⟩))

/-! ### The central quotient (`m < e11`).

A σ-stable shape with `m < e11` is the central quotient of a family-parameter
shape (same HNF plane, period `e11`). The covering shape need not be
σ-stable. `centralQuotientTo` shrinks its central period to `m`. -/

/-- The central quotient: same plane, period `m ∣ F.m`, twists reduced
mod `m`. -/
def centralQuotientTo (F : Shape) (m : Nat) (hm0 : 0 < m) (hm : m ∣ F.m) : Shape :=
  haveI : NeZero m := ⟨Nat.ne_of_gt hm0⟩
  { e11 := F.e11
    e12 := F.e12
    e22 := F.e22
    m := m
    t1 := (intToFinP m (F.t1 : Int)).val
    t2 := (intToFinP m (F.t2 : Int)).val
    pos11 := F.pos11
    pos22 := F.pos22
    posm := hm0
    e12_lt := F.e12_lt
    t1_lt := (intToFinP m (F.t1 : Int)).isLt
    t2_lt := (intToFinP m (F.t2 : Int)).isLt
    dvd11 := Nat.dvd_trans hm F.dvd11
    dvd12 := Nat.dvd_trans hm F.dvd12
    dvd22 := Nat.dvd_trans hm F.dvd22 }

@[simp] theorem centralQuotientTo_e11 (F : Shape) (m : Nat) (hm0) (hm) :
    (centralQuotientTo F m hm0 hm).e11 = F.e11 := rfl
@[simp] theorem centralQuotientTo_e12 (F : Shape) (m : Nat) (hm0) (hm) :
    (centralQuotientTo F m hm0 hm).e12 = F.e12 := rfl
@[simp] theorem centralQuotientTo_e22 (F : Shape) (m : Nat) (hm0) (hm) :
    (centralQuotientTo F m hm0 hm).e22 = F.e22 := rfl
@[simp] theorem centralQuotientTo_m (F : Shape) (m : Nat) (hm0) (hm) :
    (centralQuotientTo F m hm0 hm).m = m := rfl

/-- **Double reduction.** Reducing mod `n` then mod `m` (with `m ∣ n`)
equals reducing mod `m`. -/
theorem intToFinP_reduce_reduce (m n : Nat) [NeZero m] [NeZero n] (hmn : m ∣ n) (x : Int) :
    (intToFinP m ((intToFinP n x).val : Int)).val = (intToFinP m x).val := by
  have hdvd : (m : Int) ∣ (((intToFinP n x).val : Int) - x) := by
    have hb := intToFinP_val_dvd n x
    have hmnI : (m : Int) ∣ (n : Int) := by exact_mod_cast hmn
    exact Int.dvd_trans hmnI hb
  rw [intToFinP_eq_of_dvd_sub m hdvd]

/-- **Cover field-match (generic).** If `F` has `P`'s plane and `m ∣ F.m`,
and `F`'s twists are `≡ P`'s mod `m`, then `P = centralQuotientTo F m`. -/
theorem cover_fields (P F : Shape) (hm0 : 0 < P.m) (hmF : P.m ∣ F.m)
    (h11 : F.e11 = P.e11) (h12 : F.e12 = P.e12) (h22 : F.e22 = P.e22)
    (hdt1 : (P.m : Int) ∣ ((F.t1 : Int) - (P.t1 : Int)))
    (hdt2 : (P.m : Int) ∣ ((F.t2 : Int) - (P.t2 : Int))) :
    P = centralQuotientTo F P.m hm0 hmF := by
  letI : NeZero P.m := ⟨by omega⟩
  apply shape_ext_data
  · show P.e11 = F.e11; exact h11.symm
  · show P.e12 = F.e12; exact h12.symm
  · show P.e22 = F.e22; exact h22.symm
  · show P.m = P.m; rfl
  · show P.t1 = (intToFinP P.m (F.t1 : Int)).val
    symm; rw [intToFinP_eq_of_dvd_sub P.m hdt1]
    apply intToFinP_val_eq_of_emod
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le P.t1) (by exact_mod_cast P.t1_lt)
  · show P.t2 = (intToFinP P.m (F.t2 : Int)).val
    symm; rw [intToFinP_eq_of_dvd_sub P.m hdt2]
    apply intToFinP_val_eq_of_emod
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le P.t2) (by exact_mod_cast P.t2_lt)

/-- The cover twist congruence: a mod-`m` central match `m ∣ (y − t)` plus
`m ∣ n` gives `m ∣ (↑(intToFinP n y).val − t)` (the family twist, reduced
mod `m`, still matches). -/
theorem cover_twist_dvd (m n : Nat) [NeZero m] [NeZero n] (hmn : (m : Int) ∣ (n : Int))
    (y t : Int) (hrec : (m : Int) ∣ (y - t)) :
    (m : Int) ∣ (((intToFinP n y).val : Int) - t) := by
  have hb : (m : Int) ∣ (((intToFinP n y).val : Int) - y) :=
    Int.dvd_trans hmn (intToFinP_val_dvd n y)
  have hsum := Int.dvd_add hb hrec
  have heq : (((intToFinP n y).val : Int) - y) + (y - t) = ((intToFinP n y).val : Int) - t := by omega
  rwa [heq] at hsum

/-- **X cover.** `IsXB P` (any `m`) + a slope-matched X family ⟹ `P` is the
central quotient of an `XShapeGenS` cover. (Like `xshape_match`, but the
central recovery runs mod `P.m`, and the assembly is `centralQuotientTo`.) -/
theorem xshape_cover_match (P : Shape) (hXB : IsXB P)
    (r : Nat) (s α β : Int) (hrs : s.natAbs < r) (hαβ : α * (r : Int) + β * s = 1)
    (hn : (P.e12 : Int) = (XGenNS r s α β : Int) * (P.e11 : Int))
    (hd : (P.e22 : Int) = (XGenDS r s : Int) * (P.e11 : Int)) :
    ∃ i : Nat, P = centralQuotientTo (XShapeGenS P.e11 r i s α β hαβ hrs P.pos11) P.m P.posm P.dvd11 := by
  letI : NeZero P.e11 := ⟨by have := P.pos11; omega⟩
  letI : NeZero P.m := ⟨by have := P.posm; omega⟩
  have he11 : (P.e11 : Int) ≠ 0 := by have := P.pos11; exact_mod_cast (by omega : P.e11 ≠ 0)
  have hmn : (P.m : Int) ∣ (P.e11 : Int) := by exact_mod_cast P.dvd11
  obtain ⟨n', d', B', hn', hd', hBeq, hcc1, hcc2⟩ := isXB_central_conditions_m P hXB
  have hn'eq : n' = (XGenNS r s α β : Int) := by
    have heq : n' * (P.e11 : Int) = (XGenNS r s α β : Int) * (P.e11 : Int) := by rw [← hn', ← hn]
    have h0 : (n' - (XGenNS r s α β : Int)) * (P.e11 : Int) = 0 := by rw [Int.sub_mul]; omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · omega
    · exact absurd h he11
  have hd'eq : d' = (XGenDS r s : Int) := by
    have heq : d' * (P.e11 : Int) = (XGenDS r s : Int) * (P.e11 : Int) := by rw [← hd', ← hd]
    have h0 : (d' - (XGenDS r s : Int)) * (P.e11 : Int) = 0 := by rw [Int.sub_mul]; omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · omega
    · exact absurd h he11
  subst hn'eq; subst hd'eq
  have hd0 : (XGenDS r s : Int) ≠ 0 := by
    have h : XGenDS r s ≠ 0 := by have := XGenDS_pos hrs; omega
    exact_mod_cast h
  have hW := central_recover_line (P.m : Int) (XGenAS r s α β) (XGenBS r s α β)
      (r : Int) s (XGenNS r s α β : Int) (XGenDS r s : Int) B' (P.t1 : Int) (P.t2 : Int)
      (XGenS_Ar_Bs r s α β hαβ) (XGenS_As_Br r s α β hrs) (XGenS_cast_d r s hrs)
      hd0 hBeq hcc1 hcc2
  obtain ⟨hri1, hri2⟩ := central_recover_i (P.m : Int) (XGenAS r s α β) (XGenBS r s α β)
      (r : Int) s (P.t1 : Int) (P.t2 : Int) (XGenS_su_Av r s α β hαβ) hW
  refine ⟨(intToFinP P.m (s * (P.t1 : Int) + XGenAS r s α β * (P.t2 : Int))).val, ?_⟩
  apply cover_fields P (XShapeGenS P.e11 r _ s α β hαβ hrs P.pos11) P.posm P.dvd11
  · rfl
  · show P.e11 * XGenNS r s α β = P.e12
    have h : (P.e12 : Int) = ((P.e11 * XGenNS r s α β : Nat) : Int) := by
      rw [Int.natCast_mul, hn]; exact Int.mul_comm _ _
    exact_mod_cast h.symm
  · show P.e11 * XGenDS r s = P.e22
    have h : (P.e22 : Int) = ((P.e11 * XGenDS r s : Nat) : Int) := by
      rw [Int.natCast_mul, hd]; exact Int.mul_comm _ _
    exact_mod_cast h.symm
  · exact cover_twist_dvd P.m P.e11 hmn
      ((XGenBS r s α β - XGenAS r s α β) * ((intToFinP P.m (s * (P.t1 : Int) + XGenAS r s α β * (P.t2 : Int))).val : Int))
      (P.t1 : Int)
      (twist_field_dvd P.m (XGenBS r s α β - XGenAS r s α β) (P.t1 : Int)
        (s * (P.t1 : Int) + XGenAS r s α β * (P.t2 : Int)) hri1)
  · exact cover_twist_dvd P.m P.e11 hmn
      (((r : Int) + s) * ((intToFinP P.m (s * (P.t1 : Int) + XGenAS r s α β * (P.t2 : Int))).val : Int))
      (P.t2 : Int)
      (twist_field_dvd P.m ((r : Int) + s) (P.t2 : Int)
        (s * (P.t1 : Int) + XGenAS r s α β * (P.t2 : Int)) hri2)

/-- **B cover** (non-mirror). -/
theorem bshape_cover_match (P : Shape) (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r)
    (hn : (P.e12 : Int) = (BGenN r s α β : Int) * (P.e11 : Int))
    (hd : (P.e22 : Int) = (BGenD r s : Int) * (P.e11 : Int)) :
    ∃ (i τ : Nat),
      P = centralQuotientTo (BShapeGen P.e11 r s i τ α β hαβ hs hrs P.pos11) P.m P.posm P.dvd11 := by
  letI : NeZero P.e11 := ⟨by have := P.pos11; omega⟩
  letI : NeZero P.m := ⟨by have := P.posm; omega⟩
  have hmn : (P.m : Int) ∣ (P.e11 : Int) := by exact_mod_cast P.dvd11
  obtain ⟨hinv1, hinv2⟩ := bgen_twist_inv (BGenA r s α β) (BGenB r s α β) (r : Int) (s : Int)
    (P.t1 : Int) (P.t2 : Int) (BGen_Ar_Bs r s α β hαβ)
  refine ⟨(intToFinP P.m ((s : Int) * (P.t1 : Int) - BGenA r s α β * (P.t2 : Int))).val,
          (intToFinP P.m ((r : Int) * (P.t1 : Int) + BGenB r s α β * (P.t2 : Int))).val, ?_⟩
  apply cover_fields P (BShapeGen P.e11 r s _ _ α β hαβ hs hrs P.pos11) P.posm P.dvd11
  · rfl
  · show P.e11 * BGenN r s α β = P.e12
    have h : (P.e12 : Int) = ((P.e11 * BGenN r s α β : Nat) : Int) := by
      rw [Int.natCast_mul, hn]; exact Int.mul_comm _ _
    exact_mod_cast h.symm
  · show P.e11 * BGenD r s = P.e22
    have h : (P.e22 : Int) = ((P.e11 * BGenD r s : Nat) : Int) := by
      rw [Int.natCast_mul, hd]; exact Int.mul_comm _ _
    exact_mod_cast h.symm
  · have hr1 : (P.m : Int) ∣ (BGenA r s α β * ((r : Int) * (P.t1 : Int) + BGenB r s α β * (P.t2 : Int))
        + BGenB r s α β * ((s : Int) * (P.t1 : Int) - BGenA r s α β * (P.t2 : Int)) - (P.t1 : Int)) := by
      rw [hinv1, Int.sub_self]; exact Int.dvd_zero _
    exact cover_twist_dvd P.m P.e11 hmn _ (P.t1 : Int)
      (twist_field_dvd2 P.m (BGenA r s α β) (BGenB r s α β) (P.t1 : Int)
        ((r : Int) * (P.t1 : Int) + BGenB r s α β * (P.t2 : Int))
        ((s : Int) * (P.t1 : Int) - BGenA r s α β * (P.t2 : Int)) hr1)
  · have hr2 : (P.m : Int) ∣ ((s : Int) * ((r : Int) * (P.t1 : Int) + BGenB r s α β * (P.t2 : Int))
        - (r : Int) * ((s : Int) * (P.t1 : Int) - BGenA r s α β * (P.t2 : Int)) - (P.t2 : Int)) := by
      rw [hinv2, Int.sub_self]; exact Int.dvd_zero _
    exact cover_twist_dvd P.m P.e11 hmn _ (P.t2 : Int)
      (twist_field_dvd2_sub P.m (s : Int) (r : Int) (P.t2 : Int)
        ((r : Int) * (P.t1 : Int) + BGenB r s α β * (P.t2 : Int))
        ((s : Int) * (P.t1 : Int) - BGenA r s α β * (P.t2 : Int)) hr2)

/-- **B cover** (mirror). -/
theorem bshape_cover_match_mirror (P : Shape) (r s : Nat) (α β : Int)
    (hαβ : α * (r : Int) + β * (s : Int) = 1) (hs : 0 < s) (hrs : s < r)
    (hn : (P.e12 : Int) = (BGenNMirror r s α β : Int) * (P.e11 : Int))
    (hd : (P.e22 : Int) = (BGenD r s : Int) * (P.e11 : Int)) :
    ∃ (i τ : Nat),
      P = centralQuotientTo (BShapeGenMirror P.e11 r s i τ α β hαβ hs hrs P.pos11) P.m P.posm P.dvd11 := by
  letI : NeZero P.e11 := ⟨by have := P.pos11; omega⟩
  letI : NeZero P.m := ⟨by have := P.posm; omega⟩
  have hmn : (P.m : Int) ∣ (P.e11 : Int) := by exact_mod_cast P.dvd11
  obtain ⟨hinv1, hinv2⟩ := bgen_twist_inv_mirror (BGenA r s α β) (BGenB r s α β) (r : Int) (s : Int)
    (P.t1 : Int) (P.t2 : Int) (BGen_Ar_Bs r s α β hαβ)
  refine ⟨(intToFinP P.m ((s : Int) * (P.t1 : Int) + (BGenA r s α β - (s : Int)) * (P.t2 : Int))).val,
          (intToFinP P.m ((r : Int) * (P.t1 : Int) - (BGenB r s α β + (r : Int)) * (P.t2 : Int))).val, ?_⟩
  apply cover_fields P (BShapeGenMirror P.e11 r s _ _ α β hαβ hs hrs P.pos11) P.posm P.dvd11
  · rfl
  · show P.e11 * BGenNMirror r s α β = P.e12
    have h : (P.e12 : Int) = ((P.e11 * BGenNMirror r s α β : Nat) : Int) := by
      rw [Int.natCast_mul, hn]; exact Int.mul_comm _ _
    exact_mod_cast h.symm
  · show P.e11 * BGenD r s = P.e22
    have h : (P.e22 : Int) = ((P.e11 * BGenD r s : Nat) : Int) := by
      rw [Int.natCast_mul, hd]; exact Int.mul_comm _ _
    exact_mod_cast h.symm
  · have hr1 : (P.m : Int) ∣ ((BGenA r s α β - (s : Int))
        * ((r : Int) * (P.t1 : Int) - (BGenB r s α β + (r : Int)) * (P.t2 : Int))
        + (BGenB r s α β + (r : Int))
        * ((s : Int) * (P.t1 : Int) + (BGenA r s α β - (s : Int)) * (P.t2 : Int))
        - (P.t1 : Int)) := by
      rw [hinv1, Int.sub_self]; exact Int.dvd_zero _
    exact cover_twist_dvd P.m P.e11 hmn _ (P.t1 : Int)
      (twist_field_dvd2 P.m (BGenA r s α β - (s : Int)) (BGenB r s α β + (r : Int)) (P.t1 : Int)
        ((r : Int) * (P.t1 : Int) - (BGenB r s α β + (r : Int)) * (P.t2 : Int))
        ((s : Int) * (P.t1 : Int) + (BGenA r s α β - (s : Int)) * (P.t2 : Int)) hr1)
  · have hr2 : (P.m : Int) ∣ ((r : Int)
        * ((s : Int) * (P.t1 : Int) + (BGenA r s α β - (s : Int)) * (P.t2 : Int))
        - (s : Int) * ((r : Int) * (P.t1 : Int) - (BGenB r s α β + (r : Int)) * (P.t2 : Int))
        - (P.t2 : Int)) := by
      rw [hinv2, Int.sub_self]; exact Int.dvd_zero _
    exact cover_twist_dvd P.m P.e11 hmn _ (P.t2 : Int)
      (twist_field_dvd2_sub P.m (r : Int) (s : Int) (P.t2 : Int)
        ((s : Int) * (P.t1 : Int) + (BGenA r s α β - (s : Int)) * (P.t2 : Int))
        ((r : Int) * (P.t1 : Int) - (BGenB r s α β + (r : Int)) * (P.t2 : Int)) hr2)

/-- **Square B cover** (d=2). -/
theorem bshape_cover_square (P : Shape) (hc : 0 < P.e11)
    (he12 : P.e12 = P.e11) (he22 : P.e22 = 2 * P.e11) :
    ∃ (τ i : Nat), P = centralQuotientTo (BShape P.e11 τ i P.pos11) P.m P.posm P.dvd11 := by
  letI : NeZero P.e11 := ⟨by omega⟩
  letI : NeZero P.m := ⟨by have := P.posm; omega⟩
  have hmn : (P.m : Int) ∣ (P.e11 : Int) := by exact_mod_cast P.dvd11
  refine ⟨P.t1, (intToFinP P.m ((P.t1 : Int) - (P.t2 : Int))).val, ?_⟩
  apply cover_fields P (BShape P.e11 P.t1 _ P.pos11) P.posm P.dvd11
  · rfl
  · show P.e11 = P.e12; exact he12.symm
  · show 2 * P.e11 = P.e22; exact he22.symm
  · exact cover_twist_dvd P.m P.e11 hmn (P.t1 : Int) (P.t1 : Int)
      (by rw [Int.sub_self]; exact Int.dvd_zero _)
  · have hr2 : (P.m : Int) ∣ (((P.t1 : Int)
        - ((intToFinP P.m ((P.t1 : Int) - (P.t2 : Int))).val : Int)) - (P.t2 : Int)) := by
      have hb := intToFinP_val_dvd P.m ((P.t1 : Int) - (P.t2 : Int))
      have heq : ((P.t1 : Int) - ((intToFinP P.m ((P.t1 : Int) - (P.t2 : Int))).val : Int)) - (P.t2 : Int)
          = -(((intToFinP P.m ((P.t1 : Int) - (P.t2 : Int))).val : Int) - ((P.t1 : Int) - (P.t2 : Int))) := by omega
      rw [heq]; exact (Int.dvd_neg).mpr hb
    exact cover_twist_dvd P.m P.e11 hmn _ (P.t2 : Int) hr2

/-- X cover branch (d≥2) — the slope-matched recovery + `xshape_cover_match`. -/
theorem isXB_X_slopematch_cover (P : Shape) (hXB : IsXB P)
    (d n : Nat) (hd2 : 2 ≤ d) (hn1 : 1 ≤ n) (hnlt : n < d)
    (he12 : (P.e12 : Int) = (n : Int) * (P.e11 : Int))
    (he22 : (P.e22 : Int) = (d : Int) * (P.e11 : Int))
    (hroot : d ∣ (n-1)*(n+1))
    (hprodX : Nat.gcd d (n-1) * Nat.gcd d (n+1) = d) :
    ∃ (r : Nat) (s α β : Int) (hrs : s.natAbs < r) (hαβ : α * (r : Int) + β * s = 1) (i : Nat),
      P = centralQuotientTo (XShapeGenS P.e11 r i s α β hαβ hrs P.pos11) P.m P.posm P.dvd11 := by
  obtain ⟨r, s, hcop, hsr, hgm, hgp⟩ := signed_recovery_X d n (by omega) hn1 hroot hprodX
  obtain ⟨α, β, hαβ⟩ : ∃ α β : Int, α * (r : Int) + β * s = 1 := by
    obtain ⟨x, y, hxy⟩ := exists_int_bezout_of_coprime hcop
    rcases Int.natAbs_eq s with hs | hs
    · exact ⟨x, y, by rw [hs]; exact hxy⟩
    · exact ⟨x, -y, by rw [hs, Int.neg_mul_neg]; exact hxy⟩
  have hprodInt : ((r : Int) - s) * ((r : Int) + s) = (d : Int) := by
    rw [hgm, hgp, ← Int.natCast_mul, hprodX]
  have hXGenDS : XGenDS r s = d := by
    have h : (XGenDS r s : Int) = (d : Int) := by
      rw [XGenS_cast_d r s hsr, ← int_dsq (r : Int) s]; exact hprodInt
    exact_mod_cast h
  have hslope : XGenNS r s α β = n := by
    apply XGenNS_eq_of_recovery r s α β n hsr hαβ
    · rw [hXGenDS]; exact hd2
    · rw [hXGenDS]; exact hnlt
    · exact hn1
    · rw [hXGenDS]; exact hgm
    · rw [hXGenDS]; exact hgp
    · rw [hXGenDS]; exact hprodX
  have hn' : (P.e12 : Int) = (XGenNS r s α β : Int) * (P.e11 : Int) := by rw [hslope]; exact he12
  have hd' : (P.e22 : Int) = (XGenDS r s : Int) * (P.e11 : Int) := by rw [hXGenDS]; exact he22
  obtain ⟨i, hi⟩ := xshape_cover_match P hXB r s α β hsr hαβ hn' hd'
  exact ⟨r, s, α, β, hsr, hαβ, i, hi⟩

/-- **★ THE EXHAUSTION, fully general** (no `m=e11`). Every σ-stable census
shape `P` is the central quotient of a signed rhombic X, a rectangular B,
its mirror, or the square B. (`isXB_exhaustion` is the `m=e11` instance,
where `centralQuotientTo … P.m = P`.) -/
theorem isXB_exhaustion_centralQuotient (P : Shape) (hXB : IsXB P) :
    (∃ (r i : Nat) (s α β : Int) (hrs : s.natAbs < r) (hαβ : α * (r : Int) + β * s = 1),
        P = centralQuotientTo (XShapeGenS P.e11 r i s α β hαβ hrs P.pos11) P.m P.posm P.dvd11)
    ∨ (∃ (r s i τ : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1)
          (hs : 0 < s) (hrs : s < r),
        P = centralQuotientTo (BShapeGen P.e11 r s i τ α β hαβ hs hrs P.pos11) P.m P.posm P.dvd11)
    ∨ (∃ (r s i τ : Nat) (α β : Int) (hαβ : α * (r : Int) + β * (s : Int) = 1)
          (hs : 0 < s) (hrs : s < r),
        P = centralQuotientTo (BShapeGenMirror P.e11 r s i τ α β hαβ hs hrs P.pos11) P.m P.posm P.dvd11)
    ∨ (∃ (τ i : Nat), P = centralQuotientTo (BShape P.e11 τ i P.pos11) P.m P.posm P.dvd11) := by
  have hc : 0 < P.e11 := P.pos11
  have he11I : (0 : Int) < (P.e11 : Int) := by exact_mod_cast hc
  obtain ⟨n, d, hne, hde, hdvd⟩ := isXB_slope_congruence P hXB
  have hn0 : 0 ≤ n := by
    rcases (by omega : n ≤ -1 ∨ 0 ≤ n) with h | h
    · exfalso
      have hle := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ (P.e11 : Int))
      rw [Int.neg_one_mul] at hle
      have h0 : (0 : Int) ≤ n * (P.e11 : Int) := by rw [← hne]; exact_mod_cast Nat.zero_le _
      omega
    · exact h
  have hd1 : 1 ≤ d := by
    rcases (by omega : d ≤ 0 ∨ 1 ≤ d) with h | h
    · exfalso
      have hle := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ (P.e11 : Int))
      rw [Int.zero_mul] at hle
      have h0 : (0 : Int) < d * (P.e11 : Int) := by
        rw [← hde]; have := P.pos22; exact_mod_cast this
      omega
    · exact h
  have hnd : n < d := by
    have h12 : (P.e12 : Int) < (P.e22 : Int) := by have := P.e12_lt; exact_mod_cast this
    rw [hne, hde] at h12
    rcases (by omega : n < d ∨ d ≤ n) with h | h
    · exact h
    · exfalso
      have := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ (P.e11 : Int))
      omega
  obtain ⟨N, hNI⟩ : ∃ N : Nat, (N : Int) = n := ⟨n.toNat, Int.toNat_of_nonneg hn0⟩
  obtain ⟨D, hDI⟩ : ∃ D : Nat, (D : Int) = d := ⟨d.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hND : N < D := by
    have h : (N : Int) < (D : Int) := by rw [hNI, hDI]; exact hnd
    exact_mod_cast h
  have hD1 : 1 ≤ D := by
    have h : (1 : Int) ≤ (D : Int) := by rw [hDI]; exact hd1
    exact_mod_cast h
  have he12N : (P.e12 : Int) = (N : Int) * (P.e11 : Int) := by rw [hNI]; exact hne
  have he22D : (P.e22 : Int) = (D : Int) * (P.e11 : Int) := by rw [hDI]; exact hde
  rcases (by omega : D = 1 ∨ 2 ≤ D) with hD1' | hD2
  · have hN0 : N = 0 := by omega
    letI : NeZero P.e11 := ⟨by omega⟩
    have hsr : (0 : Int).natAbs < 1 := by decide
    have hαβ : (1 : Int) * ((1 : Nat) : Int) + (0 : Int) * (0 : Int) = 1 := by decide
    have hXN : XGenNS 1 0 1 0 = 0 := by decide
    have hXD : XGenDS 1 0 = 1 := by decide
    have hn' : (P.e12 : Int) = (XGenNS 1 0 1 0 : Int) * (P.e11 : Int) := by rw [he12N, hN0, hXN]
    have hd' : (P.e22 : Int) = (XGenDS 1 0 : Int) * (P.e11 : Int) := by rw [he22D, hD1', hXD]
    obtain ⟨i, hi⟩ := xshape_cover_match P hXB 1 0 1 0 hsr hαβ hn' hd'
    exact Or.inl ⟨1, i, 0, 1, 0, hsr, hαβ, hi⟩
  · have hd2I : (2 : Int) ≤ d := by rw [← hDI]; exact_mod_cast hD2
    have he12Nat : P.e12 = N * P.e11 := by exact_mod_cast he12N
    have he22Nat : P.e22 = D * P.e11 := by exact_mod_cast he22D
    have hN1 : 1 ≤ N := by
      rcases (by omega : N = 0 ∨ 1 ≤ N) with h | h
      · exfalso
        have hn0' : n = 0 := by omega
        rw [hn0'] at hdvd
        have he : (0 : Int) * 0 - 1 = -(1 : Int) := by omega
        rw [he] at hdvd
        have hd1' : d ∣ (1 : Int) := (Int.dvd_neg).mp hdvd
        have := Int.le_of_dvd (by omega) hd1'; omega
      · exact h
    have hroot : D ∣ (N - 1) * (N + 1) := by
      have hI : (D : Int) ∣ ((N : Int) - 1) * ((N : Int) + 1) := by
        rw [hNI, hDI]
        have he : (n - 1) * (n + 1) = n * n - 1 := by
          have := int_dsq n 1; rwa [Int.mul_one] at this
        rw [he]; exact hdvd
      have hcast : (((N - 1) * (N + 1) : Nat) : Int) = ((N : Int) - 1) * ((N : Int) + 1) := by
        have : ((N - 1 : Nat) : Int) = (N : Int) - 1 := by omega
        have h2 : ((N + 1 : Nat) : Int) = (N : Int) + 1 := by omega
        rw [Int.natCast_mul, this, h2]
      have : (D : Int) ∣ (((N - 1) * (N + 1) : Nat) : Int) := by rw [hcast]; exact hI
      exact_mod_cast this
    rcases gcd_prod_dichotomy D N (by omega) hN1 hroot with hX | hB
    · obtain ⟨r, s, α, β, hrs, hαβ, i, hi⟩ :=
        isXB_X_slopematch_cover P hXB D N hD2 hN1 hND he12N he22D hroot hX
      exact Or.inl ⟨r, i, s, α, β, hrs, hαβ, hi⟩
    · obtain ⟨r, s, hcop, hs, hsr, hd2rs, hdisj⟩ := b_recovery_oriented D N (by omega) hN1 hB
      have hDe : (D : Int) = (BGenD r s : Int) := by rw [hd2rs]; rw [BGen_cast_d]; ac_rfl
      obtain ⟨α, β, hαβ⟩ := exists_int_bezout_of_coprime hcop
      rcases (by omega : s < r ∨ s = r) with hsr' | hseq
      · rcases hdisj with ⟨hd1', hd2'⟩ | ⟨hd1', hd2'⟩
        · have hbn : BGenN r s α β = N := by
            apply BGenN_eq_of_recovery r s α β N hs hsr' hcop hαβ
            · have hBD : BGenD r s = D := hd2rs.symm
              rw [hBD]; exact hND
            · exact hN1
            · exact hd1'
            · exact hd2'
          have hn' : (P.e12 : Int) = (BGenN r s α β : Int) * (P.e11 : Int) := by rw [he12N, hbn]
          have hd' : (P.e22 : Int) = (BGenD r s : Int) * (P.e11 : Int) := by rw [he22D, ← hDe]
          obtain ⟨i, τ, hi⟩ := bshape_cover_match P r s α β hαβ hs hsr' hn' hd'
          exact Or.inr (Or.inl ⟨r, s, i, τ, α, β, hαβ, hs, hsr', hi⟩)
        · have hbn : BGenNMirror r s α β = N := by
            apply BGenNMirror_eq_of_recovery r s α β N hs hsr' hcop hαβ
            · have hBD : BGenD r s = D := hd2rs.symm
              rw [hBD]; exact hND
            · exact hN1
            · exact hd1'
            · exact hd2'
          have hn' : (P.e12 : Int) = (BGenNMirror r s α β : Int) * (P.e11 : Int) := by rw [he12N, hbn]
          have hd' : (P.e22 : Int) = (BGenD r s : Int) * (P.e11 : Int) := by rw [he22D, ← hDe]
          obtain ⟨i, τ, hi⟩ := bshape_cover_match_mirror P r s α β hαβ hs hsr' hn' hd'
          exact Or.inr (Or.inr (Or.inl ⟨r, s, i, τ, α, β, hαβ, hs, hsr', hi⟩))
      · have hr1 : r = 1 := by
          have hg : Nat.gcd r r = 1 := by have h := hcop; rw [hseq] at h; exact h
          rwa [Nat.gcd_self] at hg
        have hs1 : s = 1 := by rw [hseq]; exact hr1
        have hD2eq : D = 2 := by have h := hd2rs; rw [hr1, hs1] at h; omega
        have hN1eq : N = 1 := by omega
        have he12' : P.e12 = P.e11 := by rw [he12Nat, hN1eq, Nat.one_mul]
        have he22' : P.e22 = 2 * P.e11 := by rw [he22Nat, hD2eq]
        obtain ⟨τ, i, hi⟩ := bshape_cover_square P hc he12' he22'
        exact Or.inr (Or.inr (Or.inr ⟨τ, i, hi⟩))

/-- **★ The σ-stable classification headline.** Every σ-stable census shape
with `m = 3` or `m ≥ 5` is arc-transitive when untwisted and half-arc-
transitive when twisted. (Abstract `IsXB` trichotomy + `subholo_of_m`; no
family identification needed — the exhaustion gives the explicit form,
this gives the transitivity for free.) -/
theorem isXB_classify (P : Shape) (hXB : IsXB P) (hm : P.m = 3 ∨ 5 ≤ P.m) :
    (NoTwist P → ArcTransitive P) ∧ (¬ NoTwist P → HalfTransitiveBlack P) := by
  have h3 : 3 ≤ P.m := by rcases hm with h | h <;> omega
  refine ⟨fun hnt => arcTransitive_of_isXB_noTwist h3 hXB hnt, fun hnt => ?_⟩
  have hsub := subholo_of_m P hm
  have hmove : IotaMovesN P := fun hst => hnt ((noTwist_iff_iotaStable P).mpr hst)
  exact halfTransitive_of_isXB_twist h3 hsub hXB hmove

end QC

end Census
