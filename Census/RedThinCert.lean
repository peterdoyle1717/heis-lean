/-
# Census.RedThinCert — reference sink certificates for thin shapes

Implements the G1-APPROVED P4b design (consult `20260611-p4b-thin-g1-*`,
items II.4): for each of the six nontrivial thin kernel classes at
5 ≤ m ≤ 8, a finite list of REFERENCE shapes and ONE folded
`native_decide` certificate asserting that the root distance-4 sink
set of every reference is exactly `{zC, invC zC}`.  The classes (per
the audited classification):

  DT     (m, 0,   m, m, t1, t2)   — double-thin, 174 shapes
  TC     (2m, 0,  m, m, 0,  t2)   — thin-c, 26 shapes
  TA0    (m, 0,  2m, m, t1, 0)    — thin-a, e12 = 0, 26 shapes
  TAm2m  (m, m,  2m, m, t1, t2)   — e12 = m = e22 − m, 174 shapes
  TAmBig (m, m,  3m, m, t1, 0)    — e12 = m, e22 ≥ 3m, 26 shapes
  TAd    (m, 2m, 3m, m, t1, t2)   — e12 = e22 − m ∉ {0,m}, 174 shapes

`sinkCheck` enumerates length-≤4 word endpoints, so the cost per
reference is independent of the quotient size.  The consuming
two-quotient transfer lives in Census/Red5.lean.
-/

import Census.Words

namespace Census

open Heisenberg

namespace QC

/-- Local copy of the order-insensitive set equality (as in
Census/RedInfCert.lean, which this file deliberately does not
import — the cert families are independent). -/
def sameSetT [BEq α] (xs ys : List α) : Bool :=
  let xs' := xs.eraseDups
  let ys' := ys.eraseDups
  (xs'.length == ys'.length)
    && xs'.all (ys'.contains ·)
    && ys'.all (xs'.contains ·)

/-- The root sink check on a census shape: the distance-4 sinks among
length-≤4 word endpoints are exactly the central pair. -/
def sinkCheck (P : Shape) : Bool :=
  sameSetT
    (((qEndpointsUpTo P 4).eraseDups.filter fun q => qRootRedPred P q))
    [zC P, invC (zC P)]

/-! ### Shape constructors for the six families

`i : Fin 4` indexes `m = i + 5 ∈ {5,6,7,8}`; twists run over `Fin m`. -/

def mkDT (i : Fin 4) (t1 t2 : Fin (i.val + 5)) : Shape :=
  ⟨i.val + 5, 0, i.val + 5, i.val + 5, t1.val, t2.val,
   by omega, by omega, by omega, by omega, t1.isLt, t2.isLt,
   Nat.dvd_refl _, Nat.dvd_zero _, Nat.dvd_refl _⟩

def mkTC (i : Fin 4) (t2 : Fin (i.val + 5)) : Shape :=
  ⟨2 * (i.val + 5), 0, i.val + 5, i.val + 5, 0, t2.val,
   by omega, by omega, by omega, by omega, by omega, t2.isLt,
   ⟨2, by omega⟩, Nat.dvd_zero _, Nat.dvd_refl _⟩

def mkTA0 (i : Fin 4) (t1 : Fin (i.val + 5)) : Shape :=
  ⟨i.val + 5, 0, 2 * (i.val + 5), i.val + 5, t1.val, 0,
   by omega, by omega, by omega, by omega, t1.isLt, by omega,
   Nat.dvd_refl _, Nat.dvd_zero _, ⟨2, by omega⟩⟩

def mkTAm2m (i : Fin 4) (t1 t2 : Fin (i.val + 5)) : Shape :=
  ⟨i.val + 5, i.val + 5, 2 * (i.val + 5), i.val + 5, t1.val, t2.val,
   by omega, by omega, by omega, by omega, t1.isLt, t2.isLt,
   Nat.dvd_refl _, Nat.dvd_refl _, ⟨2, by omega⟩⟩

def mkTAmBig (i : Fin 4) (t1 : Fin (i.val + 5)) : Shape :=
  ⟨i.val + 5, i.val + 5, 3 * (i.val + 5), i.val + 5, t1.val, 0,
   by omega, by omega, by omega, by omega, t1.isLt, by omega,
   Nat.dvd_refl _, Nat.dvd_refl _, ⟨3, by omega⟩⟩

def mkTAd (i : Fin 4) (t1 t2 : Fin (i.val + 5)) : Shape :=
  ⟨i.val + 5, 2 * (i.val + 5), 3 * (i.val + 5), i.val + 5, t1.val, t2.val,
   by omega, by omega, by omega, by omega, t1.isLt, t2.isLt,
   Nat.dvd_refl _, ⟨2, by omega⟩, ⟨3, by omega⟩⟩

/-! ### Family lists -/

def DTrefs : List Shape :=
  (List.finRange 4).flatMap fun i =>
    (List.finRange (i.val + 5)).flatMap fun t1 =>
      (List.finRange (i.val + 5)).map fun t2 => mkDT i t1 t2

def TCrefs : List Shape :=
  (List.finRange 4).flatMap fun i =>
    (List.finRange (i.val + 5)).map fun t2 => mkTC i t2

def TA0refs : List Shape :=
  (List.finRange 4).flatMap fun i =>
    (List.finRange (i.val + 5)).map fun t1 => mkTA0 i t1

def TAm2mrefs : List Shape :=
  (List.finRange 4).flatMap fun i =>
    (List.finRange (i.val + 5)).flatMap fun t1 =>
      (List.finRange (i.val + 5)).map fun t2 => mkTAm2m i t1 t2

def TAmBigrefs : List Shape :=
  (List.finRange 4).flatMap fun i =>
    (List.finRange (i.val + 5)).map fun t1 => mkTAmBig i t1

def TAdrefs : List Shape :=
  (List.finRange 4).flatMap fun i =>
    (List.finRange (i.val + 5)).flatMap fun t1 =>
      (List.finRange (i.val + 5)).map fun t2 => mkTAd i t1 t2

/-! ### The six folded certificates -/

theorem DT_cert : DTrefs.all sinkCheck = true := by native_decide
theorem TC_cert : TCrefs.all sinkCheck = true := by native_decide
theorem TA0_cert : TA0refs.all sinkCheck = true := by native_decide
theorem TAm2m_cert : TAm2mrefs.all sinkCheck = true := by native_decide
theorem TAmBig_cert : TAmBigrefs.all sinkCheck = true := by native_decide
theorem TAd_cert : TAdrefs.all sinkCheck = true := by native_decide

/-! ### Membership extraction -/

theorem mem_DTrefs (i : Fin 4) (t1 t2 : Fin (i.val + 5)) :
    mkDT i t1 t2 ∈ DTrefs :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨t1, List.mem_finRange t1,
      List.mem_map.mpr ⟨t2, List.mem_finRange t2, rfl⟩⟩⟩

theorem mem_TCrefs (i : Fin 4) (t2 : Fin (i.val + 5)) :
    mkTC i t2 ∈ TCrefs :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨t2, List.mem_finRange t2, rfl⟩⟩

theorem mem_TA0refs (i : Fin 4) (t1 : Fin (i.val + 5)) :
    mkTA0 i t1 ∈ TA0refs :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨t1, List.mem_finRange t1, rfl⟩⟩

theorem mem_TAm2mrefs (i : Fin 4) (t1 t2 : Fin (i.val + 5)) :
    mkTAm2m i t1 t2 ∈ TAm2mrefs :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨t1, List.mem_finRange t1,
      List.mem_map.mpr ⟨t2, List.mem_finRange t2, rfl⟩⟩⟩

theorem mem_TAmBigrefs (i : Fin 4) (t1 : Fin (i.val + 5)) :
    mkTAmBig i t1 ∈ TAmBigrefs :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨t1, List.mem_finRange t1, rfl⟩⟩

theorem mem_TAdrefs (i : Fin 4) (t1 t2 : Fin (i.val + 5)) :
    mkTAd i t1 t2 ∈ TAdrefs :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨t1, List.mem_finRange t1,
      List.mem_map.mpr ⟨t2, List.mem_finRange t2, rfl⟩⟩⟩

/-! ### sinkCheck on each constructed reference -/

theorem sinkCheck_DT (i : Fin 4) (t1 t2 : Fin (i.val + 5)) :
    sinkCheck (mkDT i t1 t2) = true := by
  have h := DT_cert
  rw [List.all_eq_true] at h
  exact h _ (mem_DTrefs i t1 t2)

theorem sinkCheck_TC (i : Fin 4) (t2 : Fin (i.val + 5)) :
    sinkCheck (mkTC i t2) = true := by
  have h := TC_cert
  rw [List.all_eq_true] at h
  exact h _ (mem_TCrefs i t2)

theorem sinkCheck_TA0 (i : Fin 4) (t1 : Fin (i.val + 5)) :
    sinkCheck (mkTA0 i t1) = true := by
  have h := TA0_cert
  rw [List.all_eq_true] at h
  exact h _ (mem_TA0refs i t1)

theorem sinkCheck_TAm2m (i : Fin 4) (t1 t2 : Fin (i.val + 5)) :
    sinkCheck (mkTAm2m i t1 t2) = true := by
  have h := TAm2m_cert
  rw [List.all_eq_true] at h
  exact h _ (mem_TAm2mrefs i t1 t2)

theorem sinkCheck_TAmBig (i : Fin 4) (t1 : Fin (i.val + 5)) :
    sinkCheck (mkTAmBig i t1) = true := by
  have h := TAmBig_cert
  rw [List.all_eq_true] at h
  exact h _ (mem_TAmBigrefs i t1)

theorem sinkCheck_TAd (i : Fin 4) (t1 t2 : Fin (i.val + 5)) :
    sinkCheck (mkTAd i t1 t2) = true := by
  have h := TAd_cert
  rw [List.all_eq_true] at h
  exact h _ (mem_TAdrefs i t1 t2)

end QC

end Census
