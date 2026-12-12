/-
# Extraspecial.N3Fiber — central-fibre preservation at `n = 3` (cert-free `red3` gate)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

This packet (N3-4a) is the `n = 3` analogue of `RedFiber.BlackAut.preserves_redReach`
/ `preserves_same_proj`, with the `5 ≤ n` `redPred` gate replaced by the cert-free
`red3` characterisation from `N3Red`/`N3Straight`.  There is **no** `5 ≤ n`
hypothesis.

The central-fibre relation `redReach k 3 p q := ∃ r, q = p * zPow k 3 r`
(reused verbatim from `RedFiber`) is preserved by black-graph automorphisms
`BlackAut k 3` by induction on the `zPow` exponent: the single step
`red3 (p · zPow r) ((p · zPow r) · Z)` holds by `red3_of_Z`, transports through
`φ` by `BlackAut.maps_red3_iff`, and `red3_iff_z` then forces the image to be
`φ(…)·Z` or `φ(…)·Z⁻¹` — exactly the disjunction `mul_Z_or_invZ_is_zPow`
consumes.  Composing with `redReach_iff_same_proj` gives same-projection
preservation (`BlackAut.preserves_same_proj_n3`).
-/

import Extraspecial.N3Red
import Extraspecial.RedFiber

namespace Extraspecial

/-! ### BlackAut preserves `redReach` at `n = 3` (cert-free) -/

/-- **BlackAut preserves `redReach` at `n = 3`** (cert-free; no `5 ≤ n`).  Induct
on the `zPow` exponent, exactly as `RedFiber.BlackAut.preserves_redReach`, but
driving the single step through the `red3` characterisation instead of `redPred`:
`red3 (p · zPow r) ((p · zPow r) · Z)` holds by `red3_of_Z`, lifts through `φ` by
`BlackAut.maps_red3_iff`, and `red3_iff_z` returns the disjunction that
`mul_Z_or_invZ_is_zPow` turns into a `zPow` witness. -/
theorem BlackAut.preserves_redReach_n3 {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (p q : X k 3) (h : redReach k 3 p q) :
    redReach k 3 (φ.toFun p) (φ.toFun q) := by
  obtain ⟨r, rfl⟩ := h
  induction r with
  | zero =>
    -- q = p * zPow 0 = p * 1 = p.
    refine ⟨0, ?_⟩
    -- φ (p * zPow 0) = φ p = φ p * zPow 0.
    rw [zPow_zero, mul_one_X]
    rw [show (1 : X k 3) = zPow k 3 0 from (zPow_zero k 3).symm]
    rw [zPow_zero, mul_one_X]
  | succ r ih =>
    -- IH: redReach (φ p) (φ (p * zPow r)), i.e., φ (p * zPow r) = φ p * zPow r'.
    obtain ⟨r', hr'⟩ := ih
    -- Step: `red3 (p * zPow r) ((p * zPow r) * Z)` by `red3_of_Z`.
    have hrp : red3 (p * zPow k 3 r) ((p * zPow k 3 r) * Z k 3) :=
      red3_of_Z (p * zPow k 3 r)
    -- BlackAut preserves red3.
    have hrp' : red3 (φ.toFun (p * zPow k 3 r)) (φ.toFun ((p * zPow k 3 r) * Z k 3)) :=
      (φ.maps_red3_iff (p * zPow k 3 r) ((p * zPow k 3 r) * Z k 3)).mp hrp
    -- By red3_iff_z at the φ side, φ ((p * zPow r) * Z) is one of two forms.
    have hcases : φ.toFun ((p * zPow k 3 r) * Z k 3) = φ.toFun (p * zPow k 3 r) * Z k 3
                 ∨ φ.toFun ((p * zPow k 3 r) * Z k 3)
                    = φ.toFun (p * zPow k 3 r) * invX k 3 (Z k 3) :=
      (red3_iff_z _ _).mp hrp'
    -- Both cases give a zPow witness.
    obtain ⟨s, hs⟩ := mul_Z_or_invZ_is_zPow k 3
      (φ.toFun (p * zPow k 3 r)) (φ.toFun ((p * zPow k 3 r) * Z k 3)) hcases
    -- Rewrite φ(p * zPow r) using IH.
    rw [hr'] at hs
    -- hs : φ((p * zPow r) * Z) = (φ p * zPow r') * zPow s.
    -- Re-associate the RHS to `φ p * (zPow r' * zPow s)` and combine via zPow_add.
    have hs' : φ.toFun ((p * zPow k 3 r) * Z k 3) = φ.toFun p * zPow k 3 (r' + s) := by
      rw [hs, mul_assoc_X, zPow_add]
    -- And `(p * zPow r) * Z = p * zPow (r + 1)`.
    have hpsucc : (p * zPow k 3 r) * Z k 3 = p * zPow k 3 (r + 1) := by
      rw [zPow_succ, mul_assoc_X]
    rw [hpsucc] at hs'
    exact ⟨r' + s, hs'⟩

/-! ### BlackAut preserves the same-projection equivalence at `n = 3` -/

/-- **BlackAut preserves the same-projection equivalence at `n = 3`** (cert-free;
no `5 ≤ n`).  Bridge `redReach_iff_same_proj` in both directions and apply
`preserves_redReach_n3`. -/
theorem BlackAut.preserves_same_proj_n3 {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (p q : X k 3) (h : projT p = projT q) :
    projT (φ.toFun p) = projT (φ.toFun q) := by
  have hredReach : redReach k 3 p q := (redReach_iff_same_proj k 3 p q).mpr h
  have hredReach' : redReach k 3 (φ.toFun p) (φ.toFun q) :=
    φ.preserves_redReach_n3 p q hredReach
  exact (redReach_iff_same_proj k 3 (φ.toFun p) (φ.toFun q)).mp hredReach'

end Extraspecial
