/-
# Extraspecial.N3LinearFinish — root-direction obstruction `(pos, AAxis i) ↛ (neg, AAxis j)` at `n = 3` (packet N3-6c)

Self-contained.  No Mathlib (core Lean 4 only, no `Fintype`, no `native_decide`).

Clean mirror of the `n ≥ 5` template `rootDirMap_Apos_ne_Aneg`
(`Extraspecial.LinearFinish`), specialized to `n = 3`, cert-free and with no
`5 ≤ n` hypothesis.  The 7-step proof is copied verbatim with the standard
`_n3` swaps:

  * `qSign_preservation_cases hn φ hroot` → `qSign_preservation_cases_n3 φ hroot`
    (`N3QHolonomy`);
  * `epsilon_preservation_cases hn φ hroot` → `epsilon_preservation_cases_n3 φ hroot`
    (`N3EpsilonHolonomy`);
  * `rootDirMap (toTorusAut hn φ) (toTorusAut_rooted hn hroot) hn` →
    `rootDirMap_n3 (toTorusAut_n3 φ) (toTorusAut_rooted_n3 hroot)`;
  * `Z_ne_invX_Z (… : 3 ≤ n)` → `Z_ne_invX_Z (by omega : 3 ≤ 3)`;
  * `hn` dropped throughout.

The n-general helpers `qSign_eq_one_cases`, `epsilon_AAxis_AAxis`, the
`qSign`/`epsilon` simp tables, and `signVal` (in the `show … = …; rw […]; rfl`
ε-def unfolds) are reused without a swap.

  * `rootDirMap_Apos_ne_Aneg_n3` — under a rooted `BlackAut k 3`,
    `rootDirMap_n3 … (pos, AAxis i) ≠ (neg, AAxis j)` for any `i, j`.

Outline (see proof body for full step-by-step):

  1. Assume `σ (pos, AAxis i) = (neg, AAxis j)` for contradiction.
  2. Use `qSign_preservation_cases_n3`: in the q-preserve branch,
     `qSign (σ (pos, AAxis i)) = 1`, but the assumption forces
     `qSign (neg, AAxis j) = -1`.  So we are in the q-flip branch, with
     `φ Z = invX Z`.
  3. Use `epsilon_preservation_cases_n3`: in the ε-preserve branch, `φ Z = Z`.
     Combined with step 2 and `Z_ne_invX_Z`, contradiction.  So we are in
     the ε-flip branch.
  4. Let `c := (pos, CAxis i)`.  From q-flip at `c`,
     `qSign (σ c) = -qSign c = 1`.
  5. From ε-flip at `((pos, AAxis i), c)`:
     `ε (σ (pos, AAxis i)) (σ c) = -ε (pos, AAxis i) (pos, CAxis i) = -1`.
     Substituting `σ (pos, AAxis i) = (neg, AAxis j)`:
     `ε ((neg, AAxis j)) (σ c) = -1`.
  6. The `qSign (σ c) = 1` constraint narrows `σ c` to
     `(pos, AAxis _)` or `(neg, CAxis _)`.
  7. In each subcase, `ε ((neg, AAxis j)) (σ c) ∈ {0, 1}`, contradicting -1.
-/

import Extraspecial.N3EpsilonHolonomy

namespace Extraspecial

/-! ### Helper: `qSign (σ c) = 1` constrains `σ c` to two kinds.

`qSign_eq_one_cases` in `Extraspecial.LinearFinish` is `private`, hence not
importable here.  This is a verbatim local copy (n-general, no `_n3`
dependency, no change to the n≥5 original). -/

/-- `qSign d = 1` forces `d` to be either `(pos, AAxis _)` or `(neg, CAxis _)`.
Direct 4-case split on the signed axis. -/
private theorem qSign_eq_one_cases_n3 {k : Nat} (d : SignedAxis k) (h : qSign d = 1) :
    (∃ l : Fin k, d = (Sign.pos, Axis.AAxis l)) ∨
    (∃ l : Fin k, d = (Sign.neg, Axis.CAxis l)) := by
  rcases d with ⟨sd, axd⟩
  cases sd with
  | pos =>
    cases axd with
    | AAxis l => exact Or.inl ⟨l, rfl⟩
    | CAxis l =>
      -- qSign (pos, CAxis l) = -1; contradiction.
      exfalso
      have : qSign ((Sign.pos, Axis.CAxis l) : SignedAxis k) = -1 := rfl
      rw [this] at h; exact absurd h (by decide)
  | neg =>
    cases axd with
    | AAxis l =>
      -- qSign (neg, AAxis l) = -1; contradiction.
      exfalso
      have : qSign ((Sign.neg, Axis.AAxis l) : SignedAxis k) = -1 := rfl
      rw [this] at h; exact absurd h (by decide)
    | CAxis l => exact Or.inr ⟨l, rfl⟩

/-! ### The target theorem -/

/-- **Packet N3-6c: linear-algebra obstruction `(pos, AAxis i) ↛ (neg, AAxis j)` at `n = 3`.**

Under a rooted `BlackAut k 3`, the root-direction map cannot send a positive
`A`-axis to a negative `A`-axis.  Cert-free; no `5 ≤ n`.

Proof: 7-step contradiction (clean mirror of `rootDirMap_Apos_ne_Aneg`).
Suppose `σ (pos, AAxis i) = (neg, AAxis j)`.

  * `qSign_preservation_cases_n3` forces the *q-flip* disjunct: in the
    q-preserve branch, `qSign (σ (pos, AAxis i)) = qSign (pos, AAxis i) = 1`,
    but the assumption forces `qSign (neg, AAxis j) = -1`, contradiction.

  * `epsilon_preservation_cases_n3` then forces the *ε-flip* disjunct: q-flip
    already supplies `φ Z = invX Z`, ruling out the ε-preserve branch (which
    requires `φ Z = Z`) via `Z_ne_invX_Z`.

  * With both flip branches in hand, set `c := (pos, CAxis i)`.  The q-flip
    gives `qSign (σ c) = 1`, narrowing `σ c` to `(pos, AAxis _)` or
    `(neg, CAxis _)`.  The ε-flip applied to `((pos, AAxis i), c)` together
    with the substitution `σ (pos, AAxis i) = (neg, AAxis j)` gives
    `ε ((neg, AAxis j)) (σ c) = -1`.

  * In each surviving subcase, `ε ((neg, AAxis j)) (σ c) ∈ {0, 1}` by the
    `epsilon` tables, contradicting `-1`. -/
theorem rootDirMap_Apos_ne_Aneg_n3
    {k : Nat} [NeZero k]
    (φ : BlackAut k 3) (hroot : IsRooted φ)
    (i j : Fin k) :
    rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
      (BlackAut.toTorusAut_rooted_n3 hroot)
      (Sign.pos, Axis.AAxis i)
      ≠ (Sign.neg, Axis.AAxis j) := by
  -- Abbreviate the root-direction map.
  intro hA
  -- σ-abbrev:  σ d := rootDirMap_n3 (toTorusAut_n3 φ) ... d.
  let σ : SignedAxis k → SignedAxis k :=
    fun d => rootDirMap_n3 (BlackAut.toTorusAut_n3 φ)
      (BlackAut.toTorusAut_rooted_n3 hroot) d
  -- Step 1.  qSign_preservation_cases_n3 — pick the q-flip branch.
  have hQ_or := qSign_preservation_cases_n3 φ hroot
  -- The q-preserve branch contradicts hA: qSign (σ (pos, AAxis i)) = 1, but
  -- σ (pos, AAxis i) = (neg, AAxis j) has qSign = -1.
  have hQflip :
      φ.toFun (Z k 3) = invX k 3 (Z k 3) ∧
      ∀ d, qSign (σ d) = - qSign d := by
    -- hA in σ-form (definitional unfold of σ).
    have hAσ : σ ((Sign.pos, Axis.AAxis i) : SignedAxis k) =
        ((Sign.neg, Axis.AAxis j) : SignedAxis k) := hA
    rcases hQ_or with ⟨_, hpres⟩ | hflip
    · -- q-preserve branch: contradiction.
      exfalso
      have h1 : qSign (σ ((Sign.pos, Axis.AAxis i) : SignedAxis k)) =
          qSign ((Sign.pos, Axis.AAxis i) : SignedAxis k) := hpres _
      -- σ (pos, AAxis i) = (neg, AAxis j); rewrite.
      rw [hAσ] at h1
      -- LHS = qSign (neg, AAxis j) = -1.
      have hL : qSign ((Sign.neg, Axis.AAxis j) : SignedAxis k) = -1 := rfl
      -- RHS = qSign (pos, AAxis i) = 1.
      have hR : qSign ((Sign.pos, Axis.AAxis i) : SignedAxis k) = 1 := rfl
      rw [hL, hR] at h1
      exact absurd h1 (by decide)
    · exact hflip
  obtain ⟨hφZ_inv, hQ⟩ := hQflip
  -- Step 2.  epsilon_preservation_cases_n3 — pick the ε-flip branch.
  have hE_or := epsilon_preservation_cases_n3 φ hroot
  have hEflip :
      φ.toFun (Z k 3) = invX k 3 (Z k 3) ∧
      ∀ d e, epsilon (σ d) (σ e) = - epsilon d e := by
    rcases hE_or with ⟨hφZ_eq_Z, _⟩ | hflip
    · -- ε-preserve branch: φ Z = Z, but step 1 gave φ Z = invX Z.  Contradiction.
      exfalso
      -- Z = φ Z = invX Z.
      have hZeq : Z k 3 = invX k 3 (Z k 3) := hφZ_eq_Z.symm.trans hφZ_inv
      exact (Z_ne_invX_Z (by omega : 3 ≤ 3)) hZeq
    · exact hflip
  obtain ⟨_, hE⟩ := hEflip
  -- Step 3.  Define c := (pos, CAxis i).
  let c : SignedAxis k := (Sign.pos, Axis.CAxis i)
  -- Step 4.  qSign (σ c) = 1, by q-flip.
  have hqσc : qSign (σ c) = 1 := by
    have := hQ c
    -- qSign (σ c) = -qSign c = -(-1) = 1.
    show qSign (σ c) = 1
    rw [this]
    -- Goal: -qSign c = 1.  c = (pos, CAxis i), so qSign c = -1.
    show -qSign ((Sign.pos, Axis.CAxis i) : SignedAxis k) = 1
    rfl
  -- Step 5.  ε ((neg, AAxis j)) (σ c) = -1, by ε-flip applied to ((pos, AAxis i), c)
  --         and substituting σ (pos, AAxis i) = (neg, AAxis j).
  have hε_at_aj_σc : epsilon ((Sign.neg, Axis.AAxis j) : SignedAxis k) (σ c) = -1 := by
    have hflip := hE ((Sign.pos, Axis.AAxis i) : SignedAxis k) c
    -- hflip : ε (σ (pos, AAxis i)) (σ c) = -ε (pos, AAxis i) c.
    -- Express σ in hA's form (definitional).
    have hAσ : σ ((Sign.pos, Axis.AAxis i) : SignedAxis k) =
        ((Sign.neg, Axis.AAxis j) : SignedAxis k) := hA
    -- ε (pos, AAxis i) (pos, CAxis i) = if i = i then signVal pos * signVal pos else 0 = 1.
    have hε_src : epsilon ((Sign.pos, Axis.AAxis i) : SignedAxis k)
        ((Sign.pos, Axis.CAxis i) : SignedAxis k) = 1 := by
      show (if i = i then signVal Sign.pos * signVal Sign.pos else 0) = 1
      rw [if_pos rfl]; rfl
    -- Substitute σ (pos, AAxis i) = (neg, AAxis j) via hAσ.
    rw [hAσ, hε_src] at hflip
    -- hflip : ε (neg, AAxis j) (σ c) = -1.
    exact hflip
  -- Step 6.  Case-split on σ c, narrowed by hqσc to two kinds.
  rcases qSign_eq_one_cases_n3 (σ c) hqσc with ⟨l, hσc⟩ | ⟨l, hσc⟩
  · -- σ c = (pos, AAxis l): ε (neg, AAxis j) (pos, AAxis l) = 0 ≠ -1.
    rw [hσc] at hε_at_aj_σc
    -- ε ((neg, AAxis j) : SignedAxis k) ((pos, AAxis l) : SignedAxis k) = 0 (epsilon_AAxis_AAxis).
    have : epsilon ((Sign.neg, Axis.AAxis j) : SignedAxis k)
        ((Sign.pos, Axis.AAxis l) : SignedAxis k) = 0 :=
      epsilon_AAxis_AAxis Sign.neg Sign.pos j l
    rw [this] at hε_at_aj_σc
    exact absurd hε_at_aj_σc (by decide)
  · -- σ c = (neg, CAxis l): ε (neg, AAxis j) (neg, CAxis l) ∈ {0, 1} ≠ -1.
    rw [hσc] at hε_at_aj_σc
    -- ε ((neg, AAxis j)) ((neg, CAxis l)) = if j = l then signVal neg * signVal neg else 0
    --                                     = if j = l then (-1)(-1) = 1 else 0.
    by_cases hjl : j = l
    · -- ε = 1 ≠ -1.
      have h1 : epsilon ((Sign.neg, Axis.AAxis j) : SignedAxis k)
          ((Sign.neg, Axis.CAxis l) : SignedAxis k) = 1 := by
        show (if j = l then signVal Sign.neg * signVal Sign.neg else 0) = 1
        rw [if_pos hjl]; rfl
      rw [h1] at hε_at_aj_σc
      exact absurd hε_at_aj_σc (by decide)
    · -- ε = 0 ≠ -1.
      have h0 : epsilon ((Sign.neg, Axis.AAxis j) : SignedAxis k)
          ((Sign.neg, Axis.CAxis l) : SignedAxis k) = 0 := by
        show (if j = l then signVal Sign.neg * signVal Sign.neg else 0) = 0
        rw [if_neg hjl]
      rw [h0] at hε_at_aj_σc
      exact absurd hε_at_aj_σc (by decide)

end Extraspecial
