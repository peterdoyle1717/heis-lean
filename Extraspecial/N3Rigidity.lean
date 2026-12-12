/-
# Extraspecial.N3Rigidity — n = 3 origin-geometry injectivity (packet N3-5a)

Self-contained.  No Mathlib (core Lean 4 only).  No `native_decide`, no
`maxHeartbeats` override.  Kernel `decide` on `Fin 3` is used only via the
already-imported `N3Red` lemmas.

This packet ports the three `n ≥ 5` origin-geometry injectivity lemmas of
`Reconstruct` / `TorusRigidity` down to `n = 3`, *cert-free*: there is no
`5 ≤ n` hypothesis.  The `n = 3` torus already separates single steps because
the four per-block displacements `±1` on each `a`/`c` coordinate are pairwise
distinct (`1 ≠ negFin 3 = 2 ≠ 0`); this is packaged in `N3Red`'s
`evalStep_proj_inj_n3` and `fin3_add_left_cancel`, which we reuse instead of
redoing the 16-case torus separation.

  * `signedAxisPoint_inj_n3` — `signedAxisPoint (n := 3)` is injective.  Proved
    by the SHORT route: rewrite each side through
    `projT_evalStep_eq_signedAxisPoint (signedAxisStep ·)` (using the round-trip
    `toSignedAxis (signedAxisStep d) = d`), then apply `evalStep_proj_inj_n3`
    and the injectivity of `signedAxisStep`.

  * `torusStep_injective_step_at_n3` — at a fixed `n = 3` torus point `v`,
    distinct steps land at distinct points.  Mirrors `Reconstruct`'s
    `torusStep_injective_step_at`, cancelling `v` with `fin3_add_left_cancel`
    and finishing with `evalStep_proj_inj_n3`.

  * `black_neighbor_eq_of_proj_n3` — single-step projection pinning at `n = 3`.
    Mirrors `Reconstruct`'s `black_neighbor_eq_of_proj` with the `n = 3`
    injectivity lemma in place of the `n ≥ 5` one.

The `n ≥ 5` originals are untouched; this file only adds the `_n3` variants.
-/

import Extraspecial.N3TorusMap

namespace Extraspecial

/-! ### Round-trip and injectivity of `signedAxisStep` -/

/-- `toSignedAxis` is a left inverse of `signedAxisStep` (the other direction of
the bijection from `signedAxisStep_toSignedAxis`).  Definitional case split. -/
theorem toSignedAxis_signedAxisStep {k : Nat} (d : SignedAxis k) :
    toSignedAxis (signedAxisStep d) = d := by
  rcases d with ⟨s, ax⟩
  cases s <;> cases ax <;> rfl

/-- `signedAxisStep` is injective (via the left inverse `toSignedAxis`). -/
theorem signedAxisStep_inj {k : Nat} :
    Function.Injective (signedAxisStep (k := k)) := by
  intro d e h
  have h' : toSignedAxis (signedAxisStep d) = toSignedAxis (signedAxisStep e) :=
    congrArg toSignedAxis h
  rw [toSignedAxis_signedAxisStep, toSignedAxis_signedAxisStep] at h'
  exact h'

/-! ### TARGET 1 — `signedAxisPoint` injectivity at `n = 3` -/

/-- **`signedAxisPoint` injectivity at `n = 3`** (cert-free).  The map
`signedAxisPoint (n := 3) : SignedAxis k → Torus k 3` is injective.

Short route: for any `d`, `signedAxisPoint d = signedAxisPoint (toSignedAxis
(signedAxisStep d)) = projT (evalStep (signedAxisStep d))` via
`projT_evalStep_eq_signedAxisPoint` and the round-trip.  So an equality of
`signedAxisPoint`s becomes an equality of `projT (evalStep (signedAxisStep ·))`,
which `evalStep_proj_inj_n3` turns into `signedAxisStep d = signedAxisStep e`,
and then `signedAxisStep_inj` gives `d = e`. -/
theorem signedAxisPoint_inj_n3 {k : Nat} [NeZero k] :
    Function.Injective (signedAxisPoint (k := k) (n := 3)) := by
  intro d e hde
  -- Rewrite each side as `projT (evalStep (signedAxisStep ·))`.
  have hd : (signedAxisPoint d : Torus k 3)
      = projT (evalStep (signedAxisStep d) : X k 3) := by
    rw [projT_evalStep_eq_signedAxisPoint (signedAxisStep d),
        toSignedAxis_signedAxisStep]
  have he : (signedAxisPoint e : Torus k 3)
      = projT (evalStep (signedAxisStep e) : X k 3) := by
    rw [projT_evalStep_eq_signedAxisPoint (signedAxisStep e),
        toSignedAxis_signedAxisStep]
  -- `hde` becomes a `projT (evalStep …) = projT (evalStep …)` equation.
  rw [hd, he] at hde
  -- Single-step torus injectivity forces the `Step`s equal.
  have hstep : signedAxisStep d = signedAxisStep e :=
    evalStep_proj_inj_n3 (signedAxisStep d) (signedAxisStep e) hde
  -- `signedAxisStep` is injective.
  exact signedAxisStep_inj hstep

/-! ### TARGET 2 — single-step injectivity at a fixed `n = 3` torus point -/

/-- **Step-at-`v` injectivity at `n = 3`** (cert-free).  At a fixed torus point
`v : Torus k 3`, the map `s ↦ torusStep s v` is injective.

Mirrors `Reconstruct`'s `torusStep_injective_step_at`: cancel `v` pointwise on
both the `.a` and `.c` coordinates (here with the `n = 3` left-cancellation fact
`fin3_add_left_cancel`), repackage as `projT (evalStep s) = projT (evalStep t)`,
and finish with `evalStep_proj_inj_n3`. -/
theorem torusStep_injective_step_at_n3 {k : Nat} [NeZero k] (v : Torus k 3) :
    Function.Injective (fun s : Step k => torusStep s v) := by
  intro s t h
  -- Extract the per-coordinate `.a` / `.c` equations.
  have ha_eq : ∀ j, v.1 j + (evalStep s : X k 3).a j = v.1 j + (evalStep t : X k 3).a j := by
    intro j
    exact congrFun (congrArg Prod.fst h) j
  have hc_eq : ∀ j, v.2 j + (evalStep s : X k 3).c j = v.2 j + (evalStep t : X k 3).c j := by
    intro j
    exact congrFun (congrArg Prod.snd h) j
  -- Cancel `v` pointwise on each side (n = 3 left cancellation).
  have ha_eq' : ∀ j, (evalStep s : X k 3).a j = (evalStep t : X k 3).a j := fun j =>
    fin3_add_left_cancel _ _ _ (ha_eq j)
  have hc_eq' : ∀ j, (evalStep s : X k 3).c j = (evalStep t : X k 3).c j := fun j =>
    fin3_add_left_cancel _ _ _ (hc_eq j)
  -- Repackage as `projT` equality.
  have hproj : projT (evalStep s : X k 3) = projT (evalStep t : X k 3) := by
    apply Prod.ext
    · funext j; exact ha_eq' j
    · funext j; exact hc_eq' j
  -- Single-step torus injectivity gives `s = t` directly.
  exact evalStep_proj_inj_n3 s t hproj

/-! ### TARGET 3 — single-step projection pinning at `n = 3` -/

/-- **Single-step projection pinning at `n = 3`** (cert-free).  If `q` is a black
neighbour of `p` and the torus projection of `q` matches the candidate translate
`torusStep s (projT p)`, then `q = p * evalStep s`.

`hblack` supplies some step `t` with `q = p * evalStep t`; project via
`projT_mul_evalStep` to get `projT q = torusStep t (projT p)`.  Combined with
`hproj`, `torusStep_injective_step_at_n3` forces `s = t`, finishing. -/
theorem black_neighbor_eq_of_proj_n3 {k : Nat} [NeZero k]
    {p q : X k 3} (s : Step k)
    (hblack : blackAdjP k 3 p q)
    (hproj : projT q = torusStep s (projT p)) :
    q = p * evalStep s := by
  obtain ⟨t, ht⟩ := hblack
  -- From `ht`: `q = p * evalStep t`.  Project: `projT q = torusStep t (projT p)`.
  have hprojt : projT q = torusStep t (projT p) := by
    rw [ht]; exact projT_mul_evalStep p t
  -- Combined: `torusStep s (projT p) = torusStep t (projT p)`.
  have hstep_eq : torusStep s (projT p) = torusStep t (projT p) := by
    rw [← hproj]; exact hprojt
  -- Step-at-`v` injectivity forces `s = t`.
  have hst : s = t :=
    torusStep_injective_step_at_n3 (projT p) hstep_eq
  -- Conclude.
  rw [hst, ht]

end Extraspecial
