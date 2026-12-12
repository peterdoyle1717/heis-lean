/-
# Census.FrameLift — AutGS ≅ N-fixing frames (P7c headline, packet 3)

Codex-architected (`20260613-framelift-arch-*`, session 019ec270): the
lifting bijection `autGS_frame_equiv : CBij (AutGS P) {σ // FrameStable
P σ}` — the one real theorem of the half-arc-transitivity headline.
Every `S`-preserving group automorphism of `QC P` is the descent of a
unique `N`-fixing frame, using that `H` is free class-2 nilpotent on
`a, c` (here: word-surjectivity `exists_word_H`). Cert-free.
-/

import Census.FrameDescent

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### `SignedPerm` extensionality -/

theorem SignedPerm.ext_act {σ τ : SignedPerm}
    (h : ∀ s : Step, σ.act s = τ.act s) : σ = τ := by
  cases σ <;> cases τ <;>
    first
      | rfl
      | exact absurd (h .Ap) (by decide)
      | exact absurd (h .Cp) (by decide)

/-! ### `H` word-surjectivity (free class-2 ⟹ `a,c` generate) -/

/-- The central word `z^n`. -/
def zPowWordH : Nat → Word
  | 0 => []
  | n + 1 => [.Ap, .Cp, .Am, .Cm] ++ zPowWordH n

/-- The central word `z^{-n}`. -/
def zPowWordHInv : Nat → Word
  | 0 => []
  | n + 1 => [.Cp, .Ap, .Cm, .Am] ++ zPowWordHInv n

theorem evalWordH_zPowWordH (n : Nat) :
    evalWordH (zPowWordH n) = ⟨0, 0, (n : Int)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show evalWordH ([.Ap, .Cp, .Am, .Cm] ++ zPowWordH n)
      = ⟨0, 0, ((n + 1 : Nat) : Int)⟩
    rw [evalWordH_append, evalWordH_wordZ, ih]
    apply H.ext <;>
      simp only [H.mul_i, H.mul_j, H.mul_k, H.Z_i, H.Z_j, H.Z_k,
        Int.mul_zero, Int.add_zero] <;> omega

theorem evalWordH_zPowWordHInv (n : Nat) :
    evalWordH (zPowWordHInv n) = ⟨0, 0, -(n : Int)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show evalWordH ([.Cp, .Ap, .Cm, .Am] ++ zPowWordHInv n)
      = ⟨0, 0, -((n + 1 : Nat) : Int)⟩
    rw [evalWordH_append, evalWordH_wordZinv, ih]
    apply H.ext <;>
      simp only [H.mul_i, H.mul_j, H.mul_k, H.inv_i, H.inv_j, H.inv_k,
        H.Z_i, H.Z_j, H.Z_k, Int.mul_zero, Int.add_zero] <;> omega

theorem exists_word_zPowH (k : Int) : ∃ w : Word, evalWordH w = ⟨0, 0, k⟩ := by
  rcases Decidable.em (0 ≤ k) with hpos | hneg
  · refine ⟨zPowWordH k.toNat, ?_⟩
    rw [evalWordH_zPowWordH]; apply H.ext
    · rfl
    · rfl
    · show (k.toNat : Int) = k; omega
  · refine ⟨zPowWordHInv (-k).toNat, ?_⟩
    rw [evalWordH_zPowWordHInv]; apply H.ext
    · rfl
    · rfl
    · show -(((-k).toNat : Int)) = k; omega

theorem exists_word_H (v : H) : ∃ w : Word, evalWordH w = v := by
  obtain ⟨wp, hpi, hpj⟩ := exists_word_plane v.i v.j
  obtain ⟨wz, hzw⟩ := exists_word_zPowH (v.k - (evalWordH wp).k)
  refine ⟨wp ++ wz, ?_⟩
  rw [evalWordH_append, hzw]
  apply H.ext <;>
    simp only [H.mul_i, H.mul_j, H.mul_k, Int.mul_zero, Int.add_zero] <;>
    omega

/-! ### Word transport for `AutGS` -/

theorem AutGS.map_evalWordC_of_steps (ψ : AutGS P) (σ : SignedPerm)
    (hstep : ∀ s, ψ.toFun (evalStepC P s) = evalStepC P (σ.act s)) :
    ∀ w : Word, ψ.toFun (evalWordC P w) = evalWordC P (σ.mapWord w) := by
  intro w
  induction w with
  | nil =>
    show ψ.toFun (1 : QC P) = (1 : QC P)
    exact ψ.root
  | cons s w ih =>
    show ψ.toFun (evalStepC P s * evalWordC P w)
      = evalStepC P (σ.act s) * evalWordC P (σ.mapWord w)
    rw [ψ.map_mul, hstep, ih]

/-! ### Extracting the frame of an `AutGS` -/

/-- A rooted `S`-preserving automorphism induces a `SignedPerm` on the
generators. -/
theorem autGS_step_law (hm : 3 ≤ P.m) (ψ : AutGS P) :
    ∃ σ : SignedPerm, ∀ s, ψ.toFun (evalStepC P s) = evalStepC P (σ.act s) := by
  let f : Step → Step := fun s => Classical.choose (ψ.maps_S s)
  have hfval : ∀ s, ψ.toFun (evalStepC P s) = evalStepC P (f s) :=
    fun s => Classical.choose_spec (ψ.maps_S s)
  have hinj : ∀ s t, f s = f t → s = t := by
    intro s t h
    apply evalStepC_injective P hm
    apply ψ.injective
    rw [hfval s, hfval t, h]
  have hinv : ∀ s, f s.inv = (f s).inv := by
    intro s
    have hmul : evalStepC P (f s) * evalStepC P (f s.inv) = 1 := by
      calc evalStepC P (f s) * evalStepC P (f s.inv)
          = ψ.toFun (evalStepC P s) * ψ.toFun (evalStepC P s.inv) := by
            rw [hfval s, hfval s.inv]
        _ = ψ.toFun (evalStepC P s * evalStepC P s.inv) := (ψ.map_mul _ _).symm
        _ = ψ.toFun 1 := by rw [evalStepC_inv, mul_invC]
        _ = 1 := ψ.root
    have hmul' : evalStepC P (f s) * evalStepC P (f s).inv = 1 := by
      rw [evalStepC_inv, mul_invC]
    apply evalStepC_injective P hm
    exact left_cancel (evalStepC P (f s)) _ _ (by rw [hmul, hmul'])
  obtain ⟨σ, hσtab⟩ := signedPerm_of_table f hinj hinv
  exact ⟨σ, fun s => by rw [hfval s, hσtab s]⟩

/-- The all-`H` transport identity: `reduceC (frameH σ v) = ψ (reduceC v)`. -/
theorem AutGS.reduceC_frameH_eq (ψ : AutGS P) (σ : SignedPerm)
    (hstep : ∀ s, ψ.toFun (evalStepC P s) = evalStepC P (σ.act s)) (v : H) :
    reduceC P (frameH σ v) = ψ.toFun (reduceC P v) := by
  obtain ⟨w, rfl⟩ := exists_word_H v
  rw [frameH_evalWordH, ← evalWordC_eq P (σ.mapWord w), ← evalWordC_eq P w,
    AutGS.map_evalWordC_of_steps ψ σ hstep w]

/-- The induced frame fixes `N`. -/
theorem autGS_frame_stable (ψ : AutGS P) (σ : SignedPerm)
    (hstep : ∀ s, ψ.toFun (evalStepC P s) = evalStepC P (σ.act s)) :
    FrameStable P σ := by
  intro v
  have hmain := AutGS.reduceC_frameH_eq ψ σ hstep v
  have hinvroot : ψ.invFun 1 = 1 := by
    have h := ψ.left_inv 1; rwa [ψ.root] at h
  constructor
  · intro hv
    apply memN_of_reduceC_eq_one P
    rw [hmain, reduceC_eq_one_of_memN P hv, ψ.root]
  · intro hv
    apply memN_of_reduceC_eq_one P
    have hψ : ψ.toFun (reduceC P v) = 1 := by
      rw [← hmain, reduceC_eq_one_of_memN P hv]
    have h := congrArg ψ.invFun hψ
    rwa [ψ.left_inv, hinvroot] at h

/-! ### The lifting bijection -/

noncomputable def autGS_frame_sigma (hm : 3 ≤ P.m) (ψ : AutGS P) : SignedPerm :=
  Classical.choose (autGS_step_law hm ψ)

theorem autGS_frame_sigma_step (hm : 3 ≤ P.m) (ψ : AutGS P) (s : Step) :
    ψ.toFun (evalStepC P s) = evalStepC P ((autGS_frame_sigma hm ψ).act s) :=
  Classical.choose_spec (autGS_step_law hm ψ) s

/-- **The lift.** `AutGS P` is in bijection with the `N`-fixing frames:
every `S`-preserving group automorphism of `QC P` is the descent of a
unique frame (`H` free class-2 ⟹ generator-assignments lift). -/
noncomputable def autGS_frame_equiv (hm : 3 ≤ P.m) :
    CBij (AutGS P) { σ : SignedPerm // FrameStable P σ } where
  toFun := fun ψ => ⟨autGS_frame_sigma hm ψ,
    autGS_frame_stable ψ _ (autGS_frame_sigma_step hm ψ)⟩
  invFun := fun sh => frameC P sh.val sh.property
  left_inv := by
    intro ψ
    apply AutGS.ext
    funext q
    rw [frameC_toFun,
      AutGS.reduceC_frameH_eq ψ _ (autGS_frame_sigma_step hm ψ) (liftC q),
      reduceC_liftC]
  right_inv := by
    intro sh
    apply Subtype.ext
    apply SignedPerm.ext_act
    intro s
    apply evalStepC_injective P hm
    rw [← autGS_frame_sigma_step hm (frameC P sh.val sh.property) s,
      frameC_step]

end QC

end Census
