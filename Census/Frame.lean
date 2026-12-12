/-
# Census.Frame — the genuine Heisenberg frame action (P7c headline, packet 1)

Implements the G1-APPROVED architecture (codex as architect, consult
`20260613-p7c-headline-arch-*`, session 019ec257). The eight
`SignedPerm`s are exactly the automorphisms of the FREE class-2
nilpotent group `H` preserving the generating set `S = {a,A,c,C}` (the
"frame group"). The existing `sigmaH` is only their PLANE action (it
zeros the centre); `frameH` is the genuine `H`-automorphism — plane
part `= sigmaH`, centre acted on by the axis-orientation sign `±t`
plus the normal-form cocycle correction. `frameH negBoth = iotaH` (the
antipodal). This packet supplies the `H`-level frame automorphisms and
the lattice-stability predicate `FrameStable`; the descent
(`frameC`), the lifting `AutGS ≅ {σ // FrameStable}`, and the
transitivity conclusions are the following packets.

`NoTwist P := m ∣ 2t1 ∧ m ∣ 2t2` (for odd `m`: `t1 = t2 = 0`) is the
precise condition under which the antipodal frame fixes `N` — i.e. the
graph is arc-transitive.  Cert-free.
-/

import Census.HalfTrans

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### The genuine frame automorphisms of `H` -/

/-- The eight frame automorphisms of the free Heisenberg group `H`
(plane part `= sigmaH`, centre `= ±t` + cocycle correction). The
orientation-reversing frames send `z = [a,c] ↦ z⁻¹`. -/
def frameH : SignedPerm → H → H
  | .id, v => ⟨v.i, v.j, v.k⟩
  | .negI, v => ⟨-v.i, v.j, -v.k⟩
  | .negJ, v => ⟨v.i, -v.j, -v.k⟩
  | .negBoth, v => ⟨-v.i, -v.j, v.k⟩
  | .swap, v => ⟨v.j, v.i, v.i * v.j - v.k⟩
  | .swapNegI, v => ⟨-v.j, v.i, v.k - v.i * v.j⟩
  | .swapNegJ, v => ⟨v.j, -v.i, v.k - v.i * v.j⟩
  | .swapNegBoth, v => ⟨-v.j, -v.i, v.i * v.j - v.k⟩

theorem frameH_negBoth_eq_iotaH : frameH SignedPerm.negBoth = iotaH := by
  funext v; rfl

theorem frameH_one (σ : SignedPerm) : frameH σ 1 = 1 := by
  cases σ <;> · apply H.ext <;> simp [frameH]

/-- Each frame is a group homomorphism (the cross-term cancels because
each generator lands on a single signed axis). -/
theorem frameH_mul (σ : SignedPerm) (x y : H) :
    frameH σ (x * y) = frameH σ x * frameH σ y := by
  have h1 : x.i * y.j = y.j * x.i := Int.mul_comm _ _
  have h2 : x.j * y.i = y.i * x.j := Int.mul_comm _ _
  have h3 : x.i * y.i = y.i * x.i := Int.mul_comm _ _
  have h4 : x.j * y.j = y.j * x.j := Int.mul_comm _ _
  cases σ <;>
    (apply H.ext <;>
      simp only [frameH, H.mul_i, H.mul_j, H.mul_k, Int.add_mul, Int.mul_add,
        Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.sub_eq_add_neg] <;>
      omega)

/-- Each frame reverses/permutes the generators by its `SignedPerm`
action. -/
theorem frameH_evalStepH (σ : SignedPerm) (s : Step) :
    frameH σ (evalStepH s) = evalStepH (σ.act s) := by
  cases σ <;> cases s <;> rfl

/-- Frame action on word evaluations (the inline freeness bridge). -/
theorem frameH_evalWordH (σ : SignedPerm) (w : Word) :
    frameH σ (evalWordH w) = evalWordH (σ.mapWord w) := by
  induction w with
  | nil => exact frameH_one σ
  | cons s w ih =>
    show frameH σ (evalStepH s * evalWordH w)
      = evalStepH (σ.act s) * evalWordH (σ.mapWord w)
    rw [frameH_mul, frameH_evalStepH, ih]

/-! ### Lattice stability and the twist -/

/-- The frame `σ` fixes the lattice `N`. -/
def FrameStable (P : Shape) (σ : SignedPerm) : Prop :=
  ∀ v : H, memN P v ↔ memN P (frameH σ v)

/-- Some `N`-fixing frame swaps the two axes (the edge-direction
mixer). -/
def HasAxisSwap (P : Shape) : Prop :=
  ∃ σ : SignedPerm,
    FrameStable P σ ∧ (σ.act Step.Ap = Step.Cp ∨ σ.act Step.Ap = Step.Cm)

/-- Some `N`-fixing frame reverses the `a`-arc (`a ↦ a⁻¹`). -/
def HasArcReversingFrame (P : Shape) : Prop :=
  ∃ σ : SignedPerm, FrameStable P σ ∧ σ.act Step.Ap = Step.Am

/-- No twist: the antipodal frame fixes `N`. For odd `m` this is
`t1 = t2 = 0`. -/
def NoTwist (P : Shape) : Prop :=
  (P.m : Int) ∣ (2 * (P.t1 : Int)) ∧ (P.m : Int) ∣ (2 * (P.t2 : Int))

end QC

end Census
