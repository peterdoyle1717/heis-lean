/-
# Census.XBClassify — the X∪B locus and the half-arc/arc trichotomy

Codex-architected (`20260613-xb-axisswap-arch-*`, session 019ec423).
Peter's pointer: the shapes where `a, c` are exchangeable are exactly
the families X and B. In Lean we DEFINE that locus directly as
σ-stability — `IsXB P := FrameStable P SignedPerm.swap` (recall
`frameH swap = σ(x,y,t) = (y,x,xy−t)`, the a↔c swap) — and close the
classification ON it:

- `IsXB ⟹ HasAxisSwap` (the swap is the witness);
- on X∪B, a twist (`IotaMovesN`, ι(N)≠N) ⟹ NO frame reverses an arc;
- hence the trichotomy: X∪B-twist is half-arc-transitive, X∪B-no-twist
  is arc-transitive.

The recon `(c,r,s,i,τ)` parametrization and "every σ-stable shape is
recon X or B" stay interpretation (recon layer, pre-Lean), NOT Lean
infrastructure. `subholoBlack` remains a hypothesis (discharge with
`subholo_m3` / `subholo_m_ge5`). Cert-free.
-/

import Census.HalfTransitive

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-- **The X∪B locus**: the lattice is σ-stable, i.e. the `a↔c` swap
frame fixes `N`. (`frameH swap = σ`.) -/
def IsXB (P : Shape) : Prop := FrameStable P SignedPerm.swap

/-- First HNF row of the lattice as an element of `H`. -/
def row1H (P : Shape) : H := ⟨(P.e11 : Int), (P.e12 : Int), (P.t1 : Int)⟩

/-- Second HNF row of the lattice as an element of `H`. -/
def row2H (P : Shape) : H := ⟨0, (P.e22 : Int), (P.t2 : Int)⟩

private theorem swap_apply_twice (v : H) :
    frameH SignedPerm.swap (frameH SignedPerm.swap v) = v := by
  apply H.ext
  · rfl
  · rfl
  · show v.j * v.i - (v.i * v.j - v.k) = v.k
    rw [Int.mul_comm v.j v.i]
    omega

private theorem row1H_memN (P : Shape) : memN P (row1H P) :=
  ⟨1, 0, by simp [row1H], by simp [row1H], by simp [row1H]⟩

private theorem row2H_memN (P : Shape) : memN P (row2H P) :=
  ⟨0, 1, by simp [row2H], by simp [row2H], by simp [row2H]⟩

private theorem swap_rows_memN_imp_forward (P : Shape)
    (hrow1 : memN P (frameH SignedPerm.swap (row1H P)))
    (hrow2 : memN P (frameH SignedPerm.swap (row2H P))) :
    ∀ v : H, memN P v → memN P (frameH SignedPerm.swap v) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := hrow1
  obtain ⟨C, D, hC, hD, hCD⟩ := hrow2
  have hA' : (P.e12 : Int) = A * (P.e11 : Int) := by
    simpa [row1H, frameH] using hA
  have hB' : (P.e11 : Int) = A * (P.e12 : Int) + B * (P.e22 : Int) := by
    simpa [row1H, frameH] using hB
  have hC' : (P.e22 : Int) = C * (P.e11 : Int) := by
    simpa [row2H, frameH] using hC
  have hD' : (0 : Int) = C * (P.e12 : Int) + D * (P.e22 : Int) := by
    simpa [row2H, frameH] using hD
  intro v hv
  obtain ⟨a, b, hi, hj, hk⟩ := hv
  refine ⟨a * A + b * C, a * B + b * D, ?_, ?_, ?_⟩
  · show v.j = (a * A + b * C) * (P.e11 : Int)
    rw [hj, hA', hC']
    rw [Int.add_mul, ← Int.mul_assoc, ← Int.mul_assoc]
  · show v.i =
      (a * A + b * C) * (P.e12 : Int) + (a * B + b * D) * (P.e22 : Int)
    have hDmul : b * C * (P.e12 : Int) + b * D * (P.e22 : Int) = 0 := by
      have h := congrArg (fun x : Int => b * x) hD'.symm
      simpa [Int.mul_add, Int.mul_assoc] using h
    rw [hi, hB']
    rw [Int.add_mul, Int.add_mul, Int.mul_add]
    rw [← Int.mul_assoc a A (P.e12 : Int), ← Int.mul_assoc a B (P.e22 : Int)]
    omega
  · show (P.m : Int) ∣
      (v.i * v.j - v.k
        - ((a * A + b * C) * (P.t1 : Int)
          + (a * B + b * D) * (P.t2 : Int)))
    have hcross : (P.m : Int) ∣ v.i * v.j - a * (P.e11 : Int) * (P.e12 : Int) := by
      refine Int.dvd_sub ?_ ?_
      · rw [hi]
        exact dvd_mul_right' (dvd_mul_left' (dvdI_e11 P) a) v.j
      · exact dvd_mul_right' (dvd_mul_left' (dvdI_e11 P) a) (P.e12 : Int)
    have hAB' : (P.m : Int) ∣
        ((P.e11 : Int) * (P.e12 : Int) - (P.t1 : Int))
          - (A * (P.t1 : Int) + B * (P.t2 : Int)) := by
      simpa [row1H, frameH] using hAB
    have hCD' : (P.m : Int) ∣
        -(P.t2 : Int) - (C * (P.t1 : Int) + D * (P.t2 : Int)) := by
      simpa [row2H, frameH] using hCD
    have hABa : (P.m : Int) ∣
        a * (((P.e11 : Int) * (P.e12 : Int) - (P.t1 : Int))
          - (A * (P.t1 : Int) + B * (P.t2 : Int))) :=
      dvd_mul_left' hAB' a
    have hCDb : (P.m : Int) ∣
        b * (-(P.t2 : Int) - (C * (P.t1 : Int) + D * (P.t2 : Int))) :=
      dvd_mul_left' hCD' b
    have h0 : (P.m : Int) ∣
        (v.i * v.j - a * (P.e11 : Int) * (P.e12 : Int))
          - (v.k - (a * (P.t1 : Int) + b * (P.t2 : Int))) := by
      simpa [Int.sub_eq_add_neg] using Int.dvd_add hcross (Int.dvd_neg.mpr hk)
    have h1 : (P.m : Int) ∣
        a * (((P.e11 : Int) * (P.e12 : Int) - (P.t1 : Int))
            - (A * (P.t1 : Int) + B * (P.t2 : Int)))
          + b * (-(P.t2 : Int) - (C * (P.t1 : Int) + D * (P.t2 : Int))) :=
      Int.dvd_add hABa hCDb
    have hsum : (P.m : Int) ∣
        (v.i * v.j - a * (P.e11 : Int) * (P.e12 : Int))
          - (v.k - (a * (P.t1 : Int) + b * (P.t2 : Int)))
          + a * (((P.e11 : Int) * (P.e12 : Int) - (P.t1 : Int))
            - (A * (P.t1 : Int) + B * (P.t2 : Int)))
          + b * (-(P.t2 : Int) - (C * (P.t1 : Int) + D * (P.t2 : Int))) := by
      simpa [Int.add_assoc] using Int.dvd_add h0 h1
    have htarget :
        v.i * v.j - v.k
          - ((a * A + b * C) * (P.t1 : Int)
            + (a * B + b * D) * (P.t2 : Int))
        =
        (v.i * v.j - a * (P.e11 : Int) * (P.e12 : Int))
          - (v.k - (a * (P.t1 : Int) + b * (P.t2 : Int)))
          + a * (((P.e11 : Int) * (P.e12 : Int) - (P.t1 : Int))
            - (A * (P.t1 : Int) + B * (P.t2 : Int)))
          + b * (-(P.t2 : Int) - (C * (P.t1 : Int) + D * (P.t2 : Int))) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
        Int.mul_neg, Int.mul_add, Int.mul_add]
      repeat rw [← Int.mul_assoc]
      omega
    rw [htarget]
    exact hsum

/-- The `a↔c` swap fixes `N` iff it sends the two HNF rows back into `N`. -/
theorem isXB_iff_rows (P : Shape) :
    IsXB P ↔
      memN P (frameH SignedPerm.swap (row1H P)) ∧
      memN P (frameH SignedPerm.swap (row2H P)) := by
  constructor
  · intro hXB
    exact ⟨(hXB (row1H P)).mp (row1H_memN P),
      (hXB (row2H P)).mp (row2H_memN P)⟩
  · rintro ⟨hrow1, hrow2⟩ v
    constructor
    · exact swap_rows_memN_imp_forward P hrow1 hrow2 v
    · intro hswap
      have hback := swap_rows_memN_imp_forward P hrow1 hrow2
        (frameH SignedPerm.swap v) hswap
      rwa [swap_apply_twice] at hback

/-- X∪B shapes are `a↔c`-exchangeable: the swap is an `N`-fixing frame
sending the `a`-axis to the `c`-axis. -/
theorem hasAxisSwap_of_isXB (hXB : IsXB P) : HasAxisSwap P :=
  ⟨SignedPerm.swap, hXB, Or.inl rfl⟩

/-- **On X∪B, a twist kills every arc-reversal.** If the lattice is
σ-stable and `ι(N) ≠ N`, no `N`-fixing frame reverses the `a`-arc.
(The only frames with `σ.act Ap = Am` are `negI` and `negBoth`; either,
together with the swap, forces `FrameStable negBoth`, i.e. `ι(N) = N`,
contradicting the twist.) -/
theorem not_hasArcReversingFrame_of_isXB_iotaMoves (hm : 3 ≤ P.m)
    (hXB : IsXB P) (hmove : IotaMovesN P) : ¬ HasArcReversingFrame P := by
  rintro ⟨σ, hσ, hact⟩
  have hnb : FrameStable P SignedPerm.negBoth := by
    cases σ <;>
      first
        | exact absurd hact (by decide)
        | exact hσ
        | (obtain ⟨ρ1, hρ1, h1⟩ := frame_comp_lift hm hσ hXB
           obtain ⟨ρ2, hρ2, h2⟩ := frame_comp_lift hm hρ1 hσ
           obtain ⟨ρ3, hρ3, h3⟩ := frame_comp_lift hm hρ2 hXB
           have heq : ρ3 = SignedPerm.negBoth := by
             apply SignedPerm.ext_act; intro s; rw [h3, h2, h1]; cases s <;> rfl
           exact heq ▸ hρ3)
  exact hmove
    ((noTwist_iff_iotaStable P).mp ((frameStable_negBoth_iff_noTwist P).mp hnb))

/-! ### The trichotomy on X∪B -/

/-- **Half-arc-transitive on X∪B with a twist.** A σ-stable census shape
with `ι(N) ≠ N` whose graph is subholomorphic is half-arc-transitive
(vertex- and edge-transitive, not arc-transitive). -/
theorem halfTransitive_of_isXB_twist (hm : 3 ≤ P.m) (hsub : subholoBlack P)
    (hXB : IsXB P) (hmove : IotaMovesN P) : HalfTransitiveBlack P :=
  halfTransitive_of_no_arc_reversing_frame hm hsub (hasAxisSwap_of_isXB hXB)
    (not_hasArcReversingFrame_of_isXB_iotaMoves hm hXB hmove)

/-- **Arc-transitive on X∪B with no twist.** A σ-stable census shape
with `ι(N) = N` (`m ∣ 2t1 ∧ m ∣ 2t2`) is arc-transitive. -/
theorem arcTransitive_of_isXB_noTwist (hm : 3 ≤ P.m) (hXB : IsXB P)
    (hnt : NoTwist P) : ArcTransitive P :=
  arcTransitive_of_noTwist hm (hasAxisSwap_of_isXB hXB) hnt

end QC

end Census
