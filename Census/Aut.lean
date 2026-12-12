/-
# Census.Aut — black-graph automorphisms of census quotients (P5 stage D)

Implements the G1-APPROVED P5 design (consult `20260611-p5-torus-g1-*`,
item D): the automorphism type `BlackAutC` (iff-form `map_black`, per
finding 4), the inverse automorphism, the same-length word-image
lemma, the `Bool` distance/red transports (Heisenberg/Aut.lean ports
over `QC`), and left translation as an automorphism.  Needed by the
P5 grid-rigidity induction and the P6 glue.
-/

import Census.Red17

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-- Black adjacency, directed-step form. -/
def blackAdjC (P : Shape) (p q : QC P) : Prop :=
  ∃ s : Step, q = p * evalStepC P s

/-- A black-graph automorphism of `QC P`. -/
structure BlackAutC (P : Shape) where
  toFun : QC P → QC P
  invFun : QC P → QC P
  left_inv : ∀ q, invFun (toFun q) = q
  right_inv : ∀ q, toFun (invFun q) = q
  map_black : ∀ p q, blackAdjC P p q ↔ blackAdjC P (toFun p) (toFun q)

namespace BlackAutC

/-- The inverse automorphism. -/
def inv (φ : BlackAutC P) : BlackAutC P where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_black := by
    intro p q
    constructor
    · intro h
      have h' : blackAdjC P (φ.toFun (φ.invFun p)) (φ.toFun (φ.invFun q)) := by
        rw [φ.right_inv, φ.right_inv]
        exact h
      exact (φ.map_black _ _).mpr h'
    · intro h
      have h' := (φ.map_black _ _).mp h
      rw [φ.right_inv, φ.right_inv] at h'
      exact h'

theorem injective (φ : BlackAutC P) {p q : QC P}
    (h : φ.toFun p = φ.toFun q) : p = q := by
  have h2 := congrArg φ.invFun h
  rw [φ.left_inv, φ.left_inv] at h2
  exact h2

/-- Image of a black path: a word of the same length realizing the
image endpoint. -/
theorem maps_word_endpoint (φ : BlackAutC P) (p : QC P) (w : Word) :
    ∃ v : Word, v.length = w.length ∧
      φ.toFun (p * evalWordC P w) = φ.toFun p * evalWordC P v := by
  induction w generalizing p with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    show φ.toFun (p * 1) = φ.toFun p * 1
    rw [mul_one', mul_one']
  | cons s w ih =>
    have hedge : blackAdjC P p (p * evalStepC P s) := ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := (φ.map_black _ _).mp hedge
    obtain ⟨v', hlen', hv'⟩ := ih (p * evalStepC P s)
    refine ⟨s' :: v', by rw [List.length_cons, hlen']; rfl, ?_⟩
    have hassoc : p * evalWordC P (s :: w)
        = (p * evalStepC P s) * evalWordC P w := by
      show p * (evalStepC P s * evalWordC P w) = _
      exact (mul_assoc' _ _ _).symm
    rw [hassoc, hv', hs']
    show (φ.toFun p * evalStepC P s') * evalWordC P v'
        = φ.toFun p * (evalStepC P s' * evalWordC P v')
    exact mul_assoc' _ _ _

end BlackAutC

/-- Based distance as a word existential. -/
theorem qDistLeAt_iff_exists_word (P : Shape) (p q : QC P) (r : Nat) :
    qDistLeAt P p r q = true ↔
      ∃ w : Word, w ∈ wordsUpToLength r ∧ q = p * evalWordC P w := by
  unfold qDistLeAt qEndpointsAt
  rw [List.contains_eq_mem, decide_eq_true_iff, List.mem_map]
  constructor
  · rintro ⟨w, hw, hq⟩
    exact ⟨w, hw, hq.symm⟩
  · rintro ⟨w, hw, hq⟩
    exact ⟨w, hw, hq.symm⟩

namespace BlackAutC

theorem maps_qDistLeAt (φ : BlackAutC P) (p q : QC P) (r : Nat)
    (h : qDistLeAt P p r q = true) :
    qDistLeAt P (φ.toFun p) r (φ.toFun q) = true := by
  obtain ⟨w, hw, hq⟩ := (qDistLeAt_iff_exists_word P p q r).mp h
  obtain ⟨v, hlen, hv⟩ := φ.maps_word_endpoint p w
  refine (qDistLeAt_iff_exists_word P _ _ r).mpr ⟨v, ?_, ?_⟩
  · exact mem_wordsUpToLength v
      (by rw [hlen]; exact length_le_of_mem_wordsUpToLength hw)
  · rw [hq]
    exact hv

theorem maps_qDistLeAt_iff (φ : BlackAutC P) (p q : QC P) (r : Nat) :
    qDistLeAt P (φ.toFun p) r (φ.toFun q) = true
      ↔ qDistLeAt P p r q = true := by
  constructor
  · intro h
    have h2 := (BlackAutC.inv φ).maps_qDistLeAt (φ.toFun p) (φ.toFun q) r h
    have h3 : qDistLeAt P (φ.invFun (φ.toFun p)) r (φ.invFun (φ.toFun q))
        = true := h2
    rw [φ.left_inv, φ.left_inv] at h3
    exact h3
  · exact φ.maps_qDistLeAt p q r

theorem maps_qDistEqAt_iff (φ : BlackAutC P) (p q : QC P) (r : Nat) :
    qDistEqAt P (φ.toFun p) r (φ.toFun q) = qDistEqAt P p r q := by
  unfold qDistEqAt
  have e1 : qDistLeAt P (φ.toFun p) r (φ.toFun q) = qDistLeAt P p r q := by
    rw [Bool.eq_iff_iff]
    exact φ.maps_qDistLeAt_iff p q r
  have e2 : qDistLeAt P (φ.toFun p) (r - 1) (φ.toFun q)
      = qDistLeAt P p (r - 1) q := by
    rw [Bool.eq_iff_iff]
    exact φ.maps_qDistLeAt_iff p q (r - 1)
  rw [e1, e2]

end BlackAutC

/-- Membership in the neighbour list is black adjacency. -/
theorem mem_qBlackNeighbors_iff (P : Shape) (q r : QC P) :
    r ∈ qBlackNeighbors P q ↔ blackAdjC P q r := by
  unfold qBlackNeighbors
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.Ap, by rw [evalStepC_Ap]⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.Am, by rw [evalStepC_Am]⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.Cp, by rw [evalStepC_Cp]⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.Cm, by rw [evalStepC_Cm]⟩
    exact absurd h (List.not_mem_nil)
  · rintro ⟨s, rfl⟩
    cases s
    · rw [evalStepC_Ap]; exact List.mem_cons_self
    · rw [evalStepC_Am]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [evalStepC_Cp]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [evalStepC_Cm]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))

namespace BlackAutC

theorem qBlackNeighbors_all_transport (φ : BlackAutC P) (p q : QC P) :
    (qBlackNeighbors P (φ.toFun q)).all
        (fun r => qDistEqAt P (φ.toFun p) 3 r)
      = (qBlackNeighbors P q).all (fun r => qDistEqAt P p 3 r) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro hall r hr
    have hadj : blackAdjC P q r := (mem_qBlackNeighbors_iff P q r).mp hr
    have hadj' : blackAdjC P (φ.toFun q) (φ.toFun r) :=
      (φ.map_black q r).mp hadj
    have h := hall (φ.toFun r) ((mem_qBlackNeighbors_iff P _ _).mpr hadj')
    rwa [φ.maps_qDistEqAt_iff p r 3] at h
  · intro hall r' hr'
    have hadj' : blackAdjC P (φ.toFun q) r' :=
      (mem_qBlackNeighbors_iff P _ _).mp hr'
    have hadj : blackAdjC P q (φ.invFun r') :=
      (φ.map_black q (φ.invFun r')).mpr
        (by rw [φ.right_inv]; exact hadj')
    have h := hall (φ.invFun r')
      ((mem_qBlackNeighbors_iff P q _).mpr hadj)
    show qDistEqAt P (φ.toFun p) 3 r' = true
    rw [← φ.right_inv r', φ.maps_qDistEqAt_iff p (φ.invFun r') 3]
    exact h

/-- **Automorphisms preserve the based red predicate.** -/
theorem maps_qRedPredAt_iff (φ : BlackAutC P) (p q : QC P) :
    qRedPredAt P (φ.toFun p) (φ.toFun q) = qRedPredAt P p q := by
  unfold qRedPredAt
  rw [φ.maps_qDistEqAt_iff p q 4, φ.qBlackNeighbors_all_transport p q]

end BlackAutC

/-- Left translation is a black-graph automorphism. -/
def leftMulAut (g : QC P) : BlackAutC P where
  toFun := fun q => g * q
  invFun := fun q => invC g * q
  left_inv := fun q => by
    show invC g * (g * q) = q
    rw [← mul_assoc', invC_mul, one_mul']
  right_inv := fun q => by
    show g * (invC g * q) = q
    rw [← mul_assoc', mul_invC, one_mul']
  map_black := by
    intro p q
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, (mul_assoc' g p (evalStepC P s)).symm⟩
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      apply left_cancel g
      rw [hs]
      exact mul_assoc' _ _ _

end QC

end Census
