/-
# Census.HalfTrans — the antipodal map and the half-transitivity surface (P7c-0a)

Implements the G1-APPROVED architecture (codex as architect, consult
`20260613-p7-continuation-arch-*`, session 019ec231): the locked
ambient antipodal map `ι(x,y,t) = (−x,−y,t)` (NOT group inversion —
inversion is `(−x,−y,−t+xy)`), its group-homomorphism / arc-reversing
properties, the lattice-stability predicate `IotaStable`
(= `ι(N) = N`) and its negation `IotaMovesN` (= `ι(N) ≠ N`, the
half-transitivity criterion), the vertex/arc/edge/half-transitivity
predicates over `BlackAutC`, and the quotient-descent congruence
`reduceC_iotaH_congr` that an `IotaStable` shape needs to push `ι` down
to `QC P`.

This is P7c-0a (the H-level algebra + the definitions + the descent
congruence). The descended automorphism `iotaC : BlackAutC P` and its
API (P7c-0b) build on `reduceC_iotaH_congr`. Cert-free.

Convention is forced by the locked AMBIENT block; NO σ-slice
classification or odd-m criterion is encoded here (that layer needs
Peter input — see the consult).
-/

import Census.AutCount

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### The ambient antipodal map `ι(x,y,t) = (−x,−y,t)` -/

/-- The antipodal map on `H` (the locked ambient `ι`). -/
def iotaH (v : H) : H := ⟨-v.i, -v.j, v.k⟩

@[simp] theorem iotaH_i (v : H) : (iotaH v).i = -v.i := rfl
@[simp] theorem iotaH_j (v : H) : (iotaH v).j = -v.j := rfl
@[simp] theorem iotaH_k (v : H) : (iotaH v).k = v.k := rfl

theorem iotaH_one : iotaH 1 = 1 := by
  ext
  · show -(1 : H).i = (1 : H).i; simp
  · show -(1 : H).j = (1 : H).j; simp
  · rfl

/-- `ι` is a group homomorphism (the antipodal cross-term sign cancels). -/
theorem iotaH_mul (u v : H) : iotaH (u * v) = iotaH u * iotaH v := by
  ext
  · show -(u.i + v.i) = -u.i + -v.i; omega
  · show -(u.j + v.j) = -u.j + -v.j; omega
  · show u.k + v.k + u.i * v.j = u.k + v.k + -u.i * -v.j
    rw [Int.neg_mul_neg]

/-- `ι` commutes with inversion. -/
theorem iotaH_inv (v : H) : iotaH v⁻¹ = (iotaH v)⁻¹ := by
  ext
  · show -(-v.i) = -(-v.i); rfl
  · show -(-v.j) = -(-v.j); rfl
  · show -v.k + v.i * v.j = -v.k + -v.i * -v.j
    rw [Int.neg_mul_neg]

/-- `ι` is an involution. -/
theorem iotaH_involutive (v : H) : iotaH (iotaH v) = v := by
  ext
  · show -(-v.i) = v.i; omega
  · show -(-v.j) = v.j; omega
  · rfl

/-- `ι` reverses every generator: `ι(S s) = S s⁻¹`. -/
theorem iotaH_evalStepH (s : Step) : iotaH (evalStepH s) = evalStepH s.inv := by
  cases s <;> decide

/-! ### `ι(N) = N` -/

/-- The lattice `N` is `ι`-stable: `ι(N) = N` (membership-equality form). -/
def IotaStable (P : Shape) : Prop :=
  ∀ v : H, memN P v ↔ memN P (iotaH v)

/-- `ι` moves the lattice: `ι(N) ≠ N` (the half-transitivity criterion). -/
def IotaMovesN (P : Shape) : Prop := ¬ IotaStable P

/-! ### Transitivity predicates over the black automorphism group -/

/-- The black graph is vertex-transitive. -/
def VertexTransitive (P : Shape) : Prop :=
  ∀ p q : QC P, ∃ φ : BlackAutC P, φ.toFun p = q

/-- The black graph is arc-transitive (Aut transitive on directed
edges). -/
def ArcTransitive (P : Shape) : Prop :=
  ∀ p q r s : QC P, blackAdjC P p q → blackAdjC P r s →
    ∃ φ : BlackAutC P, φ.toFun p = r ∧ φ.toFun q = s

/-- The black graph is edge-transitive (Aut transitive on undirected
edges). -/
def EdgeTransitive (P : Shape) : Prop :=
  ∀ p q r s : QC P, blackAdjC P p q → blackAdjC P r s →
    ∃ φ : BlackAutC P,
      (φ.toFun p = r ∧ φ.toFun q = s) ∨ (φ.toFun p = s ∧ φ.toFun q = r)

/-- **Half-transitivity** of the black graph: vertex- and
edge-transitive, but NOT arc-transitive. -/
def HalfTransitiveBlack (P : Shape) : Prop :=
  VertexTransitive P ∧ EdgeTransitive P ∧ ¬ ArcTransitive P

/-- Vertex-transitivity holds for every shape (P7b-i). -/
theorem vertexTransitive_holds (P : Shape) : VertexTransitive P :=
  fun p q => blackGraph_vertexTransitive p q

/-! ### Quotient descent of `ι` (the foundation for `iotaC`, P7c-0b) -/

/-- **The `ι`-descent congruence.** On an `IotaStable` shape, `ι`
respects the lattice cosets: same-coset inputs have `ι`-images with the
same canonical representative. -/
theorem reduceC_iotaH_congr (P : Shape) (hι : IotaStable P) {x y : H}
    (hxy : memN P (x * y⁻¹)) :
    reduceC P (iotaH x) = reduceC P (iotaH y) := by
  have hn : memN P (iotaH (x * y⁻¹)) := (hι _).mp hxy
  rw [iotaH_mul, iotaH_inv] at hn
  have key := reduceC_left_coset P hn (iotaH y)
  rw [H.mul_assoc', H.inv_mul_self', H.mul_one'] at key
  exact key

/-- Same canonical representative ⟹ same coset. -/
theorem memN_of_reduceC_eq (P : Shape) {a b : H}
    (h : reduceC P a = reduceC P b) : memN P (a * b⁻¹) := by
  apply memN_of_reduceC_eq_one
  rw [reduceC_mul, h, ← reduceC_mul, H.mul_inv_self', reduceC_one]

/-- `ι` descends through `reduceC`: lifting a representative and
re-reducing after `ι` is the same as reducing `ι` directly. -/
theorem iotaC_lift_reduce (P : Shape) (hι : IotaStable P) (x : H) :
    reduceC P (iotaH (liftC (reduceC P x))) = reduceC P (iotaH x) := by
  apply reduceC_iotaH_congr P hι
  apply memN_of_reduceC_eq
  rw [reduceC_liftC]

/-! ### The descended antipodal automorphism `iotaC` (P7c-0b) -/

/-- The underlying quotient map of the descended antipodal. -/
def iotaF (P : Shape) (q : QC P) : QC P := reduceC P (iotaH (liftC q))

theorem iotaF_one (P : Shape) : iotaF P 1 = 1 := by
  show reduceC P (iotaH (liftC 1)) = 1
  rw [liftC_one, iotaH_one, reduceC_one]

theorem iotaF_invol (P : Shape) (hι : IotaStable P) (q : QC P) :
    iotaF P (iotaF P q) = q := by
  show reduceC P (iotaH (liftC (reduceC P (iotaH (liftC q))))) = q
  rw [iotaC_lift_reduce P hι, iotaH_involutive, reduceC_liftC]

theorem iotaF_mul (P : Shape) (hι : IotaStable P) (p q : QC P) :
    iotaF P (p * q) = iotaF P p * iotaF P q := by
  show reduceC P (iotaH (liftC (p * q)))
      = reduceC P (iotaH (liftC p)) * reduceC P (iotaH (liftC q))
  rw [← reduceC_mul, ← iotaH_mul]
  apply reduceC_iotaH_congr P hι
  apply memN_of_reduceC_eq
  rw [reduceC_liftC, reduceC_mul, reduceC_liftC, reduceC_liftC]

theorem iotaF_step (P : Shape) (hι : IotaStable P) (s : Step) :
    iotaF P (evalStepC P s) = evalStepC P s.inv := by
  show reduceC P (iotaH (liftC (reduceC P (evalStepH s))))
      = reduceC P (evalStepH s.inv)
  rw [iotaC_lift_reduce P hι, iotaH_evalStepH]

/-- **The descended antipodal automorphism.** On an `IotaStable` shape
the ambient `ι` descends to a (rooted, arc-reversing) black-graph
automorphism of `QC P`. -/
def iotaC (P : Shape) (hι : IotaStable P) : BlackAutC P where
  toFun := iotaF P
  invFun := iotaF P
  left_inv := iotaF_invol P hι
  right_inv := iotaF_invol P hι
  map_black := by
    intro p q
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.inv, by rw [iotaF_mul P hι, iotaF_step P hι]⟩
    · rintro ⟨s, hs⟩
      refine ⟨s.inv, ?_⟩
      have hf := congrArg (iotaF P) hs
      rw [iotaF_invol P hι, iotaF_mul P hι, iotaF_step P hι,
        iotaF_invol P hι] at hf
      exact hf

@[simp] theorem iotaC_apply (P : Shape) (hι : IotaStable P) (q : QC P) :
    (iotaC P hι).toFun q = reduceC P (iotaH (liftC q)) := rfl

theorem iotaC_root (P : Shape) (hι : IotaStable P) :
    (iotaC P hι).IsRooted := iotaF_one P

theorem iotaC_step (P : Shape) (hι : IotaStable P) (s : Step) :
    (iotaC P hι).toFun (evalStepC P s) = evalStepC P s.inv :=
  iotaF_step P hι s

/-- `iotaC` is a group automorphism (validation invariant: it is the
genuine descended antipodal, not merely a graph permutation). -/
theorem iotaC_map_mul (P : Shape) (hι : IotaStable P) (p q : QC P) :
    (iotaC P hι).toFun (p * q)
      = (iotaC P hι).toFun p * (iotaC P hι).toFun q :=
  iotaF_mul P hι p q

/-- `iotaC` fixes the root and reverses the base arc `a ↦ a⁻¹`. -/
theorem iotaC_reverses_base_arc (P : Shape) (hι : IotaStable P) :
    (iotaC P hι).toFun 1 = 1 ∧
      (iotaC P hι).toFun (evalStepC P Step.Ap) = evalStepC P Step.Am :=
  ⟨iotaF_one P, iotaF_step P hι Step.Ap⟩

end QC

end Census
