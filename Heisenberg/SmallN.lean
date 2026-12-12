import Heisenberg.Final
import Heisenberg.Swap

/-!
# The cases `n = 1, 2, 4`: arc-transitive

The black graph is arc-transitive (1-transitive), hence not half-transitive.  Vertex- and
edge-transitivity hold for every `n`, so it is enough to give one automorphism swapping `1` and `a`.
(`n = 3` is in `Heisenberg/Three.lean`.)
-/

namespace Heisenberg

namespace Q

/-! ### Arc-transitivity from one edge reversal -/

theorem arcTransitiveBlack_of_swap (n : Nat) [NeZero n]
    (σ : BlackAut n) (h1 : σ.toFun (one n) = a n) (h2 : σ.toFun (a n) = one n) :
    arcTransitiveBlack n := by
  have h0 : blackAdjP n (one n) (a n) := Or.inl (one_mul_Q n (a n)).symm
  have std : ∀ p q : Q n, blackAdjP n p q →
      ∃ φ : BlackAut n, φ.toFun p = one n ∧ φ.toFun q = a n := by
    intro p q h
    obtain ⟨φ, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩ := edge_transitive_black n h h0
    · exact ⟨φ, hp, hq⟩
    · refine ⟨BlackAut.comp n σ φ, ?_, ?_⟩
      · rw [BlackAut.comp_apply, hp, h2]
      · rw [BlackAut.comp_apply, hq, h1]
  intro p q r s hpq hrs
  obtain ⟨φ, hp, hq⟩ := std p q hpq
  obtain ⟨ψ, hr, hs⟩ := std r s hrs
  refine ⟨BlackAut.comp n (BlackAut.inv ψ) φ, ?_, ?_⟩
  · show ψ.invFun (φ.toFun p) = r
    rw [hp, ← hr, ψ.left_inv]
  · show ψ.invFun (φ.toFun q) = s
    rw [hq, ← hs, ψ.left_inv]

/-! ### Finite check of an edge reversal given by a table -/

/-- The map `Q n → Q n` listed by `t`, indexing `(i, j, k)` as `n²i + nj + k`. -/
def ofTable (n : Nat) [NeZero n] (t : List Nat) (x : Q n) : Q n :=
  let v := t.getD (n * n * x.i.val + n * x.j.val + x.k.val) 0
  ⟨Fin.ofNat n (v / (n * n)), Fin.ofNat n (v / n), Fin.ofNat n v⟩

/-- `f` and `g` are mutually inverse and both preserve black adjacency. -/
def checkAut (n : Nat) [NeZero n] (f g : Q n → Q n) : Bool :=
  (allQ n).all (fun x => decide (g (f x) = x) && decide (f (g x) = x))
    && (allQ n).all (fun p => (qBlackNeighbors p).all (fun q =>
          (qBlackNeighbors (f p)).contains (f q) && (qBlackNeighbors (g p)).contains (g q)))

def autOfCheck (n : Nat) [NeZero n] (f g : Q n → Q n) (h : checkAut n f g = true) :
    BlackAut n :=
  have h' : (∀ x : Q n, g (f x) = x ∧ f (g x) = x) ∧
      (∀ p q : Q n, blackAdjP n p q → blackAdjP n (f p) (f q) ∧ blackAdjP n (g p) (g q)) := by
    simp only [checkAut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    refine ⟨fun x => h.1 x (mem_allQ n x), fun p q hpq => ?_⟩
    have := h.2 p (mem_allQ n p) q ((blackAdjP_iff_mem_qBlackNeighbors n p q).1 hpq)
    exact ⟨(qBlackNeighbors_contains_iff_blackAdjP n _ _).1 this.1,
      (qBlackNeighbors_contains_iff_blackAdjP n _ _).1 this.2⟩
  { toFun := f, invFun := g
    left_inv := fun x => (h'.1 x).1
    right_inv := fun x => (h'.1 x).2
    map_black := fun {p q} => ⟨fun hpq => (h'.2 p q hpq).1, fun hpq => by
      have := (h'.2 _ _ hpq).2
      rwa [(h'.1 p).1, (h'.1 q).1] at this⟩ }

/-! ### `n = 4`: the "ghost"

`Q 4` is the census lattice `(4,0,4;4;3,1)`.  Its black graph has a root-fixing automorphism `ρ`
cycling `a → a⁻¹ → c → c⁻¹ → a`, with `ρ² =` the `a ↔ c` swap (found in the June 2026 census;
`notes/M4_XFAMILY_PICTURE.md`).  `ρ` is not induced by a group automorphism permuting the
generators, since it moves `a` to `a⁻¹` but `a⁻¹` to `c`. -/

def ghostTable : List Nat :=
  [ 0, 43,  2, 41, 13, 37, 15, 39, 60, 21, 62, 23, 57, 16, 59, 18,
   51, 27, 49, 25,  9, 35, 11, 33, 44,  5, 46,  7, 54, 28, 52, 30,
   61, 22, 63, 20, 56, 19, 58, 17, 42,  1, 40,  3, 38, 12, 36, 14,
   45,  6, 47,  4, 53, 31, 55, 29, 26, 48, 24, 50, 32,  8, 34, 10]

def ghost : BlackAut 4 :=
  autOfCheck 4 (ofTable 4 ghostTable)
    (fun x => ofTable 4 ghostTable (ofTable 4 ghostTable (ofTable 4 ghostTable x)))
    (by native_decide)

theorem ghost_spec :
    ghost.toFun (one 4) = one 4 ∧
    ghost.toFun (a 4) = inv (a 4) ∧ ghost.toFun (inv (a 4)) = c 4 ∧
    ghost.toFun (c 4) = inv (c 4) ∧ ghost.toFun (inv (c 4)) = a 4 := by
  unfold ghost autOfCheck
  native_decide

theorem ghost_sq (x : Q 4) : ghost.toFun (ghost.toFun x) = swapQ 4 x := by
  have h : (allQ 4).all (fun x =>
      decide (ofTable 4 ghostTable (ofTable 4 ghostTable x) = swapQ 4 x)) = true := by
    native_decide
  exact of_decide_eq_true (List.all_eq_true.1 h x (mem_allQ 4 x))

/-! ### `n = 1, 2, 4`: arc-transitive -/

theorem arcTransitiveBlack_four : arcTransitiveBlack 4 := by
  refine arcTransitiveBlack_of_swap 4 (BlackAut.comp 4 (leftMulAut 4 (a 4)) ghost) ?_ ?_
  · rw [BlackAut.comp_apply, ghost_spec.1]
    exact mul_one_Q 4 (a 4)
  · rw [BlackAut.comp_apply, ghost_spec.2.1]
    show a 4 * inv (a 4) = one 4
    native_decide

theorem arcTransitiveBlack_one : arcTransitiveBlack 1 :=
  arcTransitiveBlack_of_swap 1 (idAut 1) (by native_decide) (by native_decide)

def swap2 : Q 2 → Q 2 := ofTable 2 [4, 5, 6, 7, 0, 1, 2, 3]

theorem arcTransitiveBlack_two : arcTransitiveBlack 2 :=
  arcTransitiveBlack_of_swap 2 (autOfCheck 2 swap2 swap2 (by native_decide))
    (by show swap2 (one 2) = a 2; native_decide)
    (by show swap2 (a 2) = one 2; native_decide)

theorem not_halfTransitiveBlack_one : ¬ halfTransitiveBlack 1 :=
  fun h => h.2.2 arcTransitiveBlack_one

theorem not_halfTransitiveBlack_two : ¬ halfTransitiveBlack 2 :=
  fun h => h.2.2 arcTransitiveBlack_two

theorem not_halfTransitiveBlack_four : ¬ halfTransitiveBlack 4 :=
  fun h => h.2.2 arcTransitiveBlack_four

end Q

end Heisenberg
