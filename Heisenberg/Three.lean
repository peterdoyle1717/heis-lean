import Heisenberg.Final
import Extraspecial.N3Final

/-!
# The case `n = 3`: half-transitive

`Q 3` is `Extraspecial.X 1 3` with the same product and generators, so this follows from
`Extraspecial.halfTransitiveBlack_n3`.

Not imported by the root `Heisenberg`, because `Extraspecial` takes hours to build:
`lake build Heisenberg.Three`.
-/

namespace Heisenberg

namespace Q

/-! ### `n = 3`: `Q 3` is `Extraspecial.X 1 3` -/

def toX (p : Q 3) : Extraspecial.X 1 3 := ⟨fun _ => p.i, fun _ => p.j, p.k⟩

def ofX (x : Extraspecial.X 1 3) : Q 3 := ⟨x.a 0, x.c 0, x.z⟩

theorem ofX_toX (p : Q 3) : ofX (toX p) = p := rfl

theorem toX_ofX (x : Extraspecial.X 1 3) : toX (ofX x) = x := by
  apply Extraspecial.X.ext
  · funext i; rw [Subsingleton.elim i 0]; rfl
  · funext i; rw [Subsingleton.elim i 0]; rfl
  · rfl

theorem toX_mul (p q : Q 3) : toX (p * q) = toX p * toX q := by
  have h1 : ∀ f : Fin 1 → Nat, Extraspecial.sumFin 1 f = f 0 := fun f => by
    show f 0 + 0 = f 0
    rfl
  apply Extraspecial.X.ext
  · rfl
  · rfl
  · apply Fin.ext
    show (p.k.val + q.k.val + p.i.val * q.j.val + (p.i.val + q.i.val) / 3 + 3
          - (p.j.val + q.j.val) / 3) % 3
        = (p.k.val + q.k.val + Extraspecial.sumFin 1 (fun _ => p.i.val * q.j.val)
          + Extraspecial.sumFin 1 (fun _ => (p.i.val + q.i.val) / 3) + 1 * 3
          - Extraspecial.sumFin 1 (fun _ => (p.j.val + q.j.val) / 3)) % 3
    rw [h1, h1, h1]

/-- The generator of `Q 3` matching each generator of `X 1 3`. -/
def genQ : Extraspecial.Step 1 → Q 3
  | .Ap _ => a 3
  | .Am _ => inv (a 3)
  | .Cp _ => c 3
  | .Cm _ => inv (c 3)

theorem toX_genQ (s : Extraspecial.Step 1) : toX (genQ s) = Extraspecial.evalStep s := by
  rw [← toX_ofX (Extraspecial.evalStep s)]
  congr 1
  cases s with
  | Ap i => rw [Subsingleton.elim i 0]; decide
  | Am i => rw [Subsingleton.elim i 0]; decide
  | Cp i => rw [Subsingleton.elim i 0]; decide
  | Cm i => rw [Subsingleton.elim i 0]; decide

theorem blackAdjP_iff_toX (p q : Q 3) :
    blackAdjP 3 p q ↔ Extraspecial.blackAdjP 1 3 (toX p) (toX q) := by
  constructor
  · intro h
    have key : ∀ s, q = p * genQ s → Extraspecial.blackAdjP 1 3 (toX p) (toX q) :=
      fun s hs => ⟨s, by rw [hs, toX_mul, toX_genQ]⟩
    rcases h with h | h | h | h
    · exact key (.Ap 0) h
    · exact key (.Am 0) h
    · exact key (.Cp 0) h
    · exact key (.Cm 0) h
  · rintro ⟨s, hs⟩
    rw [← toX_genQ, ← toX_mul] at hs
    have hq : q = p * genQ s := congrArg ofX hs
    cases s
    · exact Or.inl hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (Or.inl hq))
    · exact Or.inr (Or.inr (Or.inr hq))

theorem blackAdjP_iff_ofX (x y : Extraspecial.X 1 3) :
    Extraspecial.blackAdjP 1 3 x y ↔ blackAdjP 3 (ofX x) (ofX y) := by
  rw [blackAdjP_iff_toX, toX_ofX, toX_ofX]

def autToX (φ : BlackAut 3) : Extraspecial.BlackAut 1 3 where
  toFun x := toX (φ.toFun (ofX x))
  invFun x := toX (φ.invFun (ofX x))
  left_inv x := by rw [ofX_toX, φ.left_inv, toX_ofX]
  right_inv x := by rw [ofX_toX, φ.right_inv, toX_ofX]
  map_black x y := by
    rw [blackAdjP_iff_ofX, ← blackAdjP_iff_toX]
    exact φ.map_black

theorem not_arcTransitiveBlack_three : ¬ arcTransitiveBlack 3 := by
  intro h
  apply (Extraspecial.halfTransitiveBlack_n3 1).2.2
  intro p q r s hpq hrs
  obtain ⟨φ, hp, hq⟩ := h ((blackAdjP_iff_ofX p q).1 hpq) ((blackAdjP_iff_ofX r s).1 hrs)
  refine ⟨autToX φ, ?_, ?_⟩
  · show toX (φ.toFun (ofX p)) = r
    rw [hp, toX_ofX]
  · show toX (φ.toFun (ofX q)) = s
    rw [hq, toX_ofX]

theorem halfTransitiveBlack_three : halfTransitiveBlack 3 :=
  ⟨vertexTransitiveBlack_n 3, edge_transitive_black 3, not_arcTransitiveBlack_three⟩

end Q

end Heisenberg
