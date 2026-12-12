import Extraspecial.HalfTransitive

/-!
# Extraspecial.Symmetry — index permutations bundled with `sumFinInt` invariance

An `IndexPerm k` is a permutation of the `k` block indices that additionally
carries a proof that precomposing a `Fin k`-indexed integer sum by it leaves the
sum unchanged.  Bundling `sumFinInt_comp` lets us build the identity, inverse,
and composition of such permutations using only the carried invariance field
together with `left_inv`/`right_inv`, without invoking a general
`nodup_finRange`/`List.Perm` theory (which core Lean lacks).
-/

namespace Extraspecial

/-- A permutation of the `k` block indices, bundled with the fact that precomposing a
`Fin k`-indexed sum by it does not change the sum.  (Bundling `sumFinInt_comp` avoids
needing a general `nodup_finRange`/`List.Perm` theory in core Lean.) -/
structure IndexPerm (k : Nat) where
  toFun  : Fin k → Fin k
  invFun : Fin k → Fin k
  left_inv  : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i
  sumFinInt_comp : ∀ f : Fin k → Int, sumFinInt k (fun i => f (toFun i)) = sumFinInt k f

/-- The identity index permutation. -/
def IndexPerm.id (k : Nat) : IndexPerm k where
  toFun := _root_.id
  invFun := _root_.id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  sumFinInt_comp := fun _ => rfl   -- (fun i => f (id i)) is defeq (fun i => f i)

/-- Inverse index permutation. -/
def IndexPerm.symm {k : Nat} (ρ : IndexPerm k) : IndexPerm k where
  toFun := ρ.invFun
  invFun := ρ.toFun
  left_inv := ρ.right_inv
  right_inv := ρ.left_inv
  sumFinInt_comp := fun f => by
    -- want: sumFinInt k (fun i => f (ρ.invFun i)) = sumFinInt k f
    -- apply ρ.sumFinInt_comp to g := (fun i => f (ρ.invFun i)):
    --   sumFinInt k (fun i => g (ρ.toFun i)) = sumFinInt k g
    --   LHS = sumFinInt k (fun i => f (ρ.invFun (ρ.toFun i))) = sumFinInt k (fun i => f i)  [ρ.left_inv]
    -- so sumFinInt k f = sumFinInt k (fun i => f (ρ.invFun i)); take .symm
    have h := ρ.sumFinInt_comp (fun i => f (ρ.invFun i))
    -- h : sumFinInt k (fun i => f (ρ.invFun (ρ.toFun i))) = sumFinInt k (fun i => f (ρ.invFun i))
    rw [show (fun i => f (ρ.invFun (ρ.toFun i))) = (fun i => f i) from
          funext (fun i => by rw [ρ.left_inv])] at h
    exact h.symm

/-- Composition of index permutations (`toFun = ρ ∘ σ`). -/
def IndexPerm.comp {k : Nat} (ρ σ : IndexPerm k) : IndexPerm k where
  toFun := fun i => ρ.toFun (σ.toFun i)
  invFun := fun i => σ.invFun (ρ.invFun i)
  left_inv := fun i => by rw [ρ.left_inv, σ.left_inv]
  right_inv := fun i => by rw [σ.right_inv, ρ.right_inv]
  sumFinInt_comp := fun f => by
    -- sumFinInt k (fun i => f (ρ.toFun (σ.toFun i)))
    --   = sumFinInt k (fun i => (fun j => f (ρ.toFun j)) (σ.toFun i))
    --   = sumFinInt k (fun j => f (ρ.toFun j))   [σ.sumFinInt_comp]
    --   = sumFinInt k f                          [ρ.sumFinInt_comp]
    have h1 := σ.sumFinInt_comp (fun j => f (ρ.toFun j))
    have h2 := ρ.sumFinInt_comp f
    -- chain h1 then h2
    exact h1.trans h2

/-! ## The block-permutation automorphism of the rank-`k` black graph

This is the rank-`k` generalization of the rank-1 cover-descend-automorphism
pattern in `Heisenberg/Swap.lean` (`swapH`/`swapQ`/`swapAut`).  An `IndexPerm k`
`ρ` relabels the `k` blocks.  We define the relabelling `permH` on the integer
cover `H k`, prove it is a homomorphism, descend it to `permX` on `X k n`
(through `reduce`/`lift`), prove it tracks the generators (`A i ↦ A (ρ i)`,
`C i ↦ C (ρ i)`) and the directed steps, and package the whole thing as a
`BlackAut k n` (`blockPermAut`). -/

/-! ### Cover relabelling and its homomorphism property -/

/-- **Block relabelling on the integer cover.**  `permH ρ x` reindexes the
horizontal coordinates of `x` by `ρ.invFun` (so block `i` of the result reads
block `ρ.invFun i` of `x`); the central coordinate is unchanged.  The use of
`invFun` (a covariant relabelling) makes `A i ↦ A (ρ.toFun i)`. -/
def permH {k : Nat} (ρ : IndexPerm k) (x : H k) : H k :=
  ⟨fun i => x.a (ρ.invFun i), fun i => x.c (ρ.invFun i), x.z⟩

/-- **`permH ρ` fixes the identity.**  All coordinates of `1 : H k` are `0`, and
relabelling a constant-`0` function leaves it `0` (the `z` coordinate is also
`0`). -/
theorem permH_one {k : Nat} (ρ : IndexPerm k) : permH ρ (1 : H k) = 1 := by
  apply H.ext
  · rfl
  · rfl
  · rfl

/-- **`permH ρ` is a homomorphism.**  `permH ρ (x · y) = permH ρ x · permH ρ y`.
The `a`/`c` coordinates agree because relabelling commutes with the pointwise
`Int` addition (`funext`).  For the central coordinate, the symplectic sum
`Σ_i x.aᵢ·y.cᵢ` is invariant under reindexing by `ρ.invFun`
(`ρ.symm.sumFinInt_comp`), so both sides have `z`-coordinate
`x.z + y.z + Σ_i x.aᵢ·y.cᵢ`. -/
theorem permH_mul {k : Nat} (ρ : IndexPerm k) (x y : H k) :
    permH ρ (x * y) = permH ρ x * permH ρ y := by
  apply H.ext
  · -- a-coordinate: `fun i => (x.a (ρ.invFun i) + y.a (ρ.invFun i))`
    funext i
    rfl
  · funext i
    rfl
  · -- z-coordinate.
    show (x.z + y.z + sumFinInt k (fun i => x.a i * y.c i))
        = x.z + y.z + sumFinInt k (fun i => x.a (ρ.invFun i) * y.c (ρ.invFun i))
    -- `Σ_i x.aᵢ·y.cᵢ` is invariant under reindexing by `ρ.invFun` (= `ρ.symm.toFun`).
    have hsum : sumFinInt k (fun i => x.a (ρ.invFun i) * y.c (ρ.invFun i))
        = sumFinInt k (fun j => x.a j * y.c j) :=
      ρ.symm.sumFinInt_comp (fun j => x.a j * y.c j)
    rw [hsum]

/-! ### Descent to `X k n` and the relabel characterization -/

/-- **Block relabelling on `X k n`**, defined by descending `permH ρ` through
`reduce`/`lift`. -/
def permX (k n : Nat) [NeZero n] (ρ : IndexPerm k) (x : X k n) : X k n :=
  reduce k n (permH ρ (lift x))

/-- **`permX ρ` is the literal coordinate relabelling.**  `permX ρ x =
⟨fun i => x.a (ρ.invFun i), fun i => x.c (ρ.invFun i), x.z⟩`.  Each horizontal
coordinate of `reduce (permH ρ (lift x))` is `intToFin n` of the integer cast of
a `Fin n` value, which reduces back to that value (`intToFin_coe_val`); the
central carries vanish because each reindexed `(x.aᵢ).val`/`(x.cᵢ).val` has
`ediv n = 0` (`natCast_val_ediv`), so the `z` coordinate is `intToFin n
(x.z.val) = x.z`. -/
theorem permX_eq (k n : Nat) [NeZero n] (ρ : IndexPerm k) (x : X k n) :
    permX k n ρ x = ⟨fun i => x.a (ρ.invFun i), fun i => x.c (ρ.invFun i), x.z⟩ := by
  apply X.ext
  · -- a-coordinate
    funext i
    show intToFin n ((x.a (ρ.invFun i)).val : Int) = x.a (ρ.invFun i)
    exact intToFin_coe_val n (x.a (ρ.invFun i))
  · funext i
    show intToFin n ((x.c (ρ.invFun i)).val : Int) = x.c (ρ.invFun i)
    exact intToFin_coe_val n (x.c (ρ.invFun i))
  · -- z-coordinate: both carry sums are `0`.
    show intToFin n ((x.z.val : Int)
        + sumFinInt k (fun i => ((x.a (ρ.invFun i)).val : Int).ediv (n : Int))
        - sumFinInt k (fun i => ((x.c (ρ.invFun i)).val : Int).ediv (n : Int))) = x.z
    have hza : sumFinInt k (fun i => ((x.a (ρ.invFun i)).val : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun i => natCast_val_ediv n (x.a (ρ.invFun i)))
    have hzc : sumFinInt k (fun i => ((x.c (ρ.invFun i)).val : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun i => natCast_val_ediv n (x.c (ρ.invFun i)))
    rw [hza, hzc, Int.add_zero, Int.sub_zero]
    exact intToFin_coe_val n x.z

/-- **`permX ρ` is `reduce` of `permH ρ`.**  `reduce k n (permH ρ h) = permX k n
ρ (reduce k n h)`.  This is the rank-`k` analogue of the rank-1 `swapQ_reduce`:
it pushes the cover relabelling `permH` through `reduce` onto the descended map
`permX`.  The horizontal coordinates match coordinatewise (both reduce
`h.a (ρ.invFun i)` etc.); the central coordinates agree because the two carry
sums are reindexed by `ρ.invFun`, under which `sumFinInt` is invariant
(`ρ.symm.sumFinInt_comp`). -/
theorem reduce_permH (k n : Nat) [NeZero n] (ρ : IndexPerm k) (h : H k) :
    reduce k n (permH ρ h) = permX k n ρ (reduce k n h) := by
  rw [permX_eq]
  apply X.ext
  · -- a-coordinate: both sides are `intToFin n (h.a (ρ.invFun i))`.
    funext i
    rfl
  · funext i
    rfl
  · -- z-coordinate: the two carry sums are reindexed by `ρ.invFun`.
    show intToFin n (h.z + sumFinInt k (fun i => (h.a (ρ.invFun i)).ediv (n : Int))
          - sumFinInt k (fun i => (h.c (ρ.invFun i)).ediv (n : Int)))
        = (reduce k n h).z
    show intToFin n (h.z + sumFinInt k (fun i => (h.a (ρ.invFun i)).ediv (n : Int))
          - sumFinInt k (fun i => (h.c (ρ.invFun i)).ediv (n : Int)))
        = intToFin n (h.z + sumFinInt k (fun i => (h.a i).ediv (n : Int))
          - sumFinInt k (fun i => (h.c i).ediv (n : Int)))
    have ha : sumFinInt k (fun i => (h.a (ρ.invFun i)).ediv (n : Int))
        = sumFinInt k (fun j => (h.a j).ediv (n : Int)) :=
      ρ.symm.sumFinInt_comp (fun j => (h.a j).ediv (n : Int))
    have hc : sumFinInt k (fun i => (h.c (ρ.invFun i)).ediv (n : Int))
        = sumFinInt k (fun j => (h.c j).ediv (n : Int)) :=
      ρ.symm.sumFinInt_comp (fun j => (h.c j).ediv (n : Int))
    rw [ha, hc]

/-- **`permX ρ` is multiplicative.**  `permX ρ (x · y) = permX ρ x · permX ρ y`.
Round-trip each factor through `lift`/`reduce` (`reduce_lift`), push the product
inside `reduce` (`reduce_mul`), descend the relabelling to the carry-free
`permH ρ` through `reduce_permH`, apply the cover homomorphism identity
(`permH_mul`), then climb back out (`reduce_mul`, `reduce_permH`).  Mirrors the
rank-1 `swapQ_mul` transport. -/
theorem permX_mul (k n : Nat) [NeZero n] (ρ : IndexPerm k) (x y : X k n) :
    permX k n ρ (x * y) = permX k n ρ x * permX k n ρ y := by
  calc permX k n ρ (x * y)
      = permX k n ρ (reduce k n (lift x) * reduce k n (lift y)) := by
        rw [reduce_lift, reduce_lift]
    _ = permX k n ρ (reduce k n (lift x * lift y)) := by rw [reduce_mul]
    _ = reduce k n (permH ρ (lift x * lift y)) := (reduce_permH k n ρ _).symm
    _ = reduce k n (permH ρ (lift x) * permH ρ (lift y)) := by rw [permH_mul]
    _ = reduce k n (permH ρ (lift x)) * reduce k n (permH ρ (lift y)) := reduce_mul k n _ _
    _ = permX k n ρ (reduce k n (lift x)) * permX k n ρ (reduce k n (lift y)) := by
        rw [reduce_permH, reduce_permH]
    _ = permX k n ρ x * permX k n ρ y := by rw [reduce_lift, reduce_lift]

/-- **`permX ρ` fixes the identity.**  `permX ρ 1 = reduce (permH ρ (lift 1))`;
`lift 1 = 1`, `permH ρ 1 = 1` (`permH_one`), `reduce 1 = 1` (`reduce_one`). -/
theorem permX_one (k n : Nat) [NeZero n] (ρ : IndexPerm k) : permX k n ρ (1 : X k n) = 1 := by
  rw [permX_eq]
  apply X.ext
  · rfl
  · rfl
  · rfl

/-! ### Generator images -/

/-- **`permX ρ` sends `A i` to `A (ρ.toFun i)`.**  Via `permX_eq`, the `a`
coordinate is `fun j => single i 1 (ρ.invFun j)`, which equals `single (ρ.toFun
i) 1` because `ρ.invFun j = i ↔ j = ρ.toFun i` (`ρ.right_inv`/`ρ.left_inv`); the
`c` and `z` coordinates are `0`. -/
theorem permX_A (k n : Nat) [NeZero n] (ρ : IndexPerm k) (i : Fin k) :
    permX k n ρ (A i) = A (ρ.toFun i) := by
  rw [permX_eq]
  apply X.ext
  · -- a-coordinate: `fun j => single i 1 (ρ.invFun j) = single (ρ.toFun i) 1`
    funext j
    show single i (1 : Fin n) (ρ.invFun j) = single (ρ.toFun i) (1 : Fin n) j
    unfold single
    by_cases hj : j = ρ.toFun i
    · -- then `ρ.invFun j = i`
      have : ρ.invFun j = i := by rw [hj, ρ.left_inv]
      rw [if_pos this, if_pos hj]
    · -- then `ρ.invFun j ≠ i`
      have hne : ρ.invFun j ≠ i := by
        intro hc
        apply hj
        rw [← ρ.right_inv j, hc]
      rw [if_neg hne, if_neg hj]
  · -- c-coordinate: `(A i).c = fun _ => 0`
    funext j
    rfl
  · -- z-coordinate: `(A i).z = 0`
    rfl

/-- **`permX ρ` sends `C i` to `C (ρ.toFun i)`.**  Same as `permX_A` with the
roles of the `a` and `c` coordinates exchanged. -/
theorem permX_C (k n : Nat) [NeZero n] (ρ : IndexPerm k) (i : Fin k) :
    permX k n ρ (C i) = C (ρ.toFun i) := by
  rw [permX_eq]
  apply X.ext
  · funext j
    rfl
  · -- c-coordinate: `fun j => single i 1 (ρ.invFun j) = single (ρ.toFun i) 1`
    funext j
    show single i (1 : Fin n) (ρ.invFun j) = single (ρ.toFun i) (1 : Fin n) j
    unfold single
    by_cases hj : j = ρ.toFun i
    · have : ρ.invFun j = i := by rw [hj, ρ.left_inv]
      rw [if_pos this, if_pos hj]
    · have hne : ρ.invFun j ≠ i := by
        intro hc
        apply hj
        rw [← ρ.right_inv j, hc]
      rw [if_neg hne, if_neg hj]
  · rfl

/-- **`permX ρ` preserves inverses.**  `permX ρ (invX y) = invX (permX ρ y)`.
From `permX_mul`/`permX_one`, `permX ρ (invX y) · permX ρ y = permX ρ (invX y ·
y) = permX ρ 1 = 1`, so `permX ρ (invX y)` is a left inverse of `permX ρ y`;
combined with the right-inverse law `mul_invX` it equals `invX (permX ρ y)`. -/
theorem permX_inv (k n : Nat) [NeZero n] (ρ : IndexPerm k) (y : X k n) :
    permX k n ρ (invX k n y) = invX k n (permX k n ρ y) := by
  have hleft : permX k n ρ (invX k n y) * permX k n ρ y = 1 := by
    rw [← permX_mul, invX_mul, permX_one]
  calc permX k n ρ (invX k n y)
      = permX k n ρ (invX k n y) * (1 : X k n) := by rw [mul_one_X]
    _ = permX k n ρ (invX k n y) * (permX k n ρ y * invX k n (permX k n ρ y)) := by
        rw [mul_invX]
    _ = (permX k n ρ (invX k n y) * permX k n ρ y) * invX k n (permX k n ρ y) := by
        rw [mul_assoc_X]
    _ = (1 : X k n) * invX k n (permX k n ρ y) := by rw [hleft]
    _ = invX k n (permX k n ρ y) := by rw [one_mul_X]

/-! ### Step relabelling and step images -/

/-- **The step-level relabelling** induced by `ρ`: each directed generator
symbol has its block index pushed forward by `ρ.toFun`. -/
def relabelStep {k : Nat} (ρ : IndexPerm k) : Step k → Step k
  | Step.Ap i => Step.Ap (ρ.toFun i)
  | Step.Am i => Step.Am (ρ.toFun i)
  | Step.Cp i => Step.Cp (ρ.toFun i)
  | Step.Cm i => Step.Cm (ρ.toFun i)

/-- **`permX ρ` intertwines `evalStep` and `relabelStep`.**  `permX ρ (evalStep
s) = evalStep (relabelStep ρ s)` for each step `s`: the positive cases are
`permX_A`/`permX_C`, the negative cases compose those with `permX_inv` (since
`evalStep (Am i) = invX (A i)` etc.). -/
theorem permX_evalStep (k n : Nat) [NeZero n] (ρ : IndexPerm k) (s : Step k) :
    permX k n ρ (evalStep s) = evalStep (relabelStep ρ s) := by
  cases s with
  | Ap i => exact permX_A k n ρ i
  | Am i =>
    show permX k n ρ (invX k n (A i)) = invX k n (A (ρ.toFun i))
    rw [permX_inv, permX_A]
  | Cp i => exact permX_C k n ρ i
  | Cm i =>
    show permX k n ρ (invX k n (C i)) = invX k n (C (ρ.toFun i))
    rw [permX_inv, permX_C]

/-! ### The block-permutation automorphism -/

/-- **`permX ρ.symm` is a left inverse of `permX ρ`.**  `permX ρ.symm (permX ρ x)
= x`.  Apply `permX_eq` to both: the `a`-coordinate at `i` is
`x.a (ρ.invFun (ρ.symm.invFun i)) = x.a (ρ.invFun (ρ.toFun i)) = x.a i`
(`ρ.left_inv`), and likewise for `c`; the `z`-coordinate is unchanged. -/
theorem permX_symm_left (k n : Nat) [NeZero n] (ρ : IndexPerm k) (x : X k n) :
    permX k n ρ.symm (permX k n ρ x) = x := by
  rw [permX_eq, permX_eq]
  apply X.ext
  · funext i
    show x.a (ρ.invFun (ρ.toFun i)) = x.a i
    rw [ρ.left_inv]
  · funext i
    show x.c (ρ.invFun (ρ.toFun i)) = x.c i
    rw [ρ.left_inv]
  · rfl

/-- **`permX ρ` is a left inverse of `permX ρ.symm`.**  `permX ρ (permX ρ.symm x)
= x`.  Symmetric to `permX_symm_left`: the `a`-coordinate at `i` is
`x.a (ρ.symm.invFun (ρ.invFun i)) = x.a (ρ.toFun (ρ.invFun i)) = x.a i`
(`ρ.right_inv`). -/
theorem permX_symm_right (k n : Nat) [NeZero n] (ρ : IndexPerm k) (x : X k n) :
    permX k n ρ (permX k n ρ.symm x) = x := by
  rw [permX_eq, permX_eq]
  apply X.ext
  · funext i
    show x.a (ρ.toFun (ρ.invFun i)) = x.a i
    rw [ρ.right_inv]
  · funext i
    show x.c (ρ.toFun (ρ.invFun i)) = x.c i
    rw [ρ.right_inv]
  · rfl

/-- **`permX ρ` is injective.**  Its left inverse is `permX ρ.symm`
(`permX_symm_left`). -/
theorem permX_injective (k n : Nat) [NeZero n] (ρ : IndexPerm k) {x y : X k n}
    (h : permX k n ρ x = permX k n ρ y) : x = y := by
  calc x = permX k n ρ.symm (permX k n ρ x) := (permX_symm_left k n ρ x).symm
    _ = permX k n ρ.symm (permX k n ρ y) := by rw [h]
    _ = y := permX_symm_left k n ρ y

/-- **`relabelStep ρ` undoes `relabelStep ρ.symm`.**  `relabelStep ρ
(relabelStep ρ.symm s) = s` for each step `s`, by cases plus `ρ.right_inv`
(`ρ.symm.toFun = ρ.invFun`, then `ρ.toFun (ρ.invFun i) = i`). -/
theorem relabelStep_symm_right {k : Nat} (ρ : IndexPerm k) (s : Step k) :
    relabelStep ρ (relabelStep ρ.symm s) = s := by
  cases s with
  | Ap i => show Step.Ap (ρ.toFun (ρ.invFun i)) = Step.Ap i; rw [ρ.right_inv]
  | Am i => show Step.Am (ρ.toFun (ρ.invFun i)) = Step.Am i; rw [ρ.right_inv]
  | Cp i => show Step.Cp (ρ.toFun (ρ.invFun i)) = Step.Cp i; rw [ρ.right_inv]
  | Cm i => show Step.Cm (ρ.toFun (ρ.invFun i)) = Step.Cm i; rw [ρ.right_inv]

/-- **The block-permutation automorphism** of the rank-`k` black graph: the
`BlackAut` whose forward map is `permX ρ` and whose inverse is `permX ρ.symm`.
The two inverse laws are `permX_symm_left`/`permX_symm_right`.  Adjacency
preservation reduces, via `permX_mul` + `permX_evalStep`, to relabelling the
single witnessing step by `relabelStep ρ` (forward); the reverse direction takes
the witness `relabelStep ρ.symm s`, uses `relabelStep_symm_right` to recover `s`,
and closes by `permX` injectivity (`permX_injective`). -/
def blockPermAut (k n : Nat) [NeZero n] (ρ : IndexPerm k) : BlackAut k n where
  toFun := permX k n ρ
  invFun := permX k n ρ.symm
  left_inv := permX_symm_left k n ρ
  right_inv := permX_symm_right k n ρ
  map_black := by
    intro p q
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨relabelStep ρ s, by rw [permX_mul, permX_evalStep]⟩
    · rintro ⟨s, hs⟩
      refine ⟨relabelStep ρ.symm s, ?_⟩
      -- show `q = p * evalStep (relabelStep ρ.symm s)` by `permX ρ`-injectivity.
      apply permX_injective k n ρ
      rw [hs, permX_mul, permX_evalStep, relabelStep_symm_right]

/-! ## A concrete index transposition `moveToZero i`: swap blocks `0` and `i`

Built without any `List.Perm`/`nodup` theory.  The reusable core is
`updateFin`/`sumFinInt_updateFin` (the effect of a single-index update on the
sum), from which `sumFinInt_swapZero` (sum-invariance of the swap-with-zero
relabelling) follows by writing the relabelling as two updates.  `moveToZero i`
packages the swap as an `IndexPerm k`. -/

/-! ### Single-index update and its effect on `sumFinInt` -/

/-- Update the value of `f` at the single index `i` to `v`, leaving the rest
unchanged. -/
def updateFin {k : Nat} (f : Fin k → Int) (i : Fin k) (v : Int) : Fin k → Int :=
  fun j => if j = i then v else f j

/-- **Peel the head off a `sumFinInt`.**  `sumFinInt (k+1) g = g 0 + sumFinInt k
(fun j => g j.succ)`.  Uses the core recursion `List.finRange_succ : finRange
(k+1) = 0 :: (finRange k).map Fin.succ`; after `List.map_cons`/`List.map_map`
the fold's head term is `g 0` and its tail is `sumFinInt k (g ∘ Fin.succ)`. -/
theorem sumFinInt_succ (k : Nat) (g : Fin (k + 1) → Int) :
    sumFinInt (k + 1) g = g 0 + sumFinInt k (fun j => g j.succ) := by
  unfold sumFinInt
  rw [List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map]
  rfl

/-- **Effect of a single-index update on the sum.**  `sumFinInt k (updateFin f i
v) = sumFinInt k f - f i + v`: the sum changes by replacing the `i`-th summand
`f i` with `v`.  Proof by induction on `k`; `k = 0` is vacuous (`Fin 0` empty),
and the `k+1` step splits `i` via `Fin.cases` (head update when `i = 0`, tail
update — handled by the IH — when `i = j.succ`). -/
theorem sumFinInt_updateFin (k : Nat) (f : Fin k → Int) (i : Fin k) (v : Int) :
    sumFinInt k (updateFin f i v) = sumFinInt k f - f i + v := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [sumFinInt_succ k f]
    cases i using Fin.cases with
    | zero =>
      -- `updateFin f 0 v` has head `v`, tail `fun j => f j.succ` (since `j.succ ≠ 0`).
      rw [sumFinInt_succ k (updateFin f 0 v)]
      have hhead : updateFin f 0 v (0 : Fin (k + 1)) = v := by
        show (if (0 : Fin (k + 1)) = 0 then v else f 0) = v
        rw [if_pos rfl]
      have htail :
          (fun j : Fin k => updateFin f 0 v j.succ) = (fun j : Fin k => f j.succ) := by
        funext j
        show (if j.succ = (0 : Fin (k + 1)) then v else f j.succ) = f j.succ
        rw [if_neg (Fin.succ_ne_zero j)]
      rw [hhead, htail]
      omega
    | succ i' =>
      -- head unchanged (`0 ≠ i'.succ`); tail is `updateFin (fun j => f j.succ) i' v`.
      rw [sumFinInt_succ k (updateFin f i'.succ v)]
      have hhead : updateFin f i'.succ v (0 : Fin (k + 1)) = f 0 := by
        show (if (0 : Fin (k + 1)) = i'.succ then v else f 0) = f 0
        rw [if_neg (fun h : (0 : Fin (k + 1)) = i'.succ => Fin.succ_ne_zero i' h.symm)]
      have htail :
          (fun j : Fin k => updateFin f i'.succ v j.succ)
            = updateFin (fun j : Fin k => f j.succ) i' v := by
        funext j
        show (if j.succ = i'.succ then v else f j.succ)
            = (if j = i' then v else f j.succ)
        by_cases hj : j = i'
        · rw [if_pos hj, if_pos (by rw [hj])]
        · rw [if_neg hj, if_neg (fun h => hj (Fin.succ_inj.mp h))]
      rw [hhead, htail, ih (fun j : Fin k => f j.succ) i']
      -- goal is now purely `Int` arithmetic about `f i'.succ`, `f 0` and two sums.
      show f 0 + (sumFinInt k (fun j => f j.succ) - f i'.succ + v)
          = f 0 + sumFinInt k (fun j => f j.succ) - f i'.succ + v
      omega

/-! ### The swap-with-zero relabelling -/

/-- **Swap `0` and `i`, fix everything else.**  `swapZero i` is the map `j ↦ (0
↦ i, i ↦ 0, else j)`.  When `i = 0` this is the identity. -/
def swapZero {k : Nat} [NeZero k] (i j : Fin k) : Fin k :=
  if j = 0 then i else if j = i then 0 else j

/-- `swapZero i 0 = i`. -/
theorem swapZero_zero {k : Nat} [NeZero k] (i : Fin k) : swapZero i 0 = i := by
  show (if (0 : Fin k) = 0 then i else _) = i
  rw [if_pos rfl]

/-- `swapZero i i = 0`.  (Handles `i = 0` and `i ≠ 0` uniformly: if `i = 0` the
first branch gives `i = 0`; otherwise the first branch fails and the second
`if i = i` succeeds.) -/
theorem swapZero_at_i {k : Nat} [NeZero k] (i : Fin k) : swapZero i i = 0 := by
  show (if i = 0 then i else if i = i then (0 : Fin k) else i) = 0
  by_cases hi : i = 0
  · rw [if_pos hi]; exact hi
  · rw [if_neg hi, if_pos rfl]

/-- `swapZero i` is an involution.  Case split on `j = 0`, `j = i`, else. -/
theorem swapZero_involutive {k : Nat} [NeZero k] (i j : Fin k) :
    swapZero i (swapZero i j) = j := by
  by_cases hi : i = 0
  · -- `swapZero 0` is the identity.
    subst hi
    show swapZero (0 : Fin k) (if j = 0 then 0 else if j = 0 then 0 else j) = j
    by_cases hj : j = 0
    · rw [if_pos hj]; rw [swapZero_zero]; exact hj.symm
    · rw [if_neg hj, if_neg hj]
      show (if j = 0 then (0 : Fin k) else if j = 0 then 0 else j) = j
      rw [if_neg hj, if_neg hj]
  · by_cases hj0 : j = 0
    · -- `swapZero i 0 = i`, then `swapZero i i = 0 = j`.
      subst hj0
      rw [swapZero_zero, swapZero_at_i]
    · by_cases hji : j = i
      · -- `swapZero i i = 0`, then `swapZero i 0 = i = j`.
        subst hji
        rw [swapZero_at_i, swapZero_zero]
      · -- `swapZero i j = j` (j ∉ {0, i}); apply again, still `j`.
        have h1 : swapZero i j = j := by
          show (if j = 0 then i else if j = i then (0 : Fin k) else j) = j
          rw [if_neg hj0, if_neg hji]
        rw [h1]
        show (if j = 0 then i else if j = i then (0 : Fin k) else j) = j
        rw [if_neg hj0, if_neg hji]

/-! ### Sum-invariance of the swap -/

/-- **`sumFinInt` is invariant under `swapZero i`.**  `sumFinInt k (fun j => f
(swapZero i j)) = sumFinInt k f`.  For `i = 0` the relabelling is the identity;
for `i ≠ 0` it equals `updateFin (updateFin f 0 (f i)) i (f 0)` (set index `0` to
`f i`, then index `i` to `f 0`), and two applications of `sumFinInt_updateFin`
close it by `Int` arithmetic. -/
theorem sumFinInt_swapZero {k : Nat} [NeZero k] (i : Fin k) (f : Fin k → Int) :
    sumFinInt k (fun j => f (swapZero i j)) = sumFinInt k f := by
  by_cases hi : i = 0
  · -- `swapZero 0 j = j`, so the relabelled function is `f` itself.
    subst hi
    have hid : (fun j => f (swapZero (0 : Fin k) j)) = f := by
      funext j
      show f (if j = 0 then 0 else if j = 0 then 0 else j) = f j
      by_cases hj : j = 0
      · rw [if_pos hj, hj]
      · rw [if_neg hj, if_neg hj]
    rw [hid]
  · -- For `i ≠ 0`: the relabelling is two single-index updates.
    have hfun :
        (fun j => f (swapZero i j))
          = updateFin (updateFin f 0 (f i)) i (f 0) := by
      funext j
      show f (if j = 0 then i else if j = i then (0 : Fin k) else j)
          = updateFin (updateFin f 0 (f i)) i (f 0) j
      show f (if j = 0 then i else if j = i then (0 : Fin k) else j)
          = (if j = i then f 0
             else (if j = 0 then f i else f j))
      by_cases hj0 : j = 0
      · -- `j = 0`: LHS `f i`; RHS `if 0 = i then f 0 else (if 0 = 0 then f i ..) = f i`.
        have hne : ¬ (j = i) := by
          intro h
          apply hi
          rw [← h, hj0]
        rw [if_pos hj0, if_neg hne, if_pos hj0]
      · by_cases hji : j = i
        · -- `j = i`: LHS `f 0`; RHS `if i = i then f 0`.
          rw [if_neg hj0, if_pos hji, if_pos hji]
        · -- else LHS `f j`; RHS `if j = i (no) then .. else if j = 0 (no) then .. = f j`.
          rw [if_neg hj0, if_neg hji, if_neg hji, if_neg hj0]
    rw [hfun, sumFinInt_updateFin, sumFinInt_updateFin]
    -- inner `(updateFin f 0 (f i)) i = f i` since `i ≠ 0`.
    have hinner : updateFin f 0 (f i) i = f i := by
      show (if i = 0 then f i else f i) = f i
      rw [if_neg hi]
    rw [hinner]
    -- goal: sumFinInt f - f 0 + f i - f i + f 0 = sumFinInt f
    omega

/-! ### The `moveToZero` index permutation -/

/-- **The transposition `(0 i)` as an `IndexPerm k`.**  Forward and inverse maps
are both `swapZero i` (it is its own inverse); sum-invariance is
`sumFinInt_swapZero i`. -/
def moveToZero {k : Nat} [NeZero k] (i : Fin k) : IndexPerm k where
  toFun := swapZero i
  invFun := swapZero i
  left_inv := swapZero_involutive i
  right_inv := swapZero_involutive i
  sumFinInt_comp := sumFinInt_swapZero i

/-- `moveToZero i` sends index `i` to `0`. -/
theorem moveToZero_toFun_i {k : Nat} [NeZero k] (i : Fin k) :
    (moveToZero i).toFun i = 0 := swapZero_at_i i

/-- `moveToZero i` sends index `0` to `i`. -/
theorem moveToZero_toFun_zero {k : Nat} [NeZero k] (i : Fin k) :
    (moveToZero i).toFun 0 = i := swapZero_zero i

/-! ## The global `a ↔ c` swap automorphism of the rank-`k` black graph

This is the rank-`k` generalization of the rank-1 `a ↔ c` swap in
`Heisenberg/Swap.lean` (`swapH`/`swapQ`/`swapAut`), built with the same
cover-descend-automorphism pattern used for `blockPermAut` above.  The cover-level
swap `swapH` exchanges the `a` and `c` coordinate vectors wholesale and sends the
central coordinate `z` to `Σ_i a_i·c_i − z`; we prove it is a homomorphism and an
involution, descend it to `swapX` on `X k n` (through `reduce`/`lift`), prove it
sends `A i ↦ C i` and `C i ↦ A i` and intertwines the directed steps via the
step-level swap `swapStep`, and package the whole thing as a `BlackAut k n`
(`globalSwapAut`). -/

/-! ### Cover-level swap, its homomorphism property, and involutivity -/

/-- **The carry-free `a ↔ c` swap on the integer cover `H k`.**  `swapH x`
exchanges the `a` and `c` coordinate vectors and sends the central coordinate to
`Σ_i a_i·c_i − z`.  (Carry-free analogue of the rank-1 `Heisenberg.H.swapH`.) -/
def swapH {k : Nat} (x : H k) : H k :=
  ⟨x.c, x.a, sumFinInt k (fun i => x.a i * x.c i) - x.z⟩

/-- **`swapH` fixes the identity.**  `1 : H k` has all-zero coordinates; the
swapped `a`/`c` are still `0`, and the central coordinate is `Σ_i 0·0 − 0 = 0`. -/
theorem swapH_one {k : Nat} : swapH (1 : H k) = 1 := by
  apply H.ext
  · rfl
  · rfl
  · show sumFinInt k (fun i => (0 : Int) * 0) - 0 = 0
    rw [sumFinInt_eq_zero (fun _ => by rw [Int.mul_zero]), Int.sub_zero]

/-- **`swapH` is a homomorphism.**  `swapH (x · y) = swapH x · swapH y`.  The
`a`/`c` coordinates agree because `swapH` swaps them and the pointwise `Int`
addition is symmetric.  For the central coordinate, the left side expands
`Σ_i (x.aᵢ+y.aᵢ)(x.cᵢ+y.cᵢ) − (x.z+y.z+Σ_i x.aᵢ·y.cᵢ)` and the right side is
`(Σ_i x.aᵢx.cᵢ − x.z) + (Σ_i y.aᵢy.cᵢ − y.z) + Σ_i x.cᵢ·y.aᵢ`; expanding the
product with `Int.add_mul`/`Int.mul_add`, splitting the sum (`sumFinInt_add`),
collapsing the cross term `x.cᵢ·y.aᵢ = y.aᵢ·x.cᵢ` (`Int.mul_comm`), and
`generalize`-ing the five sums makes the identity linear; `omega` closes it. -/
theorem swapH_mul {k : Nat} (x y : H k) : swapH (x * y) = swapH x * swapH y := by
  apply H.ext
  · funext i
    rfl
  · funext i
    rfl
  · show sumFinInt k (fun i => (x.a i + y.a i) * (x.c i + y.c i))
          - (x.z + y.z + sumFinInt k (fun i => x.a i * y.c i))
        = (sumFinInt k (fun i => x.a i * x.c i) - x.z)
          + (sumFinInt k (fun i => y.a i * y.c i) - y.z)
          + sumFinInt k (fun i => x.c i * y.a i)
    -- Expand the left product-sum into four pieces.
    have hexp : sumFinInt k (fun i => (x.a i + y.a i) * (x.c i + y.c i))
        = sumFinInt k (fun i => x.a i * x.c i)
          + sumFinInt k (fun i => x.a i * y.c i)
          + sumFinInt k (fun i => y.a i * x.c i)
          + sumFinInt k (fun i => y.a i * y.c i) := by
      rw [show (fun i => (x.a i + y.a i) * (x.c i + y.c i))
            = (fun i => (x.a i * x.c i + x.a i * y.c i)
                + (y.a i * x.c i + y.a i * y.c i)) from
          funext (fun i => by
            rw [Int.add_mul, Int.mul_add, Int.mul_add])]
      rw [sumFinInt_add, sumFinInt_add, sumFinInt_add]
      generalize sumFinInt k (fun i => x.a i * x.c i) = sxx
      generalize sumFinInt k (fun i => x.a i * y.c i) = sxy
      generalize sumFinInt k (fun i => y.a i * x.c i) = syx
      generalize sumFinInt k (fun i => y.a i * y.c i) = syy
      omega
    -- The cross term `Σ x.cᵢ·y.aᵢ` matches `Σ y.aᵢ·x.cᵢ` by `Int.mul_comm`.
    have hcross : sumFinInt k (fun i => x.c i * y.a i)
        = sumFinInt k (fun i => y.a i * x.c i) :=
      sumFinInt_congr k (fun i => Int.mul_comm (x.c i) (y.a i))
    rw [hexp, hcross]
    generalize sumFinInt k (fun i => x.a i * x.c i) = sxx
    generalize sumFinInt k (fun i => x.a i * y.c i) = sxy
    generalize sumFinInt k (fun i => y.a i * x.c i) = syx
    generalize sumFinInt k (fun i => y.a i * y.c i) = syy
    omega

/-- **`swapH` is an involution.**  `swapH (swapH x) = x`.  The `a`/`c`
coordinates swap back (`rfl`).  The central coordinate is
`Σ_i x.cᵢ·x.aᵢ − (Σ_i x.aᵢ·x.cᵢ − x.z)`; rewriting `Σ_i x.cᵢ·x.aᵢ = Σ_i x.aᵢ·x.cᵢ`
(`Int.mul_comm`) and generalizing the sum leaves a linear identity that `omega`
closes. -/
theorem swapH_involutive {k : Nat} (x : H k) : swapH (swapH x) = x := by
  apply H.ext
  · rfl
  · rfl
  · show sumFinInt k (fun i => x.c i * x.a i) - (sumFinInt k (fun i => x.a i * x.c i) - x.z)
        = x.z
    have hc : sumFinInt k (fun i => x.c i * x.a i) = sumFinInt k (fun i => x.a i * x.c i) :=
      sumFinInt_congr k (fun i => Int.mul_comm (x.c i) (x.a i))
    rw [hc]
    generalize sumFinInt k (fun i => x.a i * x.c i) = s
    omega

/-! ### Descent to `X k n` and the swap characterization -/

/-- **`intToFin` depends only on the residue mod `n`.**  If `m ≡ m' (mod n)` then
`intToFin n m = intToFin n m'`.  (Both `.val`s equal `(· emod n).toNat`.) -/
theorem intToFin_emod_eq (n : Nat) [NeZero n] {m m' : Int} (h : m.emod n = m'.emod n) :
    intToFin n m = intToFin n m' := by
  apply Fin.ext
  rw [intToFin_val, intToFin_val, h]

/-- **The global swap on `X k n`**, defined by descending the cover-level swap
`swapH` through `reduce`/`lift`. -/
def swapX (k n : Nat) [NeZero n] (x : X k n) : X k n :=
  reduce k n (swapH (lift x))

/-- **`swapX` is the explicit coordinate swap with a reduced central
coordinate.**  `swapX x = ⟨x.c, x.a, intToFin n (Σ_i (x.aᵢ).val·(x.cᵢ).val −
(x.z).val)⟩`.  The `a`/`c` coordinates come from `intToFin_coe_val` (each
horizontal coordinate of `reduce (swapH (lift x))` is `intToFin n` of an
`Int`-cast `Fin n` value); the two carry sums in the central coordinate vanish
because each `((x.aᵢ).val : Int)`/`((x.cᵢ).val : Int)` has `ediv n = 0`
(`natCast_val_ediv`), leaving `intToFin n (Σ_i (x.aᵢ).val·(x.cᵢ).val − (x.z).val)`. -/
theorem swapX_eq (k n : Nat) [NeZero n] (x : X k n) :
    swapX k n x
      = ⟨x.c, x.a,
         intToFin n (sumFinInt k (fun i => ((x.a i).val : Int) * ((x.c i).val : Int))
            - ((x.z).val : Int))⟩ := by
  apply X.ext
  · -- a-coordinate: `intToFin n ((lift x).c i) = intToFin n ((x.c i).val) = x.c i`
    funext i
    show intToFin n ((x.c i).val : Int) = x.c i
    exact intToFin_coe_val n (x.c i)
  · funext i
    show intToFin n ((x.a i).val : Int) = x.a i
    exact intToFin_coe_val n (x.a i)
  · -- z-coordinate: the two `ediv` carry sums (on lifted coordinates) vanish.
    show intToFin n ((sumFinInt k (fun i => ((x.a i).val : Int) * ((x.c i).val : Int))
            - ((x.z).val : Int))
          + sumFinInt k (fun i => ((x.c i).val : Int).ediv (n : Int))
          - sumFinInt k (fun i => ((x.a i).val : Int).ediv (n : Int)))
        = intToFin n (sumFinInt k (fun i => ((x.a i).val : Int) * ((x.c i).val : Int))
            - ((x.z).val : Int))
    have hzc : sumFinInt k (fun i => ((x.c i).val : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun i => natCast_val_ediv n (x.c i))
    have hza : sumFinInt k (fun i => ((x.a i).val : Int).ediv (n : Int)) = 0 :=
      sumFinInt_eq_zero (fun i => natCast_val_ediv n (x.a i))
    rw [hzc, hza, Int.add_zero, Int.sub_zero]

/-- **`swapX` fixes the identity.**  Via `swapX_eq`, `swapX 1 = ⟨0, 0, intToFin n
(Σ_i 0·0 − 0)⟩ = ⟨0, 0, 0⟩ = 1`. -/
theorem swapX_one (k n : Nat) [NeZero n] : swapX k n (1 : X k n) = 1 := by
  rw [swapX_eq]
  apply X.ext
  · rfl
  · rfl
  · show intToFin n (sumFinInt k (fun i => (((0 : Fin n)).val : Int) * (((0 : Fin n)).val : Int))
            - (((0 : Fin n)).val : Int)) = (0 : Fin n)
    have h0 : ((0 : Fin n).val : Int) = 0 := by rw [Fin.val_zero]; rfl
    rw [h0, sumFinInt_eq_zero (fun _ => by rw [Int.mul_zero]), Int.sub_zero]
    exact intToFin_zero n

/-- **`swapX` is an involution.**  `swapX (swapX x) = x`.  Apply `swapX_eq`
twice: the `a`/`c` coordinates swap back to `x.a`/`x.c`.  For the central
coordinate, write `M := Σ_i (x.aᵢ).val·(x.cᵢ).val − (x.z).val`; the inner swap's
central value is `intToFin n M`, so the outer central coordinate is
`intToFin n (Σ_i (x.cᵢ).val·(x.aᵢ).val − (intToFin n M).val)`.  Modulo `n`,
`Σ_i (x.cᵢ).val·(x.aᵢ).val = Σ_i (x.aᵢ).val·(x.cᵢ).val` (`Int.mul_comm`) and
`(intToFin n M).val ≡ M`, so the argument is `≡ Σ_i (x.aᵢ).val·(x.cᵢ).val − M =
(x.z).val`; hence the result is `intToFin n ((x.z).val) = x.z`. -/
theorem swapX_involutive (k n : Nat) [NeZero n] (x : X k n) :
    swapX k n (swapX k n x) = x := by
  rw [swapX_eq, swapX_eq]
  apply X.ext
  · rfl
  · rfl
  · -- central coordinate
    show intToFin n (sumFinInt k (fun i => ((x.c i).val : Int) * ((x.a i).val : Int))
          - ((intToFin n (sumFinInt k (fun i => ((x.a i).val : Int) * ((x.c i).val : Int))
                - ((x.z).val : Int))).val : Int))
        = x.z
    -- swap the cross product back via `Int.mul_comm`.
    have hcomm : sumFinInt k (fun i => ((x.c i).val : Int) * ((x.a i).val : Int))
        = sumFinInt k (fun i => ((x.a i).val : Int) * ((x.c i).val : Int)) :=
      sumFinInt_congr k (fun i => Int.mul_comm _ _)
    rw [hcomm]
    -- Show `(intToFin n (S - (intToFin n (S - z.val)).val)).val = (x.z).val` and
    -- conclude by `Fin.ext`; `intToFin_val_eq_of_emod` reduces this to the mod-`n`
    -- congruence `(S - (intToFin n (S - z.val)).val) ≡ (x.z).val`.
    apply Fin.ext
    show (intToFin n (sumFinInt k (fun i => ((x.a i).val : Int) * ((x.c i).val : Int))
          - ((intToFin n (sumFinInt k (fun i => ((x.a i).val : Int) * ((x.c i).val : Int))
                - ((x.z).val : Int))).val : Int))).val
        = (x.z).val
    apply intToFin_val_eq_of_emod
    generalize hM : sumFinInt k (fun i => ((x.a i).val : Int) * ((x.c i).val : Int)) = M
    -- `(intToFin n (M - z.val)).val ≡ (M - z.val) (mod n)`.
    rw [intToFin_val_int]
    -- goal (in `%` notation): `(M - (M - z.val) % n) % n = z.val`.
    show (M - (M - ((x.z).val : Int)) % n) % (n : Int) = ((x.z).val : Int)
    -- Decompose `(M - z.val) % n = (M - z.val) - n*q`, then the outer arg is `z.val + n*q`.
    have hmm : (M - ((x.z).val : Int)) % (n : Int)
        = (M - ((x.z).val : Int)) - (n : Int) * ((M - ((x.z).val : Int)) / (n : Int)) := by
      have := Int.emod_add_mul_ediv (M - ((x.z).val : Int)) (n : Int)
      omega
    rw [hmm]
    generalize (M - ((x.z).val : Int)) / (n : Int) = q
    have hfac : M - (M - ((x.z).val : Int) - (n : Int) * q) = ((x.z).val : Int) + (n : Int) * q := by
      omega
    rw [hfac, Int.add_mul_emod_self_left]
    -- `z.val < n` so `z.val % n = z.val`.
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (x.z).isLt)

/-- **The product-sum is invariant mod `n` under reducing each factor.**
`(Σ_i (aᵢ emod n)·(cᵢ emod n)) % n = (Σ_i aᵢ·cᵢ) % n`.  Push `emod` through the
sum (`sumFinInt_emod`), collapse each `(aᵢ%n)·(cᵢ%n) % n = aᵢ·cᵢ % n`
(`Int.mul_emod`), then pull `emod` back out.  Used to descend the swap's central
product term through `reduce`. -/
theorem sumFinInt_mul_emod (k n : Nat) (a c : Fin k → Int) :
    (sumFinInt k (fun i => (a i).emod n * (c i).emod n)) % (n : Int)
      = (sumFinInt k (fun i => a i * c i)) % (n : Int) := by
  rw [sumFinInt_emod k n (fun i => (a i).emod n * (c i).emod n)]
  rw [sumFinInt_emod k n (fun i => a i * c i)]
  congr 1
  apply sumFinInt_congr
  intro i
  -- `((a i % n) * (c i % n)) % n = (a i * c i) % n`
  show ((a i).emod n * (c i).emod n).emod n = (a i * c i).emod n
  exact (Int.mul_emod (a i) (c i) n).symm

/-- **`swapX` is `reduce` of `swapH`.**  `reduce k n (swapH h) = swapX k n
(reduce k n h)`.  The rank-`k` analogue of the rank-1 `swapQ_reduce`: it pushes
the cover swap `swapH` through `reduce` onto the descended map `swapX`.  The
`a`/`c` coordinates match coordinatewise (`reduce (swapH h)` reads `h.c`/`h.a`,
and via `swapX_eq` so does `swapX (reduce h)`).  For the central coordinate both
sides are `intToFin n` of integers that are congruent mod `n`: the left argument
is `(Σ_i h.aᵢ·h.cᵢ − h.z) + Σ_i (h.cᵢ).ediv n − Σ_i (h.aᵢ).ediv n`, and the right
argument is `Σ_i (h.aᵢ emod n)·(h.cᵢ emod n) − (h.z + Σ_i (h.aᵢ).ediv n − Σ_i
(h.cᵢ).ediv n) emod n`.  The product term reduces mod `n` to `Σ_i h.aᵢ·h.cᵢ`
(`sumFinInt_mul_emod`), the `intToFin`'d central value reduces to `h.z + Σ aᵢ−Σ cᵢ`
carries, and the two `ediv` carry sums change sign roles — the difference is `n`
times an integer, closed by `Int.add_mul_emod_self_left`. -/
theorem reduce_swapH (k n : Nat) [NeZero n] (h : H k) :
    reduce k n (swapH h) = swapX k n (reduce k n h) := by
  rw [swapX_eq]
  apply X.ext
  · -- a-coordinate: both `intToFin n (h.c i)`.
    funext i
    rfl
  · funext i
    rfl
  · -- z-coordinate: both `intToFin n` of mod-`n`-congruent integers.
    show intToFin n ((sumFinInt k (fun i => h.a i * h.c i) - h.z)
            + sumFinInt k (fun i => (h.c i).ediv n)
            - sumFinInt k (fun i => (h.a i).ediv n))
        = intToFin n (sumFinInt k
              (fun i => ((intToFin n (h.a i)).val : Int) * ((intToFin n (h.c i)).val : Int))
            - ((intToFin n (h.z + sumFinInt k (fun i => (h.a i).ediv n)
                  - sumFinInt k (fun i => (h.c i).ediv n))).val : Int))
    apply intToFin_emod_eq
    -- Replace the reduced factors / central value by their `emod`s.
    rw [show (fun i => ((intToFin n (h.a i)).val : Int) * ((intToFin n (h.c i)).val : Int))
          = (fun i => (h.a i).emod n * (h.c i).emod n) from
        funext (fun i => by rw [intToFin_val_int, intToFin_val_int])]
    rw [intToFin_val_int]
    -- Now relate the two `% n` expressions.
    generalize hSxa : sumFinInt k (fun i => (h.a i).ediv (n : Int)) = Sxa
    generalize hSxc : sumFinInt k (fun i => (h.c i).ediv (n : Int)) = Sxc
    generalize hP : sumFinInt k (fun i => h.a i * h.c i) = P
    -- LHS arg `(P - h.z) + Sxc - Sxa`; RHS arg `Σ(aᵢ%n)(cᵢ%n) - (h.z + Sxa - Sxc) % n`.
    show ((P - h.z) + Sxc - Sxa).emod n
        = (sumFinInt k (fun i => (h.a i).emod n * (h.c i).emod n)
            - (h.z + Sxa - Sxc).emod n).emod n
    -- `Σ(aᵢ%n)(cᵢ%n) ≡ P (mod n)`.
    have hprod : (sumFinInt k (fun i => (h.a i).emod n * (h.c i).emod n)) % (n : Int)
        = P % (n : Int) := by
      rw [← hP]; exact sumFinInt_mul_emod k n h.a h.c
    -- The two arguments differ by a multiple of `n`, so their `% n` agree.
    show ((P - h.z) + Sxc - Sxa) % (n : Int)
        = (sumFinInt k (fun i => (h.a i).emod n * (h.c i).emod n)
            - (h.z + Sxa - Sxc) % n) % (n : Int)
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    -- It suffices that `n` divides the difference.
    apply Int.emod_eq_zero_of_dvd
    -- Difference splits as `(P - Σprod) + ((h.z+Sxa-Sxc)%n - (h.z+Sxa-Sxc))`,
    -- both `n`-divisible.  Name the reduced product sum `sp`.
    have hd1 : (n : Int) ∣ (P - sumFinInt k (fun i => (h.a i).emod n * (h.c i).emod n)) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hprod, Int.sub_self, Int.zero_emod]
    have hd2 : (n : Int) ∣ ((h.z + Sxa - Sxc) % n - (h.z + Sxa - Sxc)) := by
      refine ⟨-((h.z + Sxa - Sxc) / (n : Int)), ?_⟩
      have := Int.emod_add_mul_ediv (h.z + Sxa - Sxc) (n : Int)
      rw [Int.mul_neg]; omega
    generalize hsp : sumFinInt k (fun i => (h.a i).emod n * (h.c i).emod n) = sp at hd1 ⊢
    have hsplit : ((P - h.z) + Sxc - Sxa) - (sp - (h.z + Sxa - Sxc) % n)
        = (P - sp) + ((h.z + Sxa - Sxc) % n - (h.z + Sxa - Sxc)) := by omega
    rw [hsplit]
    exact Int.dvd_add hd1 hd2

/-- **`swapX` is multiplicative.**  `swapX (x · y) = swapX x · swapX y`.
Round-trip each factor through `lift`/`reduce` (`reduce_lift`), push the product
inside `reduce` (`reduce_mul`), descend the swap to the carry-free `swapH`
(`reduce_swapH`), apply the cover homomorphism identity (`swapH_mul`), then climb
back out (`reduce_mul`, `reduce_swapH`).  Mirrors the block-permutation
`permX_mul` transport. -/
theorem swapX_mul (k n : Nat) [NeZero n] (x y : X k n) :
    swapX k n (x * y) = swapX k n x * swapX k n y := by
  calc swapX k n (x * y)
      = swapX k n (reduce k n (lift x) * reduce k n (lift y)) := by
        rw [reduce_lift, reduce_lift]
    _ = swapX k n (reduce k n (lift x * lift y)) := by rw [reduce_mul]
    _ = reduce k n (swapH (lift x * lift y)) := (reduce_swapH k n _).symm
    _ = reduce k n (swapH (lift x) * swapH (lift y)) := by rw [swapH_mul]
    _ = reduce k n (swapH (lift x)) * reduce k n (swapH (lift y)) := reduce_mul k n _ _
    _ = swapX k n (reduce k n (lift x)) * swapX k n (reduce k n (lift y)) := by
        rw [reduce_swapH, reduce_swapH]
    _ = swapX k n x * swapX k n y := by rw [reduce_lift, reduce_lift]

/-- **`swapX` preserves inverses.**  `swapX (invX y) = invX (swapX y)`.  From
`swapX_mul`/`swapX_one`, `swapX (invX y) · swapX y = swapX (invX y · y) = swapX 1
= 1`, so `swapX (invX y)` is a left inverse of `swapX y`; combined with the
right-inverse law `mul_invX` it equals `invX (swapX y)`.  (Same shape as
`permX_inv`.) -/
theorem swapX_inv (k n : Nat) [NeZero n] (y : X k n) :
    swapX k n (invX k n y) = invX k n (swapX k n y) := by
  have hleft : swapX k n (invX k n y) * swapX k n y = 1 := by
    rw [← swapX_mul, invX_mul, swapX_one]
  calc swapX k n (invX k n y)
      = swapX k n (invX k n y) * (1 : X k n) := by rw [mul_one_X]
    _ = swapX k n (invX k n y) * (swapX k n y * invX k n (swapX k n y)) := by rw [mul_invX]
    _ = (swapX k n (invX k n y) * swapX k n y) * invX k n (swapX k n y) := by rw [mul_assoc_X]
    _ = (1 : X k n) * invX k n (swapX k n y) := by rw [hleft]
    _ = invX k n (swapX k n y) := by rw [one_mul_X]

/-! ### Generator and step images -/

/-- **`swapH` sends `H.A i` to `H.C i`.**  `H.A i = ⟨e_i, 0, 0⟩`, so `swapH (H.A
i) = ⟨0, e_i, Σ_j (e_i)_j·0 − 0⟩ = ⟨0, e_i, 0⟩ = H.C i` (the central sum is `0`,
`sumFinInt_eq_zero`). -/
theorem swapH_HA {k : Nat} (i : Fin k) : swapH (H.A i) = H.C i := by
  apply H.ext
  · rfl
  · rfl
  · show sumFinInt k (fun j => singleI i (1 : Int) j * 0) - 0 = 0
    rw [sumFinInt_eq_zero (fun j => by rw [Int.mul_zero]), Int.sub_zero]

/-- **`swapH` sends `H.C i` to `H.A i`.**  `H.C i = ⟨0, e_i, 0⟩`, so `swapH (H.C
i) = ⟨e_i, 0, Σ_j 0·(e_i)_j − 0⟩ = ⟨e_i, 0, 0⟩ = H.A i` (the central sum is `0`,
`sumFinInt_eq_zero`). -/
theorem swapH_HC {k : Nat} (i : Fin k) : swapH (H.C i) = H.A i := by
  apply H.ext
  · rfl
  · rfl
  · show sumFinInt k (fun j => (0 : Int) * singleI i (1 : Int) j) - 0 = 0
    rw [sumFinInt_eq_zero (fun j => by rw [Int.zero_mul]), Int.sub_zero]

/-- **`swapX` sends `A i` to `C i`.**  Descend the cover identity `swapH (H.A i)
= H.C i` (`swapH_HA`) through `reduce`: `swapX (A i) = swapX (reduce (H.A i))`
(`← reduce_A`) `= reduce (swapH (H.A i))` (`← reduce_swapH`) `= reduce (H.C i)`
(`swapH_HA`) `= C i` (`reduce_C`). -/
theorem swapX_A (k n : Nat) [NeZero n] (i : Fin k) : swapX k n (A i) = C i := by
  rw [← reduce_A k n i, ← reduce_swapH, swapH_HA, reduce_C]

/-- **`swapX` sends `C i` to `A i`.**  Symmetric to `swapX_A`, via `swapH_HC`. -/
theorem swapX_C (k n : Nat) [NeZero n] (i : Fin k) : swapX k n (C i) = A i := by
  rw [← reduce_C k n i, ← reduce_swapH, swapH_HC, reduce_A]

/-- **The step-level swap** induced by the `a ↔ c` exchange: `Ap ↔ Cp`,
`Am ↔ Cm` (block index fixed). -/
def swapStep {k : Nat} : Step k → Step k
  | Step.Ap i => Step.Cp i
  | Step.Am i => Step.Cm i
  | Step.Cp i => Step.Ap i
  | Step.Cm i => Step.Am i

/-- **`swapStep` is an involution.**  Immediate by cases. -/
theorem swapStep_involutive {k : Nat} (s : Step k) : swapStep (swapStep s) = s := by
  cases s <;> rfl

/-- **`swapX` intertwines `evalStep` and `swapStep`.**  `swapX (evalStep s) =
evalStep (swapStep s)` for each step `s`: the positive cases are
`swapX_A`/`swapX_C`, the negative cases compose those with `swapX_inv` (since
`evalStep (Am i) = invX (A i)` etc.). -/
theorem swapX_evalStep (k n : Nat) [NeZero n] (s : Step k) :
    swapX k n (evalStep s) = evalStep (swapStep s) := by
  cases s with
  | Ap i => exact swapX_A k n i
  | Am i =>
    show swapX k n (invX k n (A i)) = invX k n (C i)
    rw [swapX_inv, swapX_A]
  | Cp i => exact swapX_C k n i
  | Cm i =>
    show swapX k n (invX k n (C i)) = invX k n (A i)
    rw [swapX_inv, swapX_C]

/-! ### The global swap automorphism -/

/-- **`swapX` is injective.**  It is its own left inverse (`swapX_involutive`). -/
theorem swapX_injective (k n : Nat) [NeZero n] {x y : X k n}
    (h : swapX k n x = swapX k n y) : x = y := by
  calc x = swapX k n (swapX k n x) := (swapX_involutive k n x).symm
    _ = swapX k n (swapX k n y) := by rw [h]
    _ = y := swapX_involutive k n y

/-- **The global `a ↔ c` swap automorphism** of the rank-`k` black graph: the
`BlackAut` whose forward and inverse maps are both `swapX k n`.  The two-sided
inverse laws are `swapX_involutive`.  Adjacency preservation reduces, via
`swapX_mul` + `swapX_evalStep`, to swapping the single witnessing step by
`swapStep` (forward); the reverse direction takes the witness `swapStep s`, uses
`swapStep_involutive` to recover `s`, and closes by `swapX` injectivity
(`swapX_injective`).  Sends `A i ↦ C i` (`swapX_A`), witnessing a non-trivial
black-graph symmetry exchanging the two horizontal generator families. -/
def globalSwapAut (k n : Nat) [NeZero n] : BlackAut k n where
  toFun := swapX k n
  invFun := swapX k n
  left_inv := swapX_involutive k n
  right_inv := swapX_involutive k n
  map_black := by
    intro p q
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨swapStep s, by rw [swapX_mul, swapX_evalStep]⟩
    · rintro ⟨s, hs⟩
      refine ⟨swapStep s, ?_⟩
      -- show `q = p * evalStep (swapStep s)` by `swapX`-injectivity.
      apply swapX_injective k n
      rw [hs, swapX_mul, swapX_evalStep, swapStep_involutive]

end Extraspecial
