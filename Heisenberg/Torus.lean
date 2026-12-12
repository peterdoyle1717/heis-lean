/-
# Heisenberg.Torus — the `(i, j)`-torus `Fin n × Fin n` and the four projection shifts

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` (no
kernel-evaluation tactic).

The `(i, j)`-projection `proj : Q n → Fin n × Fin n` forgets the central
coordinate; its codomain is the discrete torus `Torus n = Fin n × Fin n`.  The
four non-central generators `a n`, `(a n)⁻¹`, `c n`, `(c n)⁻¹` shift `proj`
by a unit step in one of the two torus directions:

  * `· * a n`     advances the first coordinate (`finSucc`),
  * `· * (a n)⁻¹` retards  the first coordinate (`finPred`),
  * `· * c n`     advances the second coordinate (`finSucc`),
  * `· * (c n)⁻¹` retards  the second coordinate (`finPred`).

`finSucc` / `finPred` are the cyclic successor / predecessor on `Fin n`.  The
arithmetic core is `(-1 : Int).emod n = (n : Int) - 1`, used to read off the
`n - 1` coordinate of the inverse generators (mirroring the `Z⁻¹` computation
in `Transfer.lean`).
-/

import Heisenberg.RedFiber

namespace Heisenberg

namespace Q

variable {n : Nat}

/-! ### The discrete torus and its cyclic shifts -/

/-- The discrete torus: the codomain of the `(i, j)`-projection. -/
abbrev Torus (n : Nat) := Fin n × Fin n

/-- Cyclic successor on `Fin n`. -/
def finSucc (n : Nat) [NeZero n] (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ (pos_of_neZero n)⟩

/-- Cyclic predecessor on `Fin n`. -/
def finPred (n : Nat) [NeZero n] (x : Fin n) : Fin n :=
  ⟨(x.val + n - 1) % n, Nat.mod_lt _ (pos_of_neZero n)⟩

/-- Adjacency on the torus: a unit step in one of the four cardinal directions. -/
def torusAdj (n : Nat) [NeZero n] (u v : Torus n) : Prop :=
  v = (finSucc n u.1, u.2) ∨ v = (finPred n u.1, u.2) ∨
  v = (u.1, finSucc n u.2) ∨ v = (u.1, finPred n u.2)

/-! ### Coordinates of the inverse generators

The inverse generators route through `reduce`: `(a n)⁻¹ = reduce n A⁻¹`, etc.
The arithmetic core (`inva_i_val`, `invc_j_val`) is `(-1 : Int).emod n =
(n : Int) - 1`, established below by `Int.add_mul_emod_self_left` +
`Int.emod_eq_of_lt`. -/

/-- The arithmetic core: `-1 ≡ n - 1 (mod n)`.  Since `(n-1) + n*(-1) = -1` and
`0 ≤ n-1 < n`, the Euclidean remainder of `-1` mod `n` is `n - 1`.  Mirrors the
`Z⁻¹.k` computation in `Transfer.lean`. -/
theorem negOne_emod (n : Nat) [NeZero n] : ((-1 : Int)).emod n = (n : Int) - 1 := by
  have hn : (0 : Int) < n := by exact_mod_cast pos_of_neZero n
  have key : ((n : Int) - 1 + (n : Int) * (-1)) % (n : Int) = (n : Int) - 1 := by
    rw [Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have heq2 : ((n : Int) - 1 + (n : Int) * (-1)) = (-1 : Int) := by omega
  rw [heq2] at key
  exact key

/-- `-1 ≡ (n - 1 : Nat) (mod n)`: `negOne_emod` cast to `Nat`-on-`Int` form, the
shape `intToFin_val_eq_of_emod` consumes. -/
theorem negOne_emod_nat (n : Nat) [NeZero n] :
    ((-1 : Int)).emod n = ((n - 1 : Nat) : Int) := by
  have hn : 1 ≤ n := pos_of_neZero n
  rw [negOne_emod n, Int.natCast_sub hn]; rfl

/-- **`i`-coordinate of `(a n)⁻¹` is `n - 1`.**  Routed through
`reduce n A⁻¹`: `(reduce n A⁻¹).i = intToFin n (A⁻¹.i)` and `A⁻¹.i = -(A.i) =
-(1) = (-1 : Int)`, so the `.val` is `(intToFin n (-1)).val = n - 1` by
`intToFin_val_eq_of_emod` with `negOne_emod_nat`. -/
theorem inva_i_val (n : Nat) [NeZero n] : (Q.inv (Q.a n)).i.val = n - 1 := by
  rw [← reduce_Ainv n, reduce_i]
  have hAi : H.A⁻¹.i = (-1 : Int) := by rw [H.inv_i, H.A_i]
  rw [hAi]
  exact intToFin_val_eq_of_emod n (negOne_emod_nat n)

/-- **`j`-coordinate of `(a n)⁻¹` is `0`.**  Same routing via `reduce n A⁻¹`,
but `A⁻¹.j = -(A.j) = -(0) = 0`, closed by `intToFin_zero`.  (Mirror `invz_j`.) -/
theorem inva_j (n : Nat) [NeZero n] : (Q.inv (Q.a n)).j = (0 : Fin n) := by
  rw [← reduce_Ainv n, reduce_j]
  have hAj : H.A⁻¹.j = 0 := by rw [H.inv_j, H.A_j]; rfl
  rw [hAj]
  exact intToFin_zero n

/-- **`i`-coordinate of `(c n)⁻¹` is `0`.**  Via `reduce n C⁻¹`: `C⁻¹.i = -(C.i)
= -(0) = 0`, closed by `intToFin_zero`. -/
theorem invc_i (n : Nat) [NeZero n] : (Q.inv (Q.c n)).i = (0 : Fin n) := by
  rw [← reduce_Cinv n, reduce_i]
  have hCi : H.C⁻¹.i = 0 := by rw [H.inv_i, H.C_i]; rfl
  rw [hCi]
  exact intToFin_zero n

/-- **`j`-coordinate of `(c n)⁻¹` is `n - 1`.**  Via `reduce n C⁻¹`: `C⁻¹.j =
-(C.j) = -(1) = (-1 : Int)`, so the `.val` is `n - 1` by the same
`negOne_emod_nat` computation as `inva_i_val`. -/
theorem invc_j_val (n : Nat) [NeZero n] : (Q.inv (Q.c n)).j.val = n - 1 := by
  rw [← reduce_Cinv n, reduce_j]
  have hCj : H.C⁻¹.j = (-1 : Int) := by rw [H.inv_j, H.C_j]
  rw [hCj]
  exact intToFin_val_eq_of_emod n (negOne_emod_nat n)

/-! ### The four projection shift formulas

`proj` is `(·.i, ·.j)`; each formula is proved coordinatewise with `Fin.ext`
then `mul_i`/`mul_j`.  The moving coordinate folds a modular sum to a cyclic
shift; the fixed coordinate uses `Nat.mod_eq_of_lt` on `isLt`. -/

/-- **`proj (p * a n) = (finSucc n p.i, p.j)`.**  `(a n).i.val = (1 : Fin n).val
= 1 % n` (`rfl`); the `i`-sum folds `(p.i.val + 1 % n) % n =
(p.i.val + 1) % n` to `(finSucc n p.i).val`.  `(a n).j.val = 0` (`rfl`), so the
`j`-coordinate is `p.j` by `Nat.mod_eq_of_lt p.j.isLt`. -/
theorem proj_mul_a (n : Nat) [NeZero n] (p : Q n) :
    Q.proj (p * Q.a n) = (finSucc n p.i, p.j) := by
  have hi : (p * Q.a n).i = finSucc n p.i := by
    apply Fin.ext
    rw [mul_i]
    show (p.i.val + (Q.a n).i.val) % n = (finSucc n p.i).val
    -- `(a n).i.val = (1 : Fin n).val = 1 % n` (`rfl`).
    have h1 : (Q.a n).i.val = 1 % n := rfl
    rw [h1]
    show (p.i.val + 1 % n) % n = (p.i.val + 1) % n
    rw [Nat.add_mod, Nat.mod_mod_of_dvd 1 (Nat.dvd_refl n), ← Nat.add_mod]
  have hj : (p * Q.a n).j = p.j := by
    apply Fin.ext
    rw [mul_j]
    show (p.j.val + (Q.a n).j.val) % n = p.j.val
    show (p.j.val + 0) % n = p.j.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt p.j.isLt]
  unfold proj
  rw [hi, hj]

/-- **`proj (p * (a n)⁻¹) = (finPred n p.i, p.j)`.**  `((a n)⁻¹).i.val = n - 1`
(`inva_i_val`); the `i`-sum is `(p.i.val + (n-1)) % n`, equal to
`(p.i.val + n - 1) % n = (finPred n p.i).val` since `p.i.val + (n-1) =
p.i.val + n - 1` in `Nat` (`n ≥ 1`).  `((a n)⁻¹).j.val = 0` (`inva_j`). -/
theorem proj_mul_ainv (n : Nat) [NeZero n] (p : Q n) :
    Q.proj (p * Q.inv (Q.a n)) = (finPred n p.i, p.j) := by
  have hi : (p * Q.inv (Q.a n)).i = finPred n p.i := by
    apply Fin.ext
    rw [mul_i, inva_i_val n]
    show (p.i.val + (n - 1)) % n = (finPred n p.i).val
    show (p.i.val + (n - 1)) % n = (p.i.val + n - 1) % n
    have hpn : p.i.val + (n - 1) = p.i.val + n - 1 := by
      have : 1 ≤ n := pos_of_neZero n
      omega
    rw [hpn]
  have hj : (p * Q.inv (Q.a n)).j = p.j := by
    apply Fin.ext
    have hzj : (Q.inv (Q.a n)).j.val = 0 := by rw [inva_j n]; rfl
    rw [mul_j, hzj, Nat.add_zero, Nat.mod_eq_of_lt p.j.isLt]
  unfold proj
  rw [hi, hj]

/-- **`proj (p * c n) = (p.i, finSucc n p.j)`.**  Mirror of `proj_mul_a` with the
roles of `i`/`j` swapped: `(c n).i.val = 0` (`rfl`) fixes `i`; `(c n).j.val =
(1 : Fin n).val = 1 % n` folds the `j`-sum to `(finSucc n p.j).val`. -/
theorem proj_mul_c (n : Nat) [NeZero n] (p : Q n) :
    Q.proj (p * Q.c n) = (p.i, finSucc n p.j) := by
  have hi : (p * Q.c n).i = p.i := by
    apply Fin.ext
    rw [mul_i]
    show (p.i.val + (Q.c n).i.val) % n = p.i.val
    show (p.i.val + 0) % n = p.i.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt p.i.isLt]
  have hj : (p * Q.c n).j = finSucc n p.j := by
    apply Fin.ext
    rw [mul_j]
    show (p.j.val + (Q.c n).j.val) % n = (finSucc n p.j).val
    have h1 : (Q.c n).j.val = 1 % n := rfl
    rw [h1]
    show (p.j.val + 1 % n) % n = (p.j.val + 1) % n
    rw [Nat.add_mod, Nat.mod_mod_of_dvd 1 (Nat.dvd_refl n), ← Nat.add_mod]
  unfold proj
  rw [hi, hj]

/-- **`proj (p * (c n)⁻¹) = (p.i, finPred n p.j)`.**  Mirror of `proj_mul_ainv`:
`((c n)⁻¹).i.val = 0` (`invc_i`) fixes `i`; `((c n)⁻¹).j.val = n - 1`
(`invc_j_val`) retards `j` to `(finPred n p.j).val`. -/
theorem proj_mul_cinv (n : Nat) [NeZero n] (p : Q n) :
    Q.proj (p * Q.inv (Q.c n)) = (p.i, finPred n p.j) := by
  have hi : (p * Q.inv (Q.c n)).i = p.i := by
    apply Fin.ext
    have hzi : (Q.inv (Q.c n)).i.val = 0 := by rw [invc_i n]; rfl
    rw [mul_i, hzi, Nat.add_zero, Nat.mod_eq_of_lt p.i.isLt]
  have hj : (p * Q.inv (Q.c n)).j = finPred n p.j := by
    apply Fin.ext
    rw [mul_j, invc_j_val n]
    show (p.j.val + (n - 1)) % n = (finPred n p.j).val
    show (p.j.val + (n - 1)) % n = (p.j.val + n - 1) % n
    have hpn : p.j.val + (n - 1) = p.j.val + n - 1 := by
      have : 1 ≤ n := pos_of_neZero n
      omega
    rw [hpn]
  unfold proj
  rw [hi, hj]

/-! ### Black adjacency (Prop form) on `Q n` and its forward collapse to the torus

`blackAdjP` is the canonical Prop-valued adjacency of the black graph: `q` is
black-adjacent to `p` iff it is one of the four non-central translates `p * a n`,
`p * (a n)⁻¹`, `p * c n`, `p * (c n)⁻¹`.  (Name `blackAdjP` rather than `blackAdj`
because `Heisenberg.Q.blackAdj : Bool` already exists in `Heisenberg.Graph`, and
both modules are co-imported.)  The forward collapse theorem
`blackAdjP_proj_torusAdj` says `proj` carries this adjacency into the torus
adjacency `torusAdj`, by selecting the matching disjunct and rewriting with the
corresponding projection shift formula.  (The converse lift is a later packet.) -/

/-- Black adjacency (Prop form) on `Q n`: `q` is one of the four non-central
translates of `p` (`· * a n`, `· * (a n)⁻¹`, `· * c n`, `· * (c n)⁻¹`). -/
def blackAdjP (n : Nat) [NeZero n] (p q : Q n) : Prop :=
  q = p * Q.a n ∨
  q = p * Q.inv (Q.a n) ∨
  q = p * Q.c n ∨
  q = p * Q.inv (Q.c n)

/-- **Forward collapse: `proj` carries black adjacency to torus adjacency.**
Each of the four black-adjacency disjuncts substitutes `q`, then the matching
`torusAdj` disjunct is closed by the corresponding projection shift formula
(`(Q.proj p).1`/`.2` reduce to `p.i`/`p.j` definitionally, so the formula's RHS
matches up to defeq). -/
theorem blackAdjP_proj_torusAdj (n : Nat) [NeZero n] {p q : Q n}
    (h : blackAdjP n p q) : torusAdj n (Q.proj p) (Q.proj q) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl (proj_mul_a n p)
  · exact Or.inr (Or.inl (proj_mul_ainv n p))
  · exact Or.inr (Or.inr (Or.inl (proj_mul_c n p)))
  · exact Or.inr (Or.inr (Or.inr (proj_mul_cinv n p)))

/-- **Converse lift: every torus-adjacent target lifts through `proj` to a
black-adjacent witness.**  If `proj p` is torus-adjacent to `v`, then some `q`
with `blackAdjP n p q` projects to `v`.  Each `torusAdj` disjunct substitutes `v`
by a shifted pair; the witness is the matching translate `p * <gen>`, the
`blackAdjP` conjunct is the corresponding `Or` disjunct (closed by `rfl`), and the
projection-equality conjunct is exactly the matching `proj_mul_*` lemma (whose RHS
is defeq to the substituted `v`, since `(Q.proj p).1`/`.2` reduce to `p.i`/`p.j`). -/
theorem torusAdj_lift_blackAdjP (n : Nat) [NeZero n] {p : Q n} {v : Torus n}
    (h : torusAdj n (Q.proj p) v) :
    ∃ q, blackAdjP n p q ∧ Q.proj q = v := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨p * Q.a n, Or.inl rfl, proj_mul_a n p⟩
  · exact ⟨p * Q.inv (Q.a n), Or.inr (Or.inl rfl), proj_mul_ainv n p⟩
  · exact ⟨p * Q.c n, Or.inr (Or.inr (Or.inl rfl)), proj_mul_c n p⟩
  · exact ⟨p * Q.inv (Q.c n), Or.inr (Or.inr (Or.inr rfl)), proj_mul_cinv n p⟩

end Q

end Heisenberg
