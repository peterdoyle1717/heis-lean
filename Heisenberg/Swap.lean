/-
# Heisenberg.Swap — the `a ↔ c` swap involution on `Q n`

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` (no
kernel-evaluation tactic).

The swap map `σ(i, j, k) = (j, i, (i·j + n − k) mod n)` is the
architect-audited candidate for the `a ↔ c` swap automorphism of `Q n`.
This file ships the map and the four basic facts:

  * `swapQ_a` : `σ (a n) = c n`,
  * `swapQ_c` : `σ (c n) = a n`,
  * `swapQ_z` : `σ (z n) = (z n)⁻¹` (the search-computed inverse `Q.inv`),
  * `swapQ_involutive` : `σ (σ x) = x`.

The homomorphism property, the packaged `BlackAut`, and edge-transitivity
are handled in later files.
-/

import Heisenberg.HalfTransitive

namespace Heisenberg

namespace Q

variable {n : Nat}

/-! ### The swap map -/

/-- **The `a ↔ c` swap map** `σ(i, j, k) = (j, i, (i·j + n − k) mod n)`. -/
def swapQ (n : Nat) [NeZero n] (x : Q n) : Q n :=
  ⟨x.j, x.i, ⟨(x.i.val * x.j.val + n - x.k.val) % n, Nat.mod_lt _ (pos_of_neZero n)⟩⟩

/-! ### Action on the generators -/

/-- **`σ` swaps `a` to `c`.**  `(a n).i = 1`, `(a n).j = 0`, `(a n).k = 0`,
so `σ (a n) = ⟨0, 1, (1·0 + n − 0) mod n⟩ = ⟨0, 1, 0⟩ = c n`. -/
theorem swapQ_a (n : Nat) [NeZero n] : swapQ n (Q.a n) = Q.c n := by
  refine Q_ext ?_ ?_ (Fin.ext ?_)
  · rfl
  · rfl
  · show ((1 : Fin n).val * (0 : Fin n).val + n - (0 : Fin n).val) % n = (0 : Fin n).val
    rw [Fin.val_zero, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.mod_self]

/-- **`σ` swaps `c` to `a`.**  `(c n).i = 0`, `(c n).j = 1`, `(c n).k = 0`,
so `σ (c n) = ⟨1, 0, (0·1 + n − 0) mod n⟩ = ⟨1, 0, 0⟩ = a n`. -/
theorem swapQ_c (n : Nat) [NeZero n] : swapQ n (Q.c n) = Q.a n := by
  refine Q_ext ?_ ?_ (Fin.ext ?_)
  · rfl
  · rfl
  · show ((0 : Fin n).val * (1 : Fin n).val + n - (0 : Fin n).val) % n = (0 : Fin n).val
    rw [Fin.val_zero, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.mod_self]

/-! ### Action on the central generator -/

/-- **`k`-coordinate of `(z n)⁻¹` is `n − 1`.**  Routed through
`reduce n Z⁻¹` (`reduce_Zinv`): `(reduce n Z⁻¹).k = intToFin n (Z⁻¹.k +
Z⁻¹.i.ediv n − Z⁻¹.j.ediv n)`, with `Z⁻¹.i = Z⁻¹.j = 0` and `Z⁻¹.k = −1`, so
the argument is `(−1) + 0 − 0 = −1` and the `.val` is `(intToFin n (−1)).val =
n − 1` by `intToFin_val_eq_of_emod` with `negOne_emod_nat`.  (Mirror of the
`hR` block in `z_ne_zinv_nge8` and of `inva_i_val`.) -/
theorem invz_k_val (n : Nat) [NeZero n] : (Q.inv (Q.z n)).k.val = n - 1 := by
  rw [← reduce_Zinv n, reduce_k]
  have hZi : H.Z⁻¹.i = 0 := by rw [H.inv_i, H.Z_i]; rfl
  have hZj : H.Z⁻¹.j = 0 := by rw [H.inv_j, H.Z_j]; rfl
  have hZk : H.Z⁻¹.k = -1 := by rw [H.inv_k, H.Z_i, H.Z_j, H.Z_k]; rfl
  rw [hZk, hZi, hZj]
  -- The two `ediv 0 n` carries are `0` (`Int.zero_ediv`, in `.ediv` method form).
  have hzed : (0 : Int).ediv (n : Int) = 0 := Int.zero_ediv (n : Int)
  rw [hzed, Int.add_zero, Int.sub_zero]
  exact intToFin_val_eq_of_emod n (negOne_emod_nat n)

/-- **`(n − 1 % n) % n = n − 1`.**  The modular normal form of `σ (z n)`'s
central coordinate.  `(1 : Fin n).val = 1 % n` definitionally; split on
`n < 2` (forcing `n = 1`, computed directly) vs `n ≥ 2` (`1 % n = 1` and
`(n − 1) % n = n − 1` by `Nat.mod_eq_of_lt`). -/
theorem n_sub_one_mod_self (n : Nat) [NeZero n] : (n - 1 % n) % n = n - 1 := by
  have hn : 0 < n := pos_of_neZero n
  rcases Nat.lt_or_ge n 2 with h | h
  · -- `n = 1`: `1 % 1 = 0`, `(1 - 0) % 1 = 1 % 1 = 0`, `1 - 1 = 0`.
    have hn1 : n = 1 := by omega
    subst hn1
    rfl
  · -- `n ≥ 2`: `1 % n = 1`, `n - 1 < n`, so `(n - 1) % n = n - 1`.
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]

/-- **`σ` sends the central generator `z` to its inverse.**  `(z n).i =
(z n).j = 0` and `(z n).k.val = (1 : Fin n).val = 1 % n`, so `σ (z n) =
⟨0, 0, (0 + n − 1 % n) mod n⟩`.  Its `i`/`j` are `0` (matching `(z n)⁻¹` by
`invz_i`/`invz_j`) and its `.k`-value is `(n − 1 % n) % n = n − 1`
(`n_sub_one_mod_self`), matching `(z n)⁻¹.k.val = n − 1` (`invz_k_val`). -/
theorem swapQ_z (n : Nat) [NeZero n] : swapQ n (Q.z n) = Q.inv (Q.z n) := by
  refine Q_ext ?_ ?_ (Fin.ext ?_)
  · show (Q.z n).j = (Q.inv (Q.z n)).i
    rw [invz_i n]; rfl
  · show (Q.z n).i = (Q.inv (Q.z n)).j
    rw [invz_j n]; rfl
  · rw [invz_k_val n]
    show ((Q.z n).i.val * (Q.z n).j.val + n - (Q.z n).k.val) % n = n - 1
    -- `(z n).i.val = 0`, `(z n).j.val = 0`, `(z n).k.val = (1 : Fin n).val = 1 % n`.
    show ((0 : Fin n).val * (0 : Fin n).val + n - (1 % n)) % n = n - 1
    rw [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
    exact n_sub_one_mod_self n

/-! ### Involutivity -/

/-- **Modular cancellation for the involution.**  For any `a` and any `b < n`,
`(a + n − ((a + n − b) % n)) % n = b`.  Subtracting the modular complement
`(a + n − b) % n` from `a + n` and reducing mod `n` returns `b`.  Write
`a + n − b = n·q + r` with `r = (a + n − b) % n` (`Nat.div_add_mod`); since
`b < n ≤ a + n`, `a + n = n·q + r + b`, so `a + n − r = n·q + b` and its
residue is `b` (`Nat.mul_add_mod` / `Nat.mod_eq_of_lt`).  Holds for arbitrary
`a` (here `a = i·j` can exceed `n`).  Companion to `add_sub_mod_cancel`. -/
theorem sub_sub_mod_cancel (n a b : Nat) (hb : b < n) :
    (a + n - ((a + n - b) % n)) % n = b := by
  -- `a + n - b = n*q + r` with `r = (a + n - b) % n` (`Nat.div_add_mod`).
  have hdm : n * ((a + n - b) / n) + (a + n - b) % n = a + n - b :=
    Nat.div_add_mod (a + n - b) n
  -- Since `b ≤ a + n`, `a + n - ((a + n - b) % n) = n*q + b`.
  have hsub : a + n - (a + n - b) % n = n * ((a + n - b) / n) + b := by omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- **`σ` is an involution.**  `σ (σ x)` swaps `i, j` back to themselves
(`Fin.eta`/`rfl`); the central coordinate is `(j·i + n − ((i·j + n − k) % n)) %
n`, which equals `k` by `sub_sub_mod_cancel` (after `Nat.mul_comm` collapses
`j·i = i·j`), since `k = x.k.val < n`. -/
theorem swapQ_involutive (n : Nat) [NeZero n] (x : Q n) : swapQ n (swapQ n x) = x := by
  refine Q_ext rfl rfl (Fin.ext ?_)
  show ((swapQ n x).i.val * (swapQ n x).j.val + n - (swapQ n x).k.val) % n = x.k.val
  -- `(swapQ x).i = x.j`, `(swapQ x).j = x.i`, `(swapQ x).k.val = (x.i*x.j + n - x.k)%n`.
  show (x.j.val * x.i.val + n - ((x.i.val * x.j.val + n - x.k.val) % n)) % n = x.k.val
  rw [Nat.mul_comm x.j.val x.i.val]
  exact sub_sub_mod_cancel n (x.i.val * x.j.val) x.k.val x.k.isLt

end Q

/-! ## The carry-free `H`-level swap

The `H`-level (lifted, carry-free over `Int`) version of the `a ↔ c` swap.
On the integer Heisenberg group `H` (convention
`(x · y).k = x.k + y.k + x.i · y.j`), the swap is

    σ(i, j, k) = (j, i, i·j − k).

Unlike the `Q`-level `swapQ`, there are no `mod n` carries, so `σ` is an
honest group antiautomorphism written purely in `Int`.  This section ships
the map and the basic facts; `swapH_mul` is the carry-free homomorphism
identity that the `Q`-level proof descends from. -/

namespace H

/-- **The carry-free `a ↔ c` swap on `H`.**  `σ(i, j, k) = (j, i, i·j − k)`. -/
def swapH (x : H) : H := ⟨x.j, x.i, x.i * x.j - x.k⟩

/-- **`σ` swaps `A` to `C`.**  `σ A = ⟨A.j, A.i, A.i·A.j − A.k⟩ =
⟨0, 1, 1·0 − 0⟩ = ⟨0, 1, 0⟩ = C`. -/
theorem swapH_A : swapH A = C := by
  apply H.ext <;> simp [swapH]

/-- **`σ` swaps `C` to `A`.**  `σ C = ⟨C.j, C.i, C.i·C.j − C.k⟩ =
⟨1, 0, 0·1 − 0⟩ = ⟨1, 0, 0⟩ = A`. -/
theorem swapH_C : swapH C = A := by
  apply H.ext <;> simp [swapH]

/-- **`σ` sends `Z` to `Z⁻¹`.**  `σ Z = ⟨0, 0, 0·0 − 1⟩ = ⟨0, 0, −1⟩`, and
`Z⁻¹ = ⟨−Z.i, −Z.j, −Z.k + Z.i·Z.j⟩ = ⟨0, 0, −1 + 0⟩ = ⟨0, 0, −1⟩`. -/
theorem swapH_Z : swapH Z = Z⁻¹ := by
  apply H.ext <;> simp [swapH]

/-- **`σ` is an involution.**  `σ (σ x) = σ ⟨x.j, x.i, x.i·x.j − x.k⟩ =
⟨x.i, x.j, x.j·x.i − (x.i·x.j − x.k)⟩`.  The `k`-coordinate is
`x.j·x.i − (x.i·x.j − x.k)`; after `Int.mul_comm` collapses `x.j·x.i = x.i·x.j`
it is linear in the atoms `x.i·x.j` and `x.k`, and `omega` returns `x.k`. -/
theorem swapH_involutive (x : H) : swapH (swapH x) = x := by
  apply H.ext
  · rfl
  · rfl
  · simp only [swapH]
    -- goal: `x.j * x.i - (x.i * x.j - x.k) = x.k`
    rw [Int.mul_comm x.j x.i]
    -- goal: `x.i * x.j - (x.i * x.j - x.k) = x.k`, linear in the atom `x.i*x.j`
    omega

/-- **The carry-free homomorphism identity.**  `σ (x · y) = σ x · σ y`.

The `i`- and `j`-coordinates are immediate from `mul_i`/`mul_j` (`σ` swaps the
two and `Int` addition is symmetric).  For the `k`-coordinate:

    (σ (x·y)).k = (x·y).i·(x·y).j − (x·y).k
                = (x.i+y.i)·(x.j+y.j) − (x.k + y.k + x.i·y.j),
    (σx · σy).k = (σx).k + (σy).k + (σx).i·(σy).j
                = (x.i·x.j − x.k) + (y.i·y.j − y.k) + x.j·y.i.

Expanding the product on the left with `Int.add_mul`/`Int.mul_add` and
collapsing the cross term `x.j·y.i = y.i·x.j` with `Int.mul_comm` puts both
sides in terms of the four product atoms `{x.i·x.j, x.i·y.j, y.i·x.j,
y.i·y.j}`; `generalize`-ing each atom makes the identity linear, and `omega`
closes it (the `x.i·y.j` terms cancel). -/
theorem swapH_mul (x y : H) : swapH (x * y) = swapH x * swapH y := by
  apply H.ext
  · simp [swapH]
  · simp [swapH]
  · simp only [swapH, mul_i, mul_j, mul_k]
    -- goal: `(x.i + y.i) * (x.j + y.j) - (x.k + y.k + x.i * y.j)`
    --     `= x.i * x.j - x.k + (y.i * y.j - y.k) + x.j * y.i`
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm x.j y.i]
    generalize x.i * x.j = a
    generalize x.i * y.j = b
    generalize y.i * x.j = c
    generalize y.i * y.j = d
    omega

end H

namespace Q

variable {n : Nat}

/-! ### `swapQ` descends `swapH` through `reduce`

The `Q`-level swap `swapQ` is the reduction of the carry-free `H`-level swap
`swapH`: `swapQ n (reduce n x) = reduce n (H.swapH x)`.  (Placed after the `H`
section so `H.swapH` is in scope; `namespace Q` is reopened.)  The `i`/`j`
coordinates are immediate (both reduce to `intToFin n x.j` resp. `intToFin n
x.i`).  The `k` coordinate is the crux — both sides equal, mod `n`,

    x.i·x.j − x.k − x.i.ediv n + x.j.ediv n ,

once the `mod n` carries are accounted for.  The `Int` congruence is isolated
in `emod_swap_aux`. -/

/-- **Step-4 `Int` congruence for `swapQ_reduce`.**  With `I = x.i`, `J = x.j`,
`K = x.k`, the reduced swap-`k` numerator agrees mod `n` with the carry-free
swap-`k`:

    ((I mod n)·(J mod n) + n − (K + I div n − J div n) mod n) mod n
      = ((I·J − K) + J div n − I div n) mod n.

Both sides reduce, via `Int.emod_eq_emod_iff_emod_sub_eq_zero`, to showing the
difference of the inner expressions is `n` times an integer.  Writing each
`emod` as `a − n·(a div n)` (`Int.emod_def`) and generalizing the divisions
`di = I/n`, `dj = J/n`, `q = (K+di−dj)/n` and the product `w = I·J`, the
difference factors as

    n · (q + 1 − I·dj − di·J + n·(di·dj)),

after pulling `n` out of each cross monomial with `Int.mul_assoc`/
`Int.mul_left_comm`; `omega` verifies the polynomial identity treating the
monomials as atoms, and `Int.mul_emod_right` closes the `% n = 0`. -/
private theorem emod_swap_aux (n : Nat) [NeZero n] (I J K : Int) :
    ((I.emod n) * (J.emod n) + n - (K + I.ediv n - J.ediv n).emod n).emod n
      = ((I * J - K) + J.ediv n - I.ediv n).emod n := by
  show ((I % n) * (J % n) + n - (K + I / n - J / n) % n) % n
      = ((I * J - K) + J / n - I / n) % n
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [Int.emod_def I n, Int.emod_def J n, Int.emod_def (K + I / n - J / n) n]
  generalize hdi : I / (n : Int) = di
  generalize hdj : J / (n : Int) = dj
  generalize hq : (K + di - dj) / (n : Int) = q
  generalize hw : I * J = w
  have hfac :
      ((I - (n : Int) * di) * (J - (n : Int) * dj) + (n : Int) - (K + di - dj - (n : Int) * q))
        - (w - K + dj - di)
      = (n : Int) * (q + 1 - I * dj - di * J + (n : Int) * (di * dj)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [← hw]
    rw [show I * ((n : Int) * dj) = (n : Int) * (I * dj) by rw [Int.mul_left_comm]]
    rw [show (n : Int) * di * J = (n : Int) * (di * J) by rw [Int.mul_assoc]]
    rw [show (n : Int) * di * ((n : Int) * dj) = (n : Int) * ((n : Int) * (di * dj)) by
          rw [Int.mul_assoc, Int.mul_left_comm di]]
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one]
    rw [hw]
    omega
  rw [hfac, Int.mul_emod_right]

/-- **`swapQ` is `reduce` of `swapH`.**  `swapQ n (reduce n x) = reduce n
(H.swapH x)`.  `i`/`j` reduce to `intToFin n x.j` / `intToFin n x.i`
(`reduce_j`/`reduce_i` then `rfl`).  For `k`: `Fin.ext`, then the `swapQ`
numerator (a `Nat` `%`, with the subtraction exact since `(reduce n x).k.val <
n`) is cast to `Int` (`Int.natCast_emod`, `Int.natCast_sub`, `push_cast`) and
each `((reduce n x).·.val : Int)` rewritten to the corresponding `emod`
(`reduce_i`/`reduce_j`/`reduce_k` then `intToFin_val_int`); the resulting `Int`
identity is exactly `emod_swap_aux`. -/
theorem swapQ_reduce (n : Nat) [NeZero n] (x : H) :
    swapQ n (reduce n x) = reduce n (H.swapH x) := by
  apply Q_ext
  · -- i-coordinate: `(reduce n x).j = intToFin n (H.swapH x).i`, both `intToFin n x.j`.
    show (reduce n x).j = intToFin n (H.swapH x).i
    rw [reduce_j]; rfl
  · -- j-coordinate: `(reduce n x).i = intToFin n (H.swapH x).j`, both `intToFin n x.i`.
    show (reduce n x).i = intToFin n (H.swapH x).j
    rw [reduce_i]; rfl
  · -- k-coordinate.
    apply Fin.ext
    show ((reduce n x).i.val * (reduce n x).j.val + n - (reduce n x).k.val) % n
        = (intToFin n ((H.swapH x).k + (H.swapH x).i.ediv n - (H.swapH x).j.ediv n)).val
    symm
    apply intToFin_val_eq_of_emod
    have hC : (reduce n x).k.val < n := (reduce n x).k.isLt
    -- The `Nat` subtraction `… + n − (reduce n x).k.val` is exact.
    have hle : (reduce n x).k.val
        ≤ (reduce n x).i.val * (reduce n x).j.val + n :=
      Nat.le_trans (Nat.le_of_lt hC) (Nat.le_add_left n _)
    rw [Int.natCast_emod, Int.natCast_sub hle]
    push_cast
    -- Convert the three `((reduce n x).·.val : Int)` to `·.emod n`.
    rw [show ((reduce n x).i.val : Int) = x.i.emod n by
          rw [reduce_i, intToFin_val_int],
        show ((reduce n x).j.val : Int) = x.j.emod n by
          rw [reduce_j, intToFin_val_int],
        show ((reduce n x).k.val : Int) = (x.k + x.i.ediv n - x.j.ediv n).emod n by
          rw [reduce_k, intToFin_val_int]]
    exact (emod_swap_aux n x.i x.j x.k).symm

/-! ### `swapQ` is a homomorphism, fixes the identity, and tracks generators

These descend from the carry-free `H`-level facts (`H.swapH_mul`,
`H.swapH_A`/`swapH_C`) through `reduce` (via `swapQ_reduce` and `reduce_mul`),
plus the round-trip `reduce_lift`. -/

/-- **`swapQ` is multiplicative.**  `σ (x · y) = σ x · σ y`.  Round-trip each
factor through `lift`/`reduce` (`reduce_lift`), push the product inside `reduce`
(`reduce_mul`), descend the swap to the carry-free `H.swapH` (`swapQ_reduce`),
apply the `H`-level homomorphism identity (`H.swapH_mul`), then climb back out
(`reduce_mul`, `swapQ_reduce`, `reduce_lift`). -/
theorem swapQ_mul (n : Nat) [NeZero n] (x y : Q n) :
    swapQ n (x * y) = swapQ n x * swapQ n y := by
  calc swapQ n (x * y)
      = swapQ n (reduce n (lift x) * reduce n (lift y)) := by
        rw [reduce_lift, reduce_lift]
    _ = swapQ n (reduce n (lift x * lift y)) := by rw [reduce_mul]
    _ = reduce n (H.swapH (lift x * lift y)) := swapQ_reduce n _
    _ = reduce n (H.swapH (lift x) * H.swapH (lift y)) := by rw [H.swapH_mul]
    _ = reduce n (H.swapH (lift x)) * reduce n (H.swapH (lift y)) := reduce_mul n _ _
    _ = swapQ n (reduce n (lift x)) * swapQ n (reduce n (lift y)) := by
        rw [swapQ_reduce, swapQ_reduce]
    _ = swapQ n x * swapQ n y := by rw [reduce_lift, reduce_lift]

/-- **`swapQ` fixes the identity.**  `σ (one n) = ⟨0, 0, (0·0 + n − 0) mod n⟩ =
⟨0, 0, n mod n⟩ = ⟨0, 0, 0⟩ = one n`. -/
theorem swapQ_one (n : Nat) [NeZero n] : swapQ n (Q.one n) = Q.one n := by
  refine Q_ext ?_ ?_ (Fin.ext ?_)
  · rfl
  · rfl
  · show ((Q.one n).i.val * (Q.one n).j.val + n - (Q.one n).k.val) % n = (Q.one n).k.val
    show ((0 : Fin n).val * (0 : Fin n).val + n - (0 : Fin n).val) % n = (0 : Fin n).val
    rw [Fin.val_zero, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.mod_self]

/-- **The step-level swap** `Ap ↔ Cp`, `Am ↔ Cm`.  The combinatorial shadow of
`swapQ` on the generator symbols. -/
def swapStep : H.Step → H.Step
  | H.Step.Ap => H.Step.Cp
  | H.Step.Am => H.Step.Cm
  | H.Step.Cp => H.Step.Ap
  | H.Step.Cm => H.Step.Am

/-- **`swapQ` sends `a⁻¹` to `c⁻¹`.**  At the `H` level `σ A⁻¹ = C⁻¹`
(`A⁻¹ = ⟨−1, 0, 0⟩`, `σ A⁻¹ = ⟨0, −1, 0⟩ = C⁻¹`); descend through `reduce`
(`reduce_Ainv`, `swapQ_reduce`, `reduce_Cinv`). -/
theorem swapQ_ainv (n : Nat) [NeZero n] : swapQ n (Q.inv (Q.a n)) = Q.inv (Q.c n) := by
  have hH : H.swapH (H.A⁻¹) = H.C⁻¹ := by apply H.ext <;> simp [H.swapH] <;> omega
  rw [← reduce_Ainv n, swapQ_reduce, hH, reduce_Cinv]

/-- **`swapQ` sends `c⁻¹` to `a⁻¹`.**  At the `H` level `σ C⁻¹ = A⁻¹`
(`C⁻¹ = ⟨0, −1, 0⟩`, `σ C⁻¹ = ⟨−1, 0, 0⟩ = A⁻¹`); descend through `reduce`
(`reduce_Cinv`, `swapQ_reduce`, `reduce_Ainv`). -/
theorem swapQ_cinv (n : Nat) [NeZero n] : swapQ n (Q.inv (Q.c n)) = Q.inv (Q.a n) := by
  have hH : H.swapH (H.C⁻¹) = H.A⁻¹ := by apply H.ext <;> simp [H.swapH] <;> omega
  rw [← reduce_Cinv n, swapQ_reduce, hH, reduce_Ainv]

/-- **`swapQ` intertwines `evalStep` and `swapStep`.**  `σ (evalStep s) =
evalStep (swapStep s)` for each step symbol `s`, by the four generator facts
`swapQ_a`/`swapQ_ainv`/`swapQ_c`/`swapQ_cinv`. -/
theorem swapQ_evalStep (n : Nat) [NeZero n] (s : H.Step) :
    swapQ n (Q.evalStep s) = Q.evalStep (swapStep s) := by
  cases s <;>
    simp only [Q.evalStep, swapStep, swapQ_a, swapQ_ainv, swapQ_c, swapQ_cinv]

/-! ### The swap as a rooted black-graph automorphism

`swapQ` is an involutive bijection (`swapQ_involutive`) that preserves black
adjacency (`swapQ_mul` + `swapQ_evalStep` move a single step to its `swapStep`
image), so it packages as a `BlackAut`.  It fixes `Q.one n` (`swapQ_one`), hence
is rooted, and sends `a n` to `c n` (`swapQ_a`); this last fact witnesses that
the rooted black-automorphism group acts non-trivially on the generators. -/

/-- **The swap automorphism** of the black graph: the `BlackAut` whose forward
and inverse maps are both `swapQ n`.  The two-sided inverse laws are
`swapQ_involutive`; adjacency preservation reduces, via
`blackAdjP_iff_exists_step`, to the single-step identity
`swapQ n (p * evalStep s) = swapQ n p * evalStep (swapStep s)`
(`swapQ_mul` + `swapQ_evalStep`). -/
def swapAut (n : Nat) [NeZero n] : BlackAut n where
  toFun := swapQ n
  invFun := swapQ n
  left_inv := swapQ_involutive n
  right_inv := swapQ_involutive n
  map_black := by
    intro p q
    rw [blackAdjP_iff_exists_step, blackAdjP_iff_exists_step]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨swapStep s, by rw [swapQ_mul, swapQ_evalStep]⟩
    · rintro ⟨s, hs⟩
      refine ⟨swapStep s, ?_⟩
      have h2 := congrArg (swapQ n) hs
      rw [swapQ_involutive, swapQ_mul, swapQ_involutive, swapQ_evalStep] at h2
      exact h2

/-- **The swap automorphism is rooted.**  `IsRooted (swapAut n)` unfolds to
`swapQ n (Q.one n) = Q.one n`, which is `swapQ_one n`. -/
theorem swapAut_rooted (n : Nat) [NeZero n] : IsRooted (swapAut n) := swapQ_one n

/-- **A rooted black-graph automorphism sends `a` to `c`.**  Witnessed by the
swap automorphism: it is rooted (`swapAut_rooted`) and its forward map sends
`a n` to `c n` (`swapQ_a`). -/
theorem rooted_swap_a_to_c (n : Nat) [NeZero n] :
    ∃ φ : BlackAut n, IsRooted φ ∧ φ.toFun (Q.a n) = Q.c n :=
  ⟨swapAut n, swapAut_rooted n, swapQ_a n⟩

end Q

end Heisenberg
