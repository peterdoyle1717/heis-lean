/-
# Heisenberg.RedFiber — red adjacency and the `(i, j)`-projection fibre on `Q n`

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` (no
kernel-evaluation tactic).

Red adjacency on the finite quotient `Q n` is the based red-candidate relation
of `AllP.lean`: `q` is red-adjacent to `p` iff `q ∈ redCandidatesAt n p`.  By the
all-`p` gate `redCandidatesAt_iff`, for `n ≥ 5` this is exactly the central pair
`{p * z n, p * (z n)⁻¹}`.

The `(i, j)`-projection `proj : Q n → Fin n × Fin n` forgets the central
coordinate.  Since both central generators `z n` and `(z n)⁻¹` have zero
`i`- and `j`-coordinates, left-multiplying by either fixes `proj`.  Hence any
two red-adjacent points have the same projection: red adjacency lives inside a
single projection fibre.
-/

import Heisenberg.AllP

namespace Heisenberg

namespace Q

variable {n : Nat}

/-! ### Red adjacency -/

/-- **Red adjacency** on `Q n`: `q` is red-adjacent to `p` iff `q` is a based
red candidate at `p`.  The threshold `5 ≤ n` is not a field of the relation; it
is required only by the theorems below. -/
def redAdj (n : Nat) [NeZero n] (p q : Q n) : Prop := q ∈ Q.redCandidatesAt n p

/-- **Red adjacency as the central pair (`n ≥ 5`).**  For every `n ≥ 5`, `q` is
red-adjacent to `p` iff `q` is `p * z n` or `p * (z n)⁻¹`.  Immediate from the
all-`p` gate `redCandidatesAt_iff`. -/
theorem redAdj_iff_z (n : Nat) [NeZero n] (hn : 5 ≤ n) (p q : Q n) :
    redAdj n p q ↔ q = p * Q.z n ∨ q = p * Q.inv (Q.z n) := by
  unfold redAdj
  exact redCandidatesAt_iff n hn p q

/-! ### The `(i, j)`-projection -/

/-- The `(i, j)`-projection of `Q n`, forgetting the central coordinate. -/
def proj (q : Q n) : Fin n × Fin n := (q.i, q.j)

/-! ### Coordinates of the central generators -/

/-- `(z n).i = 0` (since `z n = ⟨0, 0, 1⟩`). -/
theorem z_i (n : Nat) [NeZero n] : (Q.z n).i = (0 : Fin n) := rfl

/-- `(z n).j = 0`. -/
theorem z_j (n : Nat) [NeZero n] : (Q.z n).j = (0 : Fin n) := rfl

/-- `(z n)⁻¹.i = 0`.  Routed through `reduce_Zinv`: `inv (z n) = reduce n Z⁻¹`,
whose `i`-coordinate is `intToFin n (Z⁻¹.i) = intToFin n 0 = 0` (`Z⁻¹.i = -Z.i =
-0 = 0`). -/
theorem invz_i (n : Nat) [NeZero n] : (Q.inv (Q.z n)).i = (0 : Fin n) := by
  rw [← reduce_Zinv n, reduce_i]
  -- `H.Z⁻¹.i = -(H.Z.i) = -0 = 0` by `H.inv_i` + `H.Z_i`.
  have hZi : H.Z⁻¹.i = 0 := by rw [H.inv_i, H.Z_i]; rfl
  rw [hZi]
  exact intToFin_zero n

/-- `(z n)⁻¹.j = 0`.  Same routing as `invz_i` via `H.inv_j` + `H.Z_j`. -/
theorem invz_j (n : Nat) [NeZero n] : (Q.inv (Q.z n)).j = (0 : Fin n) := by
  rw [← reduce_Zinv n, reduce_j]
  have hZj : H.Z⁻¹.j = 0 := by rw [H.inv_j, H.Z_j]; rfl
  rw [hZj]
  exact intToFin_zero n

/-! ### Projection is fixed by the central generators -/

/-- **`proj` is fixed by `· * z n`.**  Multiplying on the right by the central
generator `z n` leaves the `(i, j)`-projection unchanged: the `i`- and
`j`-coordinates of `z n` are `0`, so the modular sums collapse to `p.i`, `p.j`. -/
theorem proj_mul_z (n : Nat) [NeZero n] (p : Q n) : proj (p * Q.z n) = proj p := by
  -- `i`-coordinate: `(p * z n).i.val = (p.i.val + 0) % n = p.i.val`.
  have hi : (p * Q.z n).i = p.i := by
    apply Fin.ext
    rw [mul_i]
    show (p.i.val + (Q.z n).i.val) % n = p.i.val
    -- `(z n).i.val = 0` is `rfl`.
    show (p.i.val + 0) % n = p.i.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt p.i.isLt]
  have hj : (p * Q.z n).j = p.j := by
    apply Fin.ext
    rw [mul_j]
    show (p.j.val + (Q.z n).j.val) % n = p.j.val
    show (p.j.val + 0) % n = p.j.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt p.j.isLt]
  unfold proj
  rw [hi, hj]

/-- **`proj` is fixed by `· * (z n)⁻¹`.**  Same as `proj_mul_z`, but the
right factor is the inverse central generator; its zero `i`/`j`-coordinates
come from `invz_i`/`invz_j` (not `rfl`). -/
theorem proj_mul_zinv (n : Nat) [NeZero n] (p : Q n) :
    proj (p * Q.inv (Q.z n)) = proj p := by
  -- `(inv (z n)).i.val = (0 : Fin n).val = 0` from `invz_i` (the residual
  -- `(0 : Fin n).val = 0` is `rfl`).
  have hzi : (Q.inv (Q.z n)).i.val = 0 := by rw [invz_i n]; rfl
  have hzj : (Q.inv (Q.z n)).j.val = 0 := by rw [invz_j n]; rfl
  have hi : (p * Q.inv (Q.z n)).i = p.i := by
    apply Fin.ext
    rw [mul_i, hzi, Nat.add_zero, Nat.mod_eq_of_lt p.i.isLt]
  have hj : (p * Q.inv (Q.z n)).j = p.j := by
    apply Fin.ext
    rw [mul_j, hzj, Nat.add_zero, Nat.mod_eq_of_lt p.j.isLt]
  unfold proj
  rw [hi, hj]

/-! ### Red adjacency stays in one projection fibre -/

/-- **Red adjacency preserves the projection (`n ≥ 5`).**  If `q` is
red-adjacent to `p`, then `proj q = proj p`: red adjacency lives inside a single
`(i, j)`-projection fibre.  Combines `redAdj_iff_z` with `proj_mul_z` /
`proj_mul_zinv`. -/
theorem redAdj_same_proj (n : Nat) [NeZero n] (hn : 5 ≤ n) {p q : Q n}
    (h : redAdj n p q) : proj q = proj p := by
  rcases (redAdj_iff_z n hn p q).mp h with rfl | rfl
  · exact proj_mul_z n p
  · exact proj_mul_zinv n p

/-! ### Iterated central generator and red-reachability -/

/-- The `k`-th power of the central generator `z n`, defined by iteration:
`zPow n 0 = one n` and `zPow n (k+1) = zPow n k * z n`. -/
def zPow (n : Nat) [NeZero n] : Nat → Q n
  | 0 => Q.one n
  | k + 1 => zPow n k * Q.z n

/-- **Red-reachability**: `q` is red-reachable from `p` iff `q = p * zPow n k`
for some `k`, i.e. `q` is obtained from `p` by right-multiplying by some number
of copies of the central generator `z n`. -/
def redReach (n : Nat) [NeZero n] (p q : Q n) : Prop := ∃ k : Nat, q = p * zPow n k

/-- **`proj` is fixed by `· * zPow n k`.**  Right-multiplying by any central
power `zPow n k` leaves the `(i, j)`-projection unchanged.  Induction on `k`:
the base case is `mul_one_Q`; the step reassociates `p * (zPow n k * z n)` to
`(p * zPow n k) * z n` and applies `proj_mul_z` then the inductive hypothesis. -/
theorem proj_mul_zPow (n : Nat) [NeZero n] (p : Q n) (k : Nat) :
    proj (p * zPow n k) = proj p := by
  induction k with
  | zero =>
    show proj (p * Q.one n) = proj p
    rw [mul_one_Q]
  | succ k ih =>
    show proj (p * (zPow n k * Q.z n)) = proj p
    rw [← mul_assoc_Q n p (zPow n k) (Q.z n)]
    rw [proj_mul_z n (p * zPow n k)]
    exact ih

/-- **Red-reachability preserves the projection.**  If `q` is red-reachable from
`p`, then `proj q = proj p`: the whole `z`-orbit of `p` lives inside a single
`(i, j)`-projection fibre.  Immediate from `proj_mul_zPow`. -/
theorem redReach_same_proj (n : Nat) [NeZero n] {p q : Q n}
    (h : redReach n p q) : proj q = proj p := by
  obtain ⟨k, rfl⟩ := h
  exact proj_mul_zPow n p k

/-! ### Coordinate formulas for the central power `zPow n k`

The central generator `z n = ⟨0, 0, 1⟩` has zero `i`/`j`-coordinates, so the
carry terms in the multiplication formula vanish on every product `· * z n`.
Iterating, the central power `zPow n k` has `i`- and `j`-coordinate `0` and
`k`-coordinate `k % n`; and right-multiplying any `p` by `zPow n k` fixes the
`i`/`j`-coordinates and adds `k` (mod `n`) to the `k`-coordinate. -/

/-- **`i`-coordinate of `zPow n k` is `0`.**  Induction on `k`: the base case is
`(one n).i = 0` (`rfl`); the step uses `mul_i`, `(zPow n k).i.val = 0` (from
`ih`, with `(0 : Fin n).val = 0` by `Fin.val_zero`) and `(z n).i.val = 0`,
leaving the residual `(0 : Fin n).val = 0` (`rfl`). -/
theorem zPow_i (n : Nat) [NeZero n] (k : Nat) : (zPow n k).i = (0 : Fin n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply Fin.ext
    show (zPow n k * Q.z n).i.val = (0 : Fin n).val
    rw [mul_i]
    -- `(zPow n k).i.val = (0 : Fin n).val = 0` from `ih`; `(z n).i.val = 0` (rfl).
    have hx : (zPow n k).i.val = 0 := by rw [ih]; exact Fin.val_zero n
    rw [hx]
    -- `(0 + (z n).i.val) % n = (0 + 0) % n = 0 = (0 : Fin n).val`.
    rfl

/-- **`j`-coordinate of `zPow n k` is `0`.**  Same shape as `zPow_i`, using
`mul_j` and `(z n).j.val = 0`. -/
theorem zPow_j (n : Nat) [NeZero n] (k : Nat) : (zPow n k).j = (0 : Fin n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply Fin.ext
    show (zPow n k * Q.z n).j.val = (0 : Fin n).val
    rw [mul_j]
    have hx : (zPow n k).j.val = 0 := by rw [ih]; exact Fin.val_zero n
    rw [hx]
    rfl

/-- **`k`-coordinate of `zPow n k` is `k % n`.**  Induction on `k`.  Base:
`(one n).k.val = 0 = 0 % n` (`Nat.zero_mod`).  Step: in `mul_k` for
`zPow n k * z n`, the `i`/`j`-coordinates of both factors are `0` (via `zPow_i`,
`zPow_j`, and `(z n).i.val = (z n).j.val = 0`), so the product term and both
`/n` carries vanish; with `(z n).k.val = 1 % n` the formula collapses to
`((zPow n k).k.val + 1 % n + n) % n`.  By `ih` and the Nat-mod identity
`(k % n + 1 % n + n) % n = (k + 1) % n` (drop the `+ n` with `Nat.add_mod_right`,
then `← Nat.add_mod`) this equals `(k + 1) % n`. -/
theorem zPow_k_val (n : Nat) [NeZero n] (k : Nat) : (zPow n k).k.val = k % n := by
  induction k with
  | zero =>
    -- `(one n).k.val = 0` (`rfl`) and `0 % n = 0` (`Nat.zero_mod`).
    show (Q.one n).k.val = 0 % n
    exact (Nat.zero_mod n).symm
  | succ k ih =>
    show (zPow n k * Q.z n).k.val = (k + 1) % n
    rw [mul_k]
    -- Carries vanish: `(zPow n k).i.val = (zPow n k).j.val = 0`; `(z n).i.val =
    -- (z n).j.val = 0`.  `(z n).k.val = 1 % n`.
    have hxi : (zPow n k).i.val = 0 := by rw [zPow_i]; exact Fin.val_zero n
    have hxj : (zPow n k).j.val = 0 := by rw [zPow_j]; exact Fin.val_zero n
    have hzi : (Q.z n).i.val = 0 := rfl
    have hzj : (Q.z n).j.val = 0 := rfl
    have hzk : (Q.z n).k.val = 1 % n := rfl
    -- Product term `0 * _ = 0`; both `/n` carries `(0 + 0)/n = 0`.
    simp only [hxi, hxj, hzi, hzj, hzk, Nat.mul_zero, Nat.add_zero,
               Nat.zero_div, Nat.sub_zero, ih]
    -- Now: `(k % n + 1 % n + n) % n = (k + 1) % n`.
    rw [Nat.add_mod_right, ← Nat.add_mod]

/-- **`i`-coordinate of `p * zPow n k` is `p.i`.**  `mul_i` plus
`(zPow n k).i.val = 0` (`zPow_i`); `(p.i.val + 0) % n = p.i.val` by
`Nat.mod_eq_of_lt p.i.isLt`. -/
theorem mul_zPow_i (n : Nat) [NeZero n] (p : Q n) (k : Nat) :
    (p * zPow n k).i = p.i := by
  apply Fin.ext
  rw [mul_i]
  have hz : (zPow n k).i.val = 0 := by rw [zPow_i]; exact Fin.val_zero n
  rw [hz, Nat.add_zero, Nat.mod_eq_of_lt p.i.isLt]

/-- **`j`-coordinate of `p * zPow n k` is `p.j`.**  Same as `mul_zPow_i`, via
`mul_j`, `zPow_j`, and `Nat.mod_eq_of_lt p.j.isLt`. -/
theorem mul_zPow_j (n : Nat) [NeZero n] (p : Q n) (k : Nat) :
    (p * zPow n k).j = p.j := by
  apply Fin.ext
  rw [mul_j]
  have hz : (zPow n k).j.val = 0 := by rw [zPow_j]; exact Fin.val_zero n
  rw [hz, Nat.add_zero, Nat.mod_eq_of_lt p.j.isLt]

/-- **`k`-coordinate of `p * zPow n k` is `(p.k.val + k) % n`.**  In `mul_k` for
`p * zPow n k`, the `i`/`j`-coordinates of `zPow n k` are `0` (`zPow_i`,
`zPow_j`), so the product term `p.i.val * 0 = 0` and both `/n` carries are
`p.i.val / n = 0`, `p.j.val / n = 0` (via `Nat.div_eq_of_lt` on `isLt`); with
`(zPow n k).k.val = k % n` (`zPow_k_val`) the formula collapses to
`(p.k.val + k % n + n) % n`.  Dropping `+ n` (`Nat.add_mod_right`) and folding
the inner `(k % n) % n = k % n` (`Nat.add_mod`, `Nat.mod_mod_of_dvd`) gives
`(p.k.val + k) % n`. -/
theorem mul_zPow_k_val (n : Nat) [NeZero n] (p : Q n) (k : Nat) :
    (p * zPow n k).k.val = (p.k.val + k) % n := by
  rw [mul_k]
  have hzi : (zPow n k).i.val = 0 := by rw [zPow_i]; exact Fin.val_zero n
  have hzj : (zPow n k).j.val = 0 := by rw [zPow_j]; exact Fin.val_zero n
  have hkv : (zPow n k).k.val = k % n := zPow_k_val n k
  -- Substitute the central-power coordinates; carries and the product vanish.
  simp only [hzi, hzj, hkv, Nat.mul_zero, Nat.add_zero,
             Nat.div_eq_of_lt p.i.isLt, Nat.div_eq_of_lt p.j.isLt, Nat.sub_zero]
  -- Now: `(p.k.val + k % n + n) % n = (p.k.val + k) % n`.
  rw [Nat.add_mod_right]
  -- `(p.k.val + k % n) % n = (p.k.val + k) % n`: fold the inner `(k % n) % n`.
  rw [Nat.add_mod, Nat.mod_mod_of_dvd k (Nat.dvd_refl n), ← Nat.add_mod]

/-! ### The fibre characterization: red-reachable ⟺ same projection -/

/-- **Modular cancellation helper.**  For `a, b < n`, adding the modular
"difference" `(b + n - a) % n` to `a` and reducing mod `n` returns `b`.  This is
the arithmetic core of the converse `same_proj_redReach`: the witness exponent
`(q.k.val + n - p.k.val) % n` advances `p.k.val` exactly to `q.k.val`.  Proof
splits on `a ≤ b` vs `b < a`, reducing the inner `% n` to closed form (so the
modulus is gone) and then closing the residual linear equalities with `omega`. -/
theorem add_sub_mod_cancel (n a b : Nat) (hn : 0 < n) (ha : a < n) (hb : b < n) :
    (a + ((b + n - a) % n)) % n = b := by
  rcases Nat.lt_or_ge b a with hab | hab
  · -- b < a : `b + n - a < n` and is exact, so its `% n` is itself.
    have hlt : b + n - a < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : a + (b + n - a) = b + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · -- a ≤ b : `b + n - a = (b - a) + n`, and `b - a < n`.
    have hrw : b + n - a = (b - a) + n := by omega
    rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : b - a < n)]
    have : a + (b - a) = b := by omega
    rw [this, Nat.mod_eq_of_lt hb]

/-- **Converse of `redReach_same_proj`.**  If `p` and `q` have the same
`(i, j)`-projection then `q` is red-reachable from `p`: the central orbit of `p`
sweeps out the entire projection fibre.  The witness exponent is
`(q.k.val + n - p.k.val) % n`; the `i`/`j`-coordinates match by hypothesis and
the `k`-coordinate matches by `add_sub_mod_cancel`. -/
theorem same_proj_redReach (n : Nat) [NeZero n] {p q : Q n}
    (h : proj p = proj q) : redReach n p q := by
  -- Extract the coordinate equalities from `proj p = proj q`.
  have hi : p.i = q.i := congrArg Prod.fst h
  have hj : p.j = q.j := congrArg Prod.snd h
  refine ⟨(q.k.val + n - p.k.val) % n, ?_⟩
  -- Goal: `q = p * zPow n (…)`.  `Q_ext` proves `x = y` from `x.i = y.i`, etc.
  refine Q_ext ?_ ?_ (Fin.ext ?_)
  · rw [mul_zPow_i]; exact hi.symm
  · rw [mul_zPow_j]; exact hj.symm
  · rw [mul_zPow_k_val]
    exact (add_sub_mod_cancel n p.k.val q.k.val (pos_of_neZero n) p.k.isLt q.k.isLt).symm

/-- **Fibre characterization of red reachability.**  `q` is red-reachable from
`p` iff they share the same `(i, j)`-projection.  Forward is
`redReach_same_proj` (orientation flipped); reverse is `same_proj_redReach`. -/
theorem redReach_iff_same_proj (n : Nat) [NeZero n] (p q : Q n) :
    redReach n p q ↔ proj p = proj q := by
  constructor
  · exact fun h => (redReach_same_proj n h).symm
  · exact same_proj_redReach n

end Q

end Heisenberg
