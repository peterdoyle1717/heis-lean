/-
# Heisenberg.Rigidity — bundled torus automorphisms and the normalized descent

Self-contained.  No Mathlib.  Core Lean 4 only.  Structural in `n` (no
kernel-evaluation tactic).

This file bundles the loose facts about the torus action into a single
`TorusAut` structure: a self-map of `Torus n` packaged with a two-sided inverse
and an adjacency-preservation field.  The two existing actions — the descent
`torusMap` of a `BlackAut` and the action `SignedPerm.act` of a signed
permutation — each give a `TorusAut`, and the structure is closed under
composition.

The payoff is the **normalized automorphism** `normalizedAut hn φ σ`, the
composite `SignedPerm.act (σ⁻¹) ∘ torusMap φ`.  When `φ` is rooted and `σ` is
chosen to match the images of the two unit steps `E` and `N`, this composite
fixes the origin, `E`, and `N` — the starting data for the eventual rigidity
argument.  (Fixing `W`, `S`, square uniqueness, and the grid induction live in
later files.)
-/

import Heisenberg.SignedPerm

namespace Heisenberg

namespace Q

variable {n : Nat}

/-- A **bundled torus automorphism**: a self-map of `Torus n` together with an
explicit two-sided inverse and an adjacency-preservation field.  Both existing
torus actions (`torusMap` of a `BlackAut`, `SignedPerm.act` of a signed
permutation) instantiate this structure. -/
structure TorusAut (n : Nat) [NeZero n] where
  toFun : Torus n → Torus n
  invFun : Torus n → Torus n
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  map_adj : ∀ {u v : Torus n}, torusAdj n u v → torusAdj n (toFun u) (toFun v)
  map_adj_inv : ∀ {u v : Torus n}, torusAdj n (toFun u) (toFun v) → torusAdj n u v

/-- **A `TorusAut` is injective.**  Apply the left inverse `invFun` to both sides
of `F.toFun u = F.toFun v`; the `left_inv` field cancels each `invFun ∘ toFun`. -/
theorem TorusAut.injective [NeZero n] (F : TorusAut n) {u v : Torus n}
    (h : F.toFun u = F.toFun v) : u = v := by
  calc u = F.invFun (F.toFun u) := (F.left_inv u).symm
    _ = F.invFun (F.toFun v) := by rw [h]
    _ = v := F.left_inv v

/-- **The descent of a `BlackAut` as a bundled torus automorphism (`n ≥ 5`).**
The inverse is the descent of `BlackAut.inv φ`; the two inverse fields are
`torusMap_inv_left`/`torusMap_inv_right`, and adjacency preservation is
`torusMap_torusAdj`. -/
def torusMapAut (n : Nat) [NeZero n] (hn : 5 ≤ n) (φ : BlackAut n) : TorusAut n where
  toFun := torusMap n φ
  invFun := torusMap n (BlackAut.inv φ)
  left_inv := torusMap_inv_left n hn φ
  right_inv := torusMap_inv_right n hn φ
  map_adj := fun h => torusMap_torusAdj n hn φ h
  map_adj_inv := fun h => (torusMap_torusAdj_iff n hn φ).mp h

/-- **The action of a signed permutation as a bundled torus automorphism.**
The inverse is the action of `SignedPerm.inv σ`; the two inverse fields are
`SignedPerm.act_inv_left`/`SignedPerm.act_inv_right`, and adjacency preservation
is `SignedPerm.act_torusAdj`. -/
def signedPermAut (n : Nat) [NeZero n] (σ : SignedPerm) : TorusAut n where
  toFun := SignedPerm.act n σ
  invFun := SignedPerm.act n (SignedPerm.inv σ)
  left_inv := SignedPerm.act_inv_left n σ
  right_inv := SignedPerm.act_inv_right n σ
  map_adj := fun h => SignedPerm.act_torusAdj n σ h
  map_adj_inv := fun {u v} h => by
    have h2 := SignedPerm.act_torusAdj n (SignedPerm.inv σ) h
    rw [SignedPerm.act_inv_left n σ, SignedPerm.act_inv_left n σ] at h2
    exact h2

/-- **Composition of bundled torus automorphisms.**  `toFun` and `invFun` compose
in opposite orders; the inverse fields cancel from the inside out using each
factor's `left_inv`/`right_inv`, and adjacency preservation chains the two
`map_adj` fields. -/
def TorusAut.comp (n : Nat) [NeZero n] (F G : TorusAut n) : TorusAut n where
  toFun := fun v => F.toFun (G.toFun v)
  invFun := fun v => G.invFun (F.invFun v)
  left_inv := fun v => by rw [F.left_inv, G.left_inv]
  right_inv := fun v => by rw [G.right_inv, F.right_inv]
  map_adj := fun h => F.map_adj (G.map_adj h)
  map_adj_inv := fun h => G.map_adj_inv (F.map_adj_inv h)

/-- **`(comp F G).toFun` is the composite `F.toFun ∘ G.toFun`** (definitional). -/
theorem TorusAut.comp_toFun (n : Nat) [NeZero n] (F G : TorusAut n) (v : Torus n) :
    (TorusAut.comp n F G).toFun v = F.toFun (G.toFun v) := rfl

/-- **The normalized automorphism** `SignedPerm.act (σ⁻¹) ∘ torusMap φ` (`n ≥ 5`).
By `TorusAut.comp_toFun`,
`(normalizedAut n hn φ σ).toFun v = SignedPerm.act n (SignedPerm.inv σ) (torusMap n φ v)`. -/
def normalizedAut (n : Nat) [NeZero n] (hn : 5 ≤ n) (φ : BlackAut n) (σ : SignedPerm) : TorusAut n :=
  TorusAut.comp n (signedPermAut n (SignedPerm.inv σ)) (torusMapAut n hn φ)

/-- **The normalized automorphism of a rooted descent fixes the origin (`n ≥ 5`).**
The composite sends the origin to `SignedPerm.act (σ⁻¹) (torusMap φ origin)`;
`torusMap_rooted` collapses the inner map to the origin, and
`SignedPerm.act_origin` fixes it. -/
theorem normalizedAut_fixes_origin (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (σ : SignedPerm) (hroot : IsRooted φ) :
    (normalizedAut n hn φ σ).toFun (torusOrigin n) = torusOrigin n := by
  show SignedPerm.act n (SignedPerm.inv σ) (torusMap n φ (torusOrigin n)) = torusOrigin n
  rw [torusMap_rooted n hn φ hroot]
  exact SignedPerm.act_origin n (SignedPerm.inv σ)

/-- **The normalized automorphism fixes `E` when `σ` matches the descent's image
of `E` (`n ≥ 5`).**  The composite sends `E` to `SignedPerm.act (σ⁻¹) (torusMap φ E)`;
rewriting `torusMap φ E` back to `SignedPerm.act σ E` via `hE` and applying
`SignedPerm.act_inv_left` cancels the `σ⁻¹ ∘ σ`. -/
theorem normalizedAut_fixes_E (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (σ : SignedPerm)
    (hE : SignedPerm.act n σ (torusE n) = torusMap n φ (torusE n)) :
    (normalizedAut n hn φ σ).toFun (torusE n) = torusE n := by
  show SignedPerm.act n (SignedPerm.inv σ) (torusMap n φ (torusE n)) = torusE n
  rw [← hE]
  exact SignedPerm.act_inv_left n σ (torusE n)

/-- **The normalized automorphism fixes `N` when `σ` matches the descent's image
of `N` (`n ≥ 5`).**  Mirror of `normalizedAut_fixes_E` on the `N` step, using `hN`
and `SignedPerm.act_inv_left`. -/
theorem normalizedAut_fixes_N (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (σ : SignedPerm)
    (hN : SignedPerm.act n σ (torusN n) = torusMap n φ (torusN n)) :
    (normalizedAut n hn φ σ).toFun (torusN n) = torusN n := by
  show SignedPerm.act n (SignedPerm.inv σ) (torusMap n φ (torusN n)) = torusN n
  rw [← hN]
  exact SignedPerm.act_inv_left n σ (torusN n)

/-- **A `TorusAut` preserves and reflects adjacency.**  Packages the `map_adj`
field (reverse) and the new `map_adj_inv` field (forward) into a single `Iff`. -/
theorem TorusAut.map_adj_iff (n : Nat) [NeZero n] (F : TorusAut n) {u v : Torus n} :
    torusAdj n (F.toFun u) (F.toFun v) ↔ torusAdj n u v :=
  ⟨F.map_adj_inv, F.map_adj⟩

/-- **An origin-fixing `TorusAut` sends origin-neighbours to one of the four
directions.**  `map_adj` carries the edge `(origin, v)` to `(F origin, F v)`;
`hO` rewrites `F origin` back to the origin, and `torusAdj_origin_iff` identifies
the target. -/
theorem TorusAut.maps_origin_neighbor (n : Nat) [NeZero n] (F : TorusAut n)
    (hO : F.toFun (torusOrigin n) = torusOrigin n) {v : Torus n}
    (h : torusAdj n (torusOrigin n) v) :
    F.toFun v = torusE n ∨ F.toFun v = torusW n ∨ F.toFun v = torusN n ∨ F.toFun v = torusS n := by
  have h2 : torusAdj n (torusOrigin n) (F.toFun v) := by
    have := F.map_adj h            -- torusAdj (F O) (F v)
    rwa [hO] at this
  exact (torusAdj_origin_iff n (F.toFun v)).mp h2

/-- **An origin-fixing `TorusAut` preserves and reflects "has an off-origin common
neighbour".**  Forward: pull back a common neighbour `w'` by `F.invFun`; the
preimage avoids the origin (else applying `F` and `hO` would force `w' = origin`),
and adjacency reflects via `map_adj_inv` after `F.right_inv`.  Reverse: push the
witness `w` forward by `F.toFun`; it avoids the origin by injectivity + `hO`, and
adjacency preserves via `map_adj`. -/
theorem TorusAut.offOriginCommonNeighbor_iff (n : Nat) [NeZero n] (F : TorusAut n)
    (hO : F.toFun (torusOrigin n) = torusOrigin n) {u v : Torus n} :
    offOriginCommonNeighbor n (F.toFun u) (F.toFun v) ↔ offOriginCommonNeighbor n u v := by
  constructor
  · rintro ⟨w', hw', ha1, ha2⟩
    refine ⟨F.invFun w', ?_, ?_, ?_⟩
    · intro heq
      apply hw'
      rw [← F.right_inv w', heq, hO]      -- w' = F (F.invFun w') = F (origin) = origin
    · have : torusAdj n (F.toFun u) (F.toFun (F.invFun w')) := by rw [F.right_inv]; exact ha1
      exact F.map_adj_inv this
    · have : torusAdj n (F.toFun v) (F.toFun (F.invFun w')) := by rw [F.right_inv]; exact ha2
      exact F.map_adj_inv this
  · rintro ⟨w, hw, ha1, ha2⟩
    refine ⟨F.toFun w, ?_, F.map_adj ha1, F.map_adj ha2⟩
    intro heq
    apply hw
    apply F.injective
    rw [heq, hO]

/-! ### Remaining origin-neighbour distinctness and the `W`/`S` fixing theorems

The three distinctness facts not already proved in `SignedPerm.lean`
(`torusW ≠ torusN`, `torusW ≠ torusS`, `torusE ≠ torusS`), followed by the two
theorems showing an origin/`E`/`N`-fixing `TorusAut` also fixes `W` and `S`. -/

/-- **`torusW n ≠ torusN n` (`n ≥ 5`).**  First coordinates are `finPred n 0` and
`0`; `congrArg Prod.fst` of a supposed equality gives `finPred n 0 = 0`,
contradicting `finPred_zero_ne_zero`. -/
theorem torusW_ne_torusN (n : Nat) [NeZero n] (hn : 5 ≤ n) : torusW n ≠ torusN n := by
  intro h
  exact finPred_zero_ne_zero n hn (congrArg Prod.fst h)

/-- **`torusW n ≠ torusS n` (`n ≥ 5`).**  First coordinates are `finPred n 0` and
`0`; `congrArg Prod.fst` of a supposed equality gives `finPred n 0 = 0`,
contradicting `finPred_zero_ne_zero`. -/
theorem torusW_ne_torusS (n : Nat) [NeZero n] (hn : 5 ≤ n) : torusW n ≠ torusS n := by
  intro h
  exact finPred_zero_ne_zero n hn (congrArg Prod.fst h)

/-- **`torusE n ≠ torusS n` (`n ≥ 5`).**  First coordinates are `finSucc n 0` and
`0`; `congrArg Prod.fst` of a supposed equality gives `finSucc n 0 = 0`,
contradicting `finSucc_zero_ne_zero`. -/
theorem torusE_ne_torusS (n : Nat) [NeZero n] (hn : 5 ≤ n) : torusE n ≠ torusS n := by
  intro h
  exact finSucc_zero_ne_zero n hn (congrArg Prod.fst h)

/-- **An origin/`E`/`N`-fixing `TorusAut` also fixes `W` (`n ≥ 5`).**  `W` is an
origin neighbour, so its image is one of `E, W, N, S`.  It cannot be `E`
(injectivity would force `W = E`); it cannot be `N` or `S` (then `E` and the
image would have an off-origin common neighbour — `offOriginCommonNeighbor_E_N`
/`_E_S` — but `F` preserves the "no common neighbour with `E`" fact, since
`E = F E` and `¬ off E W`).  So the image is `W`. -/
theorem TorusAut.fixes_W (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n)
    (hO : F.toFun (torusOrigin n) = torusOrigin n) (hE : F.toFun (torusE n) = torusE n)
    (hN : F.toFun (torusN n) = torusN n) :
    F.toFun (torusW n) = torusW n := by
  have hWadj : torusAdj n (torusOrigin n) (torusW n) :=
    (torusAdj_origin_iff n _).mpr (Or.inr (Or.inl rfl))
  -- ¬ off E (F W), from ¬ off E W preserved (F E = E)
  have hno : ¬ offOriginCommonNeighbor n (torusE n) (F.toFun (torusW n)) := by
    intro hc
    rw [← hE] at hc
    exact (not_offOriginCommonNeighbor_E_W n hn) ((F.offOriginCommonNeighbor_iff n hO).mp hc)
  rcases F.maps_origin_neighbor n hO hWadj with hW | hW | hW | hW
  · -- F W = E ; injective ⇒ W = E, contra torusE_ne_torusW
    exact absurd (F.injective (hW.trans hE.symm)) (fun h => torusE_ne_torusW n hn h.symm)
  · exact hW                                  -- F W = W ✓
  · -- F W = N ; off E N is true, contra hno
    rw [hW] at hno; exact absurd (offOriginCommonNeighbor_E_N n hn) hno
  · -- F W = S ; off E S is true
    rw [hW] at hno; exact absurd (offOriginCommonNeighbor_E_S n hn) hno

/-- **An origin/`E`/`N`-fixing `TorusAut` also fixes `S` (`n ≥ 5`).**  Mirror of
`TorusAut.fixes_W` on the `S` step, played off `N`: `S` cannot map to `E` or `W`
(then `N` and the image would share an off-origin common neighbour — symmetric
`offOriginCommonNeighbor_E_N`/`_W_N`), and it cannot map to `N` (injectivity
would force `S = N`, contradicting `torusN_ne_torusS`).  So the image is `S`. -/
theorem TorusAut.fixes_S (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n)
    (hO : F.toFun (torusOrigin n) = torusOrigin n) (hE : F.toFun (torusE n) = torusE n)
    (hN : F.toFun (torusN n) = torusN n) :
    F.toFun (torusS n) = torusS n := by
  have hSadj : torusAdj n (torusOrigin n) (torusS n) :=
    (torusAdj_origin_iff n _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hno : ¬ offOriginCommonNeighbor n (torusN n) (F.toFun (torusS n)) := by
    intro hc
    rw [← hN] at hc
    exact (not_offOriginCommonNeighbor_N_S n hn) ((F.offOriginCommonNeighbor_iff n hO).mp hc)
  rcases F.maps_origin_neighbor n hO hSadj with hS | hS | hS | hS
  · -- F S = E ; off N E true (symm of off E N), contra hno
    rw [hS] at hno
    exact absurd (offOriginCommonNeighbor_symm n (offOriginCommonNeighbor_E_N n hn)) hno
  · -- F S = W ; off N W true (symm of off W N)
    rw [hS] at hno
    exact absurd (offOriginCommonNeighbor_symm n (offOriginCommonNeighbor_W_N n hn)) hno
  · -- F S = N ; injective ⇒ S = N, contra torusN_ne_torusS
    exact absurd (F.injective (hS.trans hN.symm)) (fun h => torusN_ne_torusS n hn h.symm)
  · exact hS                                  -- F S = S ✓

/-! ### Local cardinal-direction shifts on the torus

Named one-step shifts in the four cardinal directions plus the off-axis
north-east corner.  `tEast`/`tWest` move the first coordinate by `finSucc`/
`finPred`; `tNorth`/`tSouth` move the second; `tNE` moves both forward.  These
are the vertices of the unit square anchored at `u`. -/

/-- One step east: advance the first coordinate. -/
def tEast (n : Nat) [NeZero n] (u : Torus n) : Torus n := (finSucc n u.1, u.2)
/-- One step west: retard the first coordinate. -/
def tWest (n : Nat) [NeZero n] (u : Torus n) : Torus n := (finPred n u.1, u.2)
/-- One step north: advance the second coordinate. -/
def tNorth (n : Nat) [NeZero n] (u : Torus n) : Torus n := (u.1, finSucc n u.2)
/-- One step south: retard the second coordinate. -/
def tSouth (n : Nat) [NeZero n] (u : Torus n) : Torus n := (u.1, finPred n u.2)
/-- The north-east corner: advance both coordinates. -/
def tNE (n : Nat) [NeZero n] (u : Torus n) : Torus n := (finSucc n u.1, finSucc n u.2)

/-! ### `finSucc` and `finPred` are mutually inverse

Cyclic successor and predecessor cancel each way.  Each proof reduces the
double-`%n` value with `Fin.ext`, casing on whether the inner index has wrapped
(`x.val + 1 = n` resp. `x.val = 0`) before discharging with `omega`. -/

/-- **`finPred ∘ finSucc = id`.**  `((x.val+1)%n + n - 1)%n = x.val`.  If
`x.val + 1 < n` the inner `%n` is the identity and `(x.val + 1 + n - 1)%n =
(x.val + n)%n = x.val` (`Nat.add_mod_right`, `Nat.mod_eq_of_lt`); if
`x.val + 1 = n` the inner step is `0`, and `(0 + n - 1)%n = n - 1 = x.val`. -/
theorem finPred_finSucc (n : Nat) [NeZero n] (x : Fin n) : finPred n (finSucc n x) = x := by
  apply Fin.ext
  simp only [finPred, finSucc]
  rcases Nat.lt_or_ge ((x : Nat) + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    have h1 : (x : Nat) + 1 + n - 1 = (x : Nat) + n := by omega
    rw [h1, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt x.isLt
  · have hx : (x : Nat) + 1 = n := by have := x.isLt; omega
    rw [hx, Nat.mod_self]
    have h2 : 0 + n - 1 = n - 1 := by omega
    rw [h2, Nat.mod_eq_of_lt (by have := x.isLt; omega : n - 1 < n)]
    omega

/-- **`finSucc ∘ finPred = id`.**  `((x.val+n-1)%n + 1)%n = x.val`.  If
`x.val = 0` the inner step is `n - 1`, and `(n - 1 + 1)%n = n%n = 0`; otherwise
`(x.val + n - 1)%n = (x.val - 1) + n` reduces to `x.val - 1`
(`Nat.add_mod_right`), and `(x.val - 1 + 1)%n = x.val`. -/
theorem finSucc_finPred (n : Nat) [NeZero n] (x : Fin n) : finSucc n (finPred n x) = x := by
  apply Fin.ext
  simp only [finSucc, finPred]
  rcases Nat.eq_zero_or_pos (x : Nat) with hx | hx
  · rw [hx]
    have h0 : 0 + n - 1 = n - 1 := by omega
    rw [h0, Nat.mod_eq_of_lt (by have := pos_of_neZero n; omega : n - 1 < n)]
    have h1 : n - 1 + 1 = n := by have := pos_of_neZero n; omega
    rw [h1, Nat.mod_self]
  · have h1 : (x : Nat) + n - 1 = ((x : Nat) - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := x.isLt; omega : (x : Nat) - 1 < n)]
    have h2 : (x : Nat) - 1 + 1 = (x : Nat) := by omega
    rw [h2, Nat.mod_eq_of_lt x.isLt]

/-! ### Index distinctness helpers (`n ≥ 5`)

The `≠` facts the diagonal common-neighbour lemma below needs.  Each takes
`.val` of a supposed equality, reduces the `%n` (casing on whether the index
wrapped), and contradicts with `omega` using `5 ≤ n`. -/

/-- **`finSucc x ≠ x` (`n ≥ 5`).**  `(x.val+1)%n = x.val` is impossible: if no
wrap it says `x.val + 1 = x.val`; if `x.val + 1 = n` it says `0 = x.val` with
`n ≥ 5`. -/
theorem finSucc_ne_self (n : Nat) [NeZero n] (hn : 5 ≤ n) (x : Fin n) : finSucc n x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finSucc] at hv
  have hx := x.isLt
  rcases Nat.lt_or_ge ((x : Nat) + 1) n with hb | hb
  · rw [Nat.mod_eq_of_lt hb] at hv; omega
  · have he : (x : Nat) + 1 = n := by omega
    rw [he, Nat.mod_self] at hv; omega

/-- **`finSucc (finSucc x) ≠ x` (`n ≥ 5`).**  `(x.val+2)%n = x.val` would force
`n ≤ 2`.  Casing on the two possible wraps of the inner and outer step, every
branch contradicts `5 ≤ n` by `omega`. -/
theorem finSucc_finSucc_ne_self (n : Nat) [NeZero n] (hn : 5 ≤ n) (x : Fin n) :
    finSucc n (finSucc n x) ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finSucc] at hv
  have hx := x.isLt
  rcases Nat.lt_or_ge ((x : Nat) + 1) n with hb | hb
  · rw [Nat.mod_eq_of_lt hb] at hv
    rcases Nat.lt_or_ge ((x : Nat) + 1 + 1) n with hc | hc
    · rw [Nat.mod_eq_of_lt hc] at hv; omega
    · have he : (x : Nat) + 1 + 1 = n := by omega
      rw [he, Nat.mod_self] at hv; omega
  · have he : (x : Nat) + 1 = n := by omega
    rw [he, Nat.mod_self] at hv
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < n)] at hv; omega

/-- **`finSucc x ≠ finPred x` (`n ≥ 5`).**  `(x.val+1)%n = (x.val+n-1)%n` would
force `n ≤ 2`.  After reducing the predecessor to `x.val - 1` (or `n - 1` when
`x.val = 0`) and casing on the successor's wrap, `omega` closes with `5 ≤ n`. -/
theorem finSucc_ne_finPred (n : Nat) [NeZero n] (hn : 5 ≤ n) (x : Fin n) :
    finSucc n x ≠ finPred n x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finSucc, finPred] at hv
  have hx := x.isLt
  rcases Nat.eq_zero_or_pos (x : Nat) with hz | hpos
  · rw [hz] at hv
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < n)] at hv
    have h0 : 0 + n - 1 = n - 1 := by omega
    rw [h0, Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv; omega
  · have hpv : ((x : Nat) + n - 1) % n = (x : Nat) - 1 := by
      have h1 : (x : Nat) + n - 1 = ((x : Nat) - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (x : Nat) - 1 < n)]
    rw [hpv] at hv
    rcases Nat.lt_or_ge ((x : Nat) + 1) n with hb | hb
    · rw [Nat.mod_eq_of_lt hb] at hv; omega
    · have he : (x : Nat) + 1 = n := by omega
      rw [he, Nat.mod_self] at hv; omega

/-! ### The diagonal common-neighbour lemma

The unit-square primitive: a vertex adjacent to both `tEast u` and `tNorth u`
is either `u` itself (the shared south-west corner) or `tNE u` (the shared
north-east corner). -/

/-- **A common neighbour of `tEast u` and `tNorth u` is `u` or `tNE u`
(`n ≥ 5`).**  Matching the four `torusAdj` disjuncts of each hypothesis gives
sixteen cases.  Two are productive: `tEast`'s west neighbour is `u` (by
`finPred_finSucc`) and `tEast`'s north neighbour is `tNE u` (definitionally).
The other fourteen force a coordinate clash refuted by `finSucc_ne_self`,
`finSucc_finSucc_ne_self`, or `finSucc_ne_finPred`. -/
theorem diag_common_unique_NE (n : Nat) [NeZero n] (hn : 5 ≤ n) (u : Torus n) {w : Torus n}
    (hE : torusAdj n (tEast n u) w) (hN : torusAdj n (tNorth n u) w) :
    w = u ∨ w = tNE n u := by
  simp only [torusAdj, tEast, tNorth] at hE hN
  rcases hE with hE|hE|hE|hE <;> rcases hN with hN|hN|hN|hN <;>
    first
    | (exact Or.inr hE)
    | (refine Or.inl ?_; rw [hE]; rw [finPred_finSucc])
    | (exfalso; rw [hE] at hN; rw [Prod.mk.injEq] at hN; obtain ⟨h1, h2⟩ := hN
       first
       | exact finSucc_ne_self n hn (finSucc n u.1) h1
       | exact finSucc_ne_self n hn u.1 h1
       | exact finSucc_ne_self n hn u.2 h2.symm
       | exact finSucc_finSucc_ne_self n hn u.1 h1
       | exact finSucc_ne_finPred n hn u.2 h2.symm)

/-! ### Square completion for an automorphism

An automorphism fixing the three corners `u`, `tEast u`, `tNorth u` of a unit
square also fixes the fourth corner `tNE u`. -/

/-- **An automorphism fixing `u`, `tEast u`, `tNorth u` fixes `tNE u`
(`n ≥ 5`).**  `F (tNE u)` is a common neighbour of `tEast u` and `tNorth u`
(adjacency preservation plus the two fixed corners), so by
`diag_common_unique_NE` it is `u` or `tNE u`.  It cannot be `u`: injectivity and
`F u = u` would force `tNE u = u`, contradicting `finSucc_ne_self` on the first
coordinate.  Hence it is `tNE u`. -/
theorem TorusAut.fix_NE_of_fix_square_corner (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (F : TorusAut n) (u : Torus n) (hu : F.toFun u = u)
    (hE : F.toFun (tEast n u) = tEast n u) (hN : F.toFun (tNorth n u) = tNorth n u) :
    F.toFun (tNE n u) = tNE n u := by
  have hAdjE : torusAdj n (tEast n u) (F.toFun (tNE n u)) := by
    rw [← hE]; apply F.map_adj
    show torusAdj n (tEast n u) (tNE n u)
    simp only [torusAdj, tEast, tNE]
    exact Or.inr (Or.inr (Or.inl trivial))
  have hAdjN : torusAdj n (tNorth n u) (F.toFun (tNE n u)) := by
    rw [← hN]; apply F.map_adj
    show torusAdj n (tNorth n u) (tNE n u)
    simp only [torusAdj, tNorth, tNE]
    exact Or.inl trivial
  rcases diag_common_unique_NE n hn u hAdjE hAdjN with h | h
  · exfalso
    have hfix : tNE n u = u := F.injective (by rw [h, hu])
    exact finSucc_ne_self n hn u.1 (congrArg Prod.fst hfix)
  · exact h

/-! ### The south-east corner: definition, distinctness helper, diagonal lemma,
and square completion

The `south-east` mirror of the north-east material above.  `tSE` advances the
first coordinate (`finSucc`) and retards the second (`finPred`).  The diagonal
common-neighbour lemma and square-completion theorem are the exact `tSouth`
(retard coord 2) analogues of the `tNorth`-based `diag_common_unique_NE` /
`TorusAut.fix_NE_of_fix_square_corner`. -/

/-- The south-east corner: advance the first coordinate, retard the second. -/
def tSE (n : Nat) [NeZero n] (u : Torus n) : Torus n := (finSucc n u.1, finPred n u.2)

/-- **`finPred x ≠ x` (`n ≥ 5`).**  `(x.val+n-1)%n = x.val` is impossible: if
`x.val = 0` it says `n - 1 = 0` (so `n = 1`); otherwise the predecessor reduces
to `x.val - 1`, giving `x.val - 1 = x.val`.  The `finPred` mirror of
`finSucc_ne_self`; the predecessor reduction is the same as in
`finSucc_ne_finPred`. -/
theorem finPred_ne_self (n : Nat) [NeZero n] (hn : 5 ≤ n) (x : Fin n) : finPred n x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finPred] at hv
  have hx := x.isLt
  rcases Nat.eq_zero_or_pos (x : Nat) with hz | hpos
  · rw [hz] at hv
    have h0 : 0 + n - 1 = n - 1 := by omega
    rw [h0, Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv; omega
  · have hpv : ((x : Nat) + n - 1) % n = (x : Nat) - 1 := by
      have h1 : (x : Nat) + n - 1 = ((x : Nat) - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (x : Nat) - 1 < n)]
    rw [hpv] at hv; omega

/-- **A common neighbour of `tEast u` and `tSouth u` is `u` or `tSE u`
(`n ≥ 5`).**  The `tSouth` mirror of `diag_common_unique_NE`.  Matching the four
`torusAdj` disjuncts of each hypothesis gives sixteen cases.  Two are
productive: `tEast`'s west neighbour is `u` (by `finPred_finSucc`) and `tEast`'s
south neighbour is `tSE u` (definitionally, the 4th `torusAdj` disjunct).  The
other fourteen force a coordinate clash refuted by `finSucc_ne_self`,
`finSucc_finSucc_ne_self`, `finSucc_ne_finPred`, or `finPred_ne_self`. -/
theorem diag_common_unique_SE (n : Nat) [NeZero n] (hn : 5 ≤ n) (u : Torus n) {w : Torus n}
    (hE : torusAdj n (tEast n u) w) (hS : torusAdj n (tSouth n u) w) :
    w = u ∨ w = tSE n u := by
  simp only [torusAdj, tEast, tSouth, tSE] at hE hS ⊢
  rcases hE with hE|hE|hE|hE <;> rcases hS with hS|hS|hS|hS <;>
    first
    | (exact Or.inr hE)
    | (refine Or.inl ?_; rw [hE]; rw [finPred_finSucc])
    | (exfalso; rw [hE] at hS; rw [Prod.mk.injEq] at hS; obtain ⟨h1, h2⟩ := hS
       first
       | exact finSucc_ne_self n hn (finSucc n u.1) h1
       | exact finSucc_ne_self n hn u.1 h1
       | exact finSucc_finSucc_ne_self n hn u.1 h1
       | exact finSucc_ne_finPred n hn u.1 h1
       | exact finSucc_ne_finPred n hn u.2 h2
       | exact finPred_ne_self n hn u.2 h2.symm)

/-- **An automorphism fixing `u`, `tEast u`, `tSouth u` fixes `tSE u`
(`n ≥ 5`).**  The `tSouth` mirror of `TorusAut.fix_NE_of_fix_square_corner`.
`F (tSE u)` is a common neighbour of `tEast u` and `tSouth u` (adjacency
preservation plus the two fixed corners): `torusAdj n (tEast u) (tSE u)` is the
4th disjunct (`tEast`'s south neighbour) and `torusAdj n (tSouth u) (tSE u)` is
the 1st disjunct (`tSouth`'s east neighbour).  By `diag_common_unique_SE` it is
`u` or `tSE u`; it cannot be `u` (injectivity and `F u = u` would force
`tSE u = u`, contradicting `finSucc_ne_self` on the first coordinate).  Hence it
is `tSE u`. -/
theorem TorusAut.fix_SE_of_fix_square_corner (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (F : TorusAut n) (u : Torus n) (hu : F.toFun u = u)
    (hE : F.toFun (tEast n u) = tEast n u) (hS : F.toFun (tSouth n u) = tSouth n u) :
    F.toFun (tSE n u) = tSE n u := by
  have hAdjE : torusAdj n (tEast n u) (F.toFun (tSE n u)) := by
    rw [← hE]; apply F.map_adj
    show torusAdj n (tEast n u) (tSE n u)
    simp only [torusAdj, tEast, tSE]
    exact Or.inr (Or.inr (Or.inr trivial))
  have hAdjS : torusAdj n (tSouth n u) (F.toFun (tSE n u)) := by
    rw [← hS]; apply F.map_adj
    show torusAdj n (tSouth n u) (tSE n u)
    simp only [torusAdj, tSouth, tSE]
    exact Or.inl trivial
  rcases diag_common_unique_SE n hn u hAdjE hAdjS with h | h
  · exfalso
    have hfix : tSE n u = u := F.injective (by rw [h, hu])
    exact finSucc_ne_self n hn u.1 (congrArg Prod.fst hfix)
  · exact h

/-! ### General-`u` direction distinctness and the fourth-neighbour primitive

The three `tEast`-vs-other distinctness facts at an arbitrary `u` (the
arbitrary-base analogues of the origin-based `torusE_ne_*` facts), followed by
the fourth-neighbour primitive: a `TorusAut` fixing `u`, `tWest u`, `tNorth u`,
`tSouth u` also fixes the remaining neighbour `tEast u`. -/

/-- **`tEast u ≠ tWest u` (`n ≥ 5`).**  First coordinates are `finSucc n u.1` and
`finPred n u.1`; `congrArg Prod.fst` of a supposed equality contradicts
`finSucc_ne_finPred`. -/
theorem tEast_ne_tWest (n : Nat) [NeZero n] (hn : 5 ≤ n) (u : Torus n) : tEast n u ≠ tWest n u := by
  intro h; exact finSucc_ne_finPred n hn u.1 (congrArg Prod.fst h)

/-- **`tEast u ≠ tNorth u` (`n ≥ 5`).**  First coordinates are `finSucc n u.1` and
`u.1`; `congrArg Prod.fst` of a supposed equality contradicts `finSucc_ne_self`. -/
theorem tEast_ne_tNorth (n : Nat) [NeZero n] (hn : 5 ≤ n) (u : Torus n) : tEast n u ≠ tNorth n u := by
  intro h; exact finSucc_ne_self n hn u.1 (congrArg Prod.fst h)

/-- **`tEast u ≠ tSouth u` (`n ≥ 5`).**  First coordinates are `finSucc n u.1` and
`u.1`; `congrArg Prod.fst` of a supposed equality contradicts `finSucc_ne_self`. -/
theorem tEast_ne_tSouth (n : Nat) [NeZero n] (hn : 5 ≤ n) (u : Torus n) : tEast n u ≠ tSouth n u := by
  intro h; exact finSucc_ne_self n hn u.1 (congrArg Prod.fst h)

/-- **A `TorusAut` fixing `u`, `tWest u`, `tNorth u`, `tSouth u` fixes `tEast u`
(`n ≥ 5`).**  `tEast u` is an `u`-neighbour, so `F (tEast u)` is adjacent to
`F u = u`, hence one of the four `torusAdj` disjuncts at `u`: `tEast u`, `tWest u`,
`tNorth u`, `tSouth u`.  It cannot be `tWest`/`tNorth`/`tSouth` (injectivity with
the three fixed neighbours would force `tEast u` equal to one of them,
contradicting `tEast_ne_tWest`/`tEast_ne_tNorth`/`tEast_ne_tSouth`).  Hence it is
`tEast u`. -/
theorem TorusAut.fix_E_of_fix_WNS (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n) (u : Torus n)
    (hu : F.toFun u = u) (hW : F.toFun (tWest n u) = tWest n u)
    (hN : F.toFun (tNorth n u) = tNorth n u) (hS : F.toFun (tSouth n u) = tSouth n u) :
    F.toFun (tEast n u) = tEast n u := by
  have hadj : torusAdj n u (F.toFun (tEast n u)) := by
    have h := F.map_adj (show torusAdj n u (tEast n u) from Or.inl rfl)
    rwa [hu] at h
  rcases hadj with h | h | h | h
  · exact h
  · exact absurd (F.injective (h.trans hW.symm)) (tEast_ne_tWest n hn u)
  · exact absurd (F.injective (h.trans hN.symm)) (tEast_ne_tNorth n hn u)
  · exact absurd (F.injective (h.trans hS.symm)) (tEast_ne_tSouth n hn u)

/-- **`tNorth u ≠ tEast u` (`n ≥ 5`).**  Second coordinates are `finSucc n u.2` and
`u.2`; `congrArg Prod.snd` of a supposed equality contradicts `finSucc_ne_self`. -/
theorem tNorth_ne_tEast (n : Nat) [NeZero n] (hn : 5 ≤ n) (u : Torus n) : tNorth n u ≠ tEast n u := by
  intro h; exact finSucc_ne_self n hn u.2 (congrArg Prod.snd h)

/-- **`tNorth u ≠ tWest u` (`n ≥ 5`).**  Second coordinates are `finSucc n u.2` and
`u.2`; `congrArg Prod.snd` of a supposed equality contradicts `finSucc_ne_self`. -/
theorem tNorth_ne_tWest (n : Nat) [NeZero n] (hn : 5 ≤ n) (u : Torus n) : tNorth n u ≠ tWest n u := by
  intro h; exact finSucc_ne_self n hn u.2 (congrArg Prod.snd h)

/-- **`tNorth u ≠ tSouth u` (`n ≥ 5`).**  Second coordinates are `finSucc n u.2` and
`finPred n u.2`; `congrArg Prod.snd` of a supposed equality contradicts
`finSucc_ne_finPred`. -/
theorem tNorth_ne_tSouth (n : Nat) [NeZero n] (hn : 5 ≤ n) (u : Torus n) : tNorth n u ≠ tSouth n u := by
  intro h; exact finSucc_ne_finPred n hn u.2 (congrArg Prod.snd h)

/-- **A `TorusAut` fixing `u`, `tEast u`, `tSouth u`, `tWest u` fixes `tNorth u`
(`n ≥ 5`).**  `tNorth u` is an `u`-neighbour, so `F (tNorth u)` is adjacent to
`F u = u`, hence one of the four `torusAdj` disjuncts at `u`: `tEast u`, `tWest u`,
`tNorth u`, `tSouth u`.  It cannot be `tEast`/`tWest`/`tSouth` (injectivity with
the three fixed neighbours would force `tNorth u` equal to one of them,
contradicting `tNorth_ne_tEast`/`tNorth_ne_tWest`/`tNorth_ne_tSouth`).  Hence it is
`tNorth u`. -/
theorem TorusAut.fix_N_of_fix_ESW (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n) (u : Torus n)
    (hu : F.toFun u = u) (hE : F.toFun (tEast n u) = tEast n u)
    (hS : F.toFun (tSouth n u) = tSouth n u) (hW : F.toFun (tWest n u) = tWest n u) :
    F.toFun (tNorth n u) = tNorth n u := by
  have hadj : torusAdj n u (F.toFun (tNorth n u)) := by
    have h := F.map_adj (show torusAdj n u (tNorth n u) from Or.inr (Or.inr (Or.inl rfl)))
    rwa [hu] at h
  rcases hadj with h | h | h | h
  · exact absurd (F.injective (h.trans hE.symm)) (tNorth_ne_tEast n hn u)
  · exact absurd (F.injective (h.trans hW.symm)) (tNorth_ne_tWest n hn u)
  · exact h
  · exact absurd (F.injective (h.trans hS.symm)) (tNorth_ne_tSouth n hn u)

/-! ### A `Nat`-coordinate constructor for torus points and its step laws

`torusOfNat n i j` builds the torus point `(i mod n, j mod n)` directly from
natural numbers, so a grid walk can be addressed by ordinary `Nat` indices.  The
two `Nat`-mod helpers (`nat_mod_add_one`, `nat_mod_succ_pred`) are the arithmetic
facts that let the four cardinal shifts act by `±1` on those indices; the base
and step lemmas below pin `torusOfNat` to `torusOrigin`/`torusE`/`torusN` and
show each shift increments/decrements the corresponding index. -/

/-- **The torus point with `Nat` coordinates `(i mod n, j mod n)`.** -/
def torusOfNat (n : Nat) [NeZero n] (i j : Nat) : Torus n :=
  (⟨i % n, Nat.mod_lt _ (pos_of_neZero n)⟩, ⟨j % n, Nat.mod_lt _ (pos_of_neZero n)⟩)

/-- **`(i mod n + 1) mod n = (i + 1) mod n`.**  Push `% n` through the sum
(`Nat.add_mod`), collapse the double reduction `i % n % n = i % n`
(`Nat.mod_mod_of_dvd`), and fold the sum back (`← Nat.add_mod`). -/
theorem nat_mod_add_one (n : Nat) [NeZero n] (i : Nat) : (i % n + 1) % n = (i + 1) % n := by
  rw [Nat.add_mod, Nat.mod_mod_of_dvd i (Nat.dvd_refl n), ← Nat.add_mod]

/-- **`((i + 1) mod n + n - 1) mod n = i mod n`.**  No case split: with `n ≥ 1`,
`(i+1) % n + n - 1 = (i+1) % n + (n - 1)`; rewrite the `n - 1` summand as
`(n - 1) % n` (it is `< n`), fold the whole sum under one `% n`
(`← Nat.add_mod`), simplify `(i + 1) + (n - 1) = i + n`, and finish with
`Nat.add_mod_right`. -/
theorem nat_mod_succ_pred (n : Nat) [NeZero n] (i : Nat) : ((i + 1) % n + n - 1) % n = i % n := by
  have hpos := pos_of_neZero n
  have hsub : (i + 1) % n + n - 1 = (i + 1) % n + (n - 1) := by omega
  rw [hsub]
  rw [show (n - 1) = (n - 1) % n from (Nat.mod_eq_of_lt (by omega : n - 1 < n)).symm]
  rw [← Nat.add_mod]
  have heq : (i + 1) + (n - 1) = i + n := by omega
  rw [heq, Nat.add_mod_right]

/-- **`torusOfNat n 0 0 = torusOrigin n`.**  Rewrite the origin to `(0, 0)`; each
coordinate is `0 % n = 0` (`Nat.zero_mod`), matched by `Fin.ext`. -/
theorem torusOfNat_zero_zero (n : Nat) [NeZero n] : torusOfNat n 0 0 = torusOrigin n := by
  rw [torusOrigin_eq_zero]
  apply Prod.ext
  · apply Fin.ext; show (0 : Nat) % n = (0 : Fin n).val; rw [Nat.zero_mod, Fin.val_zero]
  · apply Fin.ext; show (0 : Nat) % n = (0 : Fin n).val; rw [Nat.zero_mod, Fin.val_zero]

/-- **`torusOfNat n 1 0 = torusE n`.**  `torusE`'s first coordinate is
`(finSucc n 0).val = (0 + 1) % n = 1 % n` and its second is `0 = 0 % n`; matched
coordinatewise by `Fin.ext`. -/
theorem torusOfNat_one_zero (n : Nat) [NeZero n] : torusOfNat n 1 0 = torusE n := by
  apply Prod.ext
  · apply Fin.ext
    show (1 : Nat) % n = ((finSucc n 0).val)
    show (1 : Nat) % n = ((0 : Fin n).val + 1) % n
    rw [Fin.val_zero]
  · apply Fin.ext
    show (0 : Nat) % n = (0 : Fin n).val
    rw [Nat.zero_mod, Fin.val_zero]

/-- **`torusOfNat n 0 1 = torusN n`.**  Mirror of `torusOfNat_one_zero` on the
second coordinate: `torusN`'s second coordinate is `(finSucc n 0).val = 1 % n`
and its first is `0 = 0 % n`. -/
theorem torusOfNat_zero_one (n : Nat) [NeZero n] : torusOfNat n 0 1 = torusN n := by
  apply Prod.ext
  · apply Fin.ext
    show (0 : Nat) % n = (0 : Fin n).val
    rw [Nat.zero_mod, Fin.val_zero]
  · apply Fin.ext
    show (1 : Nat) % n = ((finSucc n 0).val)
    show (1 : Nat) % n = ((0 : Fin n).val + 1) % n
    rw [Fin.val_zero]

/-- **`tEast` increments the first `Nat` index.**  The first coordinate is
`(i % n + 1) % n = (i + 1) % n` (`nat_mod_add_one`); the second is unchanged
(`rfl`). -/
theorem tEast_torusOfNat (n : Nat) [NeZero n] (i j : Nat) :
    tEast n (torusOfNat n i j) = torusOfNat n (i+1) j := by
  apply Prod.ext
  · apply Fin.ext
    show ((i % n) + 1) % n = (i + 1) % n
    exact nat_mod_add_one n i
  · rfl

/-- **`tNorth` increments the second `Nat` index.**  Mirror of
`tEast_torusOfNat` on the second coordinate, via `nat_mod_add_one`. -/
theorem tNorth_torusOfNat (n : Nat) [NeZero n] (i j : Nat) :
    tNorth n (torusOfNat n i j) = torusOfNat n i (j+1) := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    show ((j % n) + 1) % n = (j + 1) % n
    exact nat_mod_add_one n j

/-- **`tWest` undoes a first-index increment.**  The first coordinate is
`((i + 1) % n + n - 1) % n = i % n` (`nat_mod_succ_pred`); the second is
unchanged. -/
theorem tWest_torusOfNat_succ (n : Nat) [NeZero n] (i j : Nat) :
    tWest n (torusOfNat n (i+1) j) = torusOfNat n i j := by
  apply Prod.ext
  · apply Fin.ext
    show ((i + 1) % n + n - 1) % n = i % n
    exact nat_mod_succ_pred n i
  · rfl

/-- **`tSouth` undoes a second-index increment.**  Mirror of
`tWest_torusOfNat_succ` on the second coordinate, via `nat_mod_succ_pred`. -/
theorem tSouth_torusOfNat_succ (n : Nat) [NeZero n] (i j : Nat) :
    tSouth n (torusOfNat n i (j+1)) = torusOfNat n i j := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    show ((j + 1) % n + n - 1) % n = j % n
    exact nat_mod_succ_pred n j

/-- **`tSouth` at second index `0` wraps to `n - 1`.**  The second coordinate is
`(finPred n ⟨0 % n, _⟩).val = (0 % n + n - 1) % n`; `Nat.zero_mod` and
`Nat.zero_add` reduce this to `(n - 1) % n`, the second coordinate of
`torusOfNat n i (n - 1)`. -/
theorem tSouth_torusOfNat_zero (n : Nat) [NeZero n] (i : Nat) :
    tSouth n (torusOfNat n i 0) = torusOfNat n i (n-1) := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    show ((0 : Nat) % n + n - 1) % n = (n - 1) % n
    rw [Nat.zero_mod, Nat.zero_add]

/-! ### Fixed-point predicates and grid-walk strip/row bases

`fixedAt n F i j` says the bundled automorphism `F` fixes the `Nat`-addressed
grid point `(i, j)`.  `stripFixed n F i` is the three-point seed for a row
(columns `0`, `1`, `n - 1`); `rowFixed n F j` says the whole row `j` is fixed.
The coordinate helpers below pin the wrap point `(0, n - 1)` to `torusS` and
identify the north-east / south-east corners in `Nat` coordinates; the two base
lemmas establish `stripFixed` at rows `0` and `1` from the origin/`E`/`N`-fixing
data using the square-completion theorems. -/

/-- **`F` fixes the `Nat`-addressed grid point `(i, j)`.** -/
def fixedAt (n : Nat) [NeZero n] (F : TorusAut n) (i j : Nat) : Prop :=
  F.toFun (torusOfNat n i j) = torusOfNat n i j

/-- **The three-point strip seed for row `i`**: columns `0`, `1`, and `n - 1`
are all fixed. -/
def stripFixed (n : Nat) [NeZero n] (F : TorusAut n) (i : Nat) : Prop :=
  fixedAt n F i 0 ∧ fixedAt n F i 1 ∧ fixedAt n F i (n - 1)

/-- **Every column of row `j` is fixed.** -/
def rowFixed (n : Nat) [NeZero n] (F : TorusAut n) (j : Nat) : Prop :=
  ∀ i : Nat, fixedAt n F i j

/-- **`torusOfNat n 0 (n-1) = torusS n`.**  `torusS n = (0, finPred n 0)`.  The
first coordinates are `0 % n = 0 = (0 : Fin n).val`; the second are
`(n - 1) % n = (0 + n - 1) % n = (finPred n 0).val` (`Fin.val_zero`,
`Nat.zero_add`).  Matched coordinatewise by `Fin.ext`. -/
theorem torusOfNat_zero_pred (n : Nat) [NeZero n] : torusOfNat n 0 (n-1) = torusS n := by
  apply Prod.ext
  · apply Fin.ext
    show (0 : Nat) % n = (0 : Fin n).val
    rw [Nat.zero_mod, Fin.val_zero]
  · apply Fin.ext
    show (n - 1) % n = ((0 : Fin n).val + n - 1) % n
    rw [Fin.val_zero, Nat.zero_add]

/-- **`tNE` increments both `Nat` indices.**  Each coordinate is
`(k % n + 1) % n = (k + 1) % n` (`nat_mod_add_one`), matched by `Fin.ext`. -/
theorem tNE_torusOfNat (n : Nat) [NeZero n] (i j : Nat) :
    tNE n (torusOfNat n i j) = torusOfNat n (i+1) (j+1) := by
  apply Prod.ext
  · apply Fin.ext
    show ((i % n) + 1) % n = (i + 1) % n
    exact nat_mod_add_one n i
  · apply Fin.ext
    show ((j % n) + 1) % n = (j + 1) % n
    exact nat_mod_add_one n j

/-- **`tSE` at second index `0` increments the first index and wraps the second
to `n - 1`.**  The first coordinate is `(i % n + 1) % n = (i + 1) % n`
(`nat_mod_add_one`); the second is `(0 % n + n - 1) % n = (n - 1) % n`
(`Nat.zero_mod`, `Nat.zero_add`).  Matched coordinatewise by `Fin.ext`. -/
theorem tSE_torusOfNat_zero (n : Nat) [NeZero n] (i : Nat) :
    tSE n (torusOfNat n i 0) = torusOfNat n (i+1) (n-1) := by
  apply Prod.ext
  · apply Fin.ext
    show ((i % n) + 1) % n = (i + 1) % n
    exact nat_mod_add_one n i
  · apply Fin.ext
    show ((0 : Nat) % n + n - 1) % n = (n - 1) % n
    rw [Nat.zero_mod, Nat.zero_add]

/-- **The strip seed holds at row `0`.**  Column `0` is the origin (`hO`),
column `1` is `torusN` (`torusOfNat_zero_one`, `hN`), and column `n - 1` is
`torusS`, fixed by `TorusAut.fixes_S`. -/
theorem stripFixed_zero (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n)
    (hO : F.toFun (torusOrigin n) = torusOrigin n) (hE : F.toFun (torusE n) = torusE n)
    (hN : F.toFun (torusN n) = torusN n) : stripFixed n F 0 := by
  refine ⟨?_, ?_, ?_⟩
  · show F.toFun (torusOfNat n 0 0) = torusOfNat n 0 0; rw [torusOfNat_zero_zero]; exact hO
  · show F.toFun (torusOfNat n 0 1) = torusOfNat n 0 1; rw [torusOfNat_zero_one]; exact hN
  · show F.toFun (torusOfNat n 0 (n-1)) = torusOfNat n 0 (n-1)
    rw [torusOfNat_zero_pred]; exact F.fixes_S n hn hO hE hN

/-- **The strip seed holds at row `1`.**  Column `0` is `torusE`
(`torusOfNat_one_zero`, `hE`).  Column `1` is the north-east corner of the origin
`tNE (torusOrigin n)`, fixed by `TorusAut.fix_NE_of_fix_square_corner` at
`u = torusOrigin n` (whose `tEast`/`tNorth` corners are `torusE`/`torusN`).
Column `n - 1` is the south-east corner `tSE (torusOrigin n)`, fixed by
`TorusAut.fix_SE_of_fix_square_corner` (whose `tSouth` corner is `torusS`,
fixed by `TorusAut.fixes_S`). -/
theorem stripFixed_one (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n)
    (hO : F.toFun (torusOrigin n) = torusOrigin n) (hE : F.toFun (torusE n) = torusE n)
    (hN : F.toFun (torusN n) = torusN n) : stripFixed n F 1 := by
  have hS := F.fixes_S n hn hO hE hN
  refine ⟨?_, ?_, ?_⟩
  · show F.toFun (torusOfNat n 1 0) = torusOfNat n 1 0; rw [torusOfNat_one_zero]; exact hE
  · show F.toFun (torusOfNat n 1 1) = torusOfNat n 1 1
    have h11 : torusOfNat n 1 1 = tNE n (torusOrigin n) := by
      rw [← torusOfNat_zero_zero]; exact (tNE_torusOfNat n 0 0).symm
    rw [h11]
    apply F.fix_NE_of_fix_square_corner n hn (torusOrigin n) hO
    · show F.toFun (tEast n (torusOrigin n)) = tEast n (torusOrigin n)
      have hte : tEast n (torusOrigin n) = torusE n := by rw [torusOrigin_eq_zero]; rfl
      rw [hte]; exact hE
    · show F.toFun (tNorth n (torusOrigin n)) = tNorth n (torusOrigin n)
      have htn : tNorth n (torusOrigin n) = torusN n := by rw [torusOrigin_eq_zero]; rfl
      rw [htn]; exact hN
  · show F.toFun (torusOfNat n 1 (n-1)) = torusOfNat n 1 (n-1)
    have h1p : torusOfNat n 1 (n-1) = tSE n (torusOrigin n) := by
      rw [← torusOfNat_zero_zero]; exact (tSE_torusOfNat_zero n 0).symm
    rw [h1p]
    apply F.fix_SE_of_fix_square_corner n hn (torusOrigin n) hO
    · show F.toFun (tEast n (torusOrigin n)) = tEast n (torusOrigin n)
      have hte : tEast n (torusOrigin n) = torusE n := by rw [torusOrigin_eq_zero]; rfl
      rw [hte]; exact hE
    · show F.toFun (tSouth n (torusOrigin n)) = tSouth n (torusOrigin n)
      have hts : tSouth n (torusOrigin n) = torusS n := by rw [torusOrigin_eq_zero]; rfl
      rw [hts]; exact hS

/-! ### Strip-walk induction: every strip seed is fixed

The strip seed propagates east by one row: from `stripFixed i` and
`stripFixed (i+1)` it follows that `stripFixed (i+2)` holds.  Column `0` of row
`i+2` is `tEast` of row `i+1`'s column `0`, fixed by `fix_E_of_fix_WNS` using
the west neighbour (row `i` column `0`), north neighbour (row `i+1` column `1`),
and south neighbour (row `i+1` column `n-1`).  Columns `1` and `n-1` are then the
north-east / south-east corners of row `i+1` column `0`, fixed by the two
square-completion theorems.  A two-step `Nat` induction then propagates the seed
to every row, from which rows `0` and `1` are extracted. -/

/-- **The strip seed propagates east by one row.**  At `u = torusOfNat n (i+1) 0`:
column `0` of row `i+2` is `tEast u`, fixed by `fix_E_of_fix_WNS` (west = row `i`
col `0`, north = row `i+1` col `1`, south = row `i+1` col `n-1`); column `1` is
`tNE u`, fixed by `fix_NE_of_fix_square_corner`; column `n-1` is `tSE u`, fixed
by `fix_SE_of_fix_square_corner`. -/
theorem stripFixed_step (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n) (i : Nat)
    (hi : stripFixed n F i) (hi1 : stripFixed n F (i+1)) : stripFixed n F (i+2) := by
  obtain ⟨hi0, _hi1, _hin1⟩ := hi
  obtain ⟨hj0, hj1, hjn1⟩ := hi1
  have hE2 : fixedAt n F (i+2) 0 := by
    show F.toFun (torusOfNat n (i+2) 0) = torusOfNat n (i+2) 0
    rw [← tEast_torusOfNat n (i+1) 0]
    apply F.fix_E_of_fix_WNS n hn (torusOfNat n (i+1) 0)
    · exact hj0
    · rw [tWest_torusOfNat_succ]; exact hi0
    · rw [tNorth_torusOfNat]; exact hj1
    · rw [tSouth_torusOfNat_zero]; exact hjn1
  refine ⟨hE2, ?_, ?_⟩
  · show F.toFun (torusOfNat n (i+2) 1) = torusOfNat n (i+2) 1
    rw [← tNE_torusOfNat n (i+1) 0]
    apply F.fix_NE_of_fix_square_corner n hn (torusOfNat n (i+1) 0)
    · exact hj0
    · rw [tEast_torusOfNat]; exact hE2
    · rw [tNorth_torusOfNat]; exact hj1
  · show F.toFun (torusOfNat n (i+2) (n-1)) = torusOfNat n (i+2) (n-1)
    rw [← tSE_torusOfNat_zero n (i+1)]
    apply F.fix_SE_of_fix_square_corner n hn (torusOfNat n (i+1) 0)
    · exact hj0
    · rw [tEast_torusOfNat]; exact hE2
    · rw [tSouth_torusOfNat_zero]; exact hjn1

/-- **Every row's strip seed is fixed.**  Two-step `Nat` induction: the paired
invariant `stripFixed i ∧ stripFixed (i+1)` holds at `0` by `stripFixed_zero`/
`stripFixed_one`, and steps by `stripFixed_step`.  The first projection gives
`stripFixed i` for all `i`. -/
theorem stripFixed_all (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n)
    (hO : F.toFun (torusOrigin n) = torusOrigin n) (hE : F.toFun (torusE n) = torusE n)
    (hN : F.toFun (torusN n) = torusN n) : ∀ i, stripFixed n F i := by
  have key : ∀ i, stripFixed n F i ∧ stripFixed n F (i+1) := by
    intro i
    induction i with
    | zero => exact ⟨stripFixed_zero n hn F hO hE hN, stripFixed_one n hn F hO hE hN⟩
    | succ k ih => exact ⟨ih.2, stripFixed_step n hn F k ih.1 ih.2⟩
  exact fun i => (key i).1

/-- **Row `0` is fixed.**  The column-`0` projection of `stripFixed_all` at each
column index `i`. -/
theorem rowFixed_zero (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n)
    (hO : F.toFun (torusOrigin n) = torusOrigin n) (hE : F.toFun (torusE n) = torusE n)
    (hN : F.toFun (torusN n) = torusN n) : rowFixed n F 0 :=
  fun i => (stripFixed_all n hn F hO hE hN i).1

/-- **Row `1` is fixed.**  The column-`1` projection of `stripFixed_all` at each
column index `i`. -/
theorem rowFixed_one (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n)
    (hO : F.toFun (torusOrigin n) = torusOrigin n) (hE : F.toFun (torusE n) = torusE n)
    (hN : F.toFun (torusN n) = torusN n) : rowFixed n F 1 :=
  fun i => (stripFixed_all n hn F hO hE hN i).2.1

/-! ### Northward row-walk induction: every row is fixed

The dual of the eastward `stripFixed` walk.  Having established that every row's
three-point strip is fixed (rows `0` and `1` whole, via `rowFixed_zero`/
`rowFixed_one`), the same fourth-neighbour primitive now propagates *north*: from
two consecutive whole rows `j`, `j+1` the row `j+2` is fixed column by column,
using `fix_N_of_fix_ESW` with the east (col `i+1`), south (row `j`), and west
(col `i+(n-1)`) neighbours all drawn from the two known rows.  The general west
step law `tWest_torusOfNat` (the arbitrary-`i` analogue of `tWest_torusOfNat_succ`)
supplies the west neighbour's `Nat` address. -/

/-- **`tWest` decrements the first `Nat` index (general `i`).**  The first
coordinate is `(i % n + n - 1) % n = (i + (n - 1)) % n`; the second is unchanged
(`rfl`).  The arbitrary-`i` companion of `tWest_torusOfNat_succ`.  The first-coord
`Nat`-mod fact is proved directly: rewrite `i % n + n - 1 = i % n + (n - 1)`
(`omega`, `n ≥ 1`) on the left, push `% n` through the right sum (`Nat.add_mod`)
and collapse `(n - 1) % n = n - 1` (`Nat.mod_eq_of_lt`), so both sides equal
`(i % n + (n - 1)) % n`. -/
theorem tWest_torusOfNat (n : Nat) [NeZero n] (i j : Nat) :
    tWest n (torusOfNat n i j) = torusOfNat n (i + (n - 1)) j := by
  have hpos := pos_of_neZero n
  apply Prod.ext
  · apply Fin.ext
    show (i % n + n - 1) % n = (i + (n - 1)) % n
    have hsub : i % n + n - 1 = i % n + (n - 1) := by omega
    rw [hsub, Nat.add_mod i (n - 1) n,
      Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  · rfl

/-- **The fixed row propagates north by two.**  At `u = torusOfNat n i (j+1)`:
row `j+2` column `i` is `tNorth u`, fixed by `fix_N_of_fix_ESW` whose east
neighbour is row `j+1` col `i+1` (`tEast_torusOfNat`), south neighbour is row `j`
col `i` (`tSouth_torusOfNat_succ`), and west neighbour is row `j+1` col `i+(n-1)`
(`tWest_torusOfNat`). -/
theorem row_step (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n) (j : Nat)
    (hj : rowFixed n F j) (hj1 : rowFixed n F (j+1)) : rowFixed n F (j+2) := by
  intro i
  show F.toFun (torusOfNat n i (j+2)) = torusOfNat n i (j+2)
  rw [← tNorth_torusOfNat n i (j+1)]
  apply F.fix_N_of_fix_ESW n hn (torusOfNat n i (j+1))
  · exact hj1 i
  · rw [tEast_torusOfNat]; exact hj1 (i+1)
  · rw [tSouth_torusOfNat_succ]; exact hj i
  · rw [tWest_torusOfNat]; exact hj1 (i + (n-1))

/-- **Every row is fixed.**  Two-step `Nat` induction: the paired invariant
`rowFixed j ∧ rowFixed (j+1)` holds at `0` by `rowFixed_zero`/`rowFixed_one`, and
steps by `row_step`.  The first projection gives `rowFixed j` for all `j`. -/
theorem rowFixed_all (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n)
    (hO : F.toFun (torusOrigin n) = torusOrigin n) (hE : F.toFun (torusE n) = torusE n)
    (hN : F.toFun (torusN n) = torusN n) : ∀ j, rowFixed n F j := by
  have key : ∀ j, rowFixed n F j ∧ rowFixed n F (j+1) := by
    intro j
    induction j with
    | zero => exact ⟨rowFixed_zero n hn F hO hE hN, rowFixed_one n hn F hO hE hN⟩
    | succ k ih => exact ⟨ih.2, row_step n hn F k ih.1 ih.2⟩
  exact fun j => (key j).1

/-- **Every `Nat`-addressed grid point is fixed (`n ≥ 5`).**  `rowFixed_all` at
row `j` is `∀ i, fixedAt n F i j`; applied at column `i` it is exactly the goal
`F.toFun (torusOfNat n i j) = torusOfNat n i j` (definitional unfolding of
`fixedAt`/`rowFixed`). -/
theorem fixes_torusOfNat (n : Nat) [NeZero n] (hn : 5 ≤ n) (F : TorusAut n)
    (hO : F.toFun (torusOrigin n) = torusOrigin n) (hE : F.toFun (torusE n) = torusE n)
    (hN : F.toFun (torusN n) = torusN n) (i j : Nat) :
    F.toFun (torusOfNat n i j) = torusOfNat n i j :=
  rowFixed_all n hn F hO hE hN j i

/-! ### The rigidity payoff

The two preceding row-walks prove that any origin/`E`/`N`-fixing `TorusAut` fixes
every `Nat`-addressed grid point (`fixes_torusOfNat`).  We now turn that into the
classification statement: `torusOfNat_val` shows the `Nat`-address map is
surjective (every `v : Torus n` is its own re-coordinatized address), so the
"fixes all addresses" conclusion is literally "fixes every point".  Specialized
to `normalizedAut`, this says the normalized automorphism of a rooted descent
whose `σ` matches the `E`/`N` images is the identity, hence `torusMap φ` agrees
with the signed-permutation action `SignedPerm.act σ` pointwise. -/

/-- **Every torus point is its own `Nat`-address.**  Writing `v.1.val`, `v.2.val`
for the underlying `Nat` coordinates, `torusOfNat n v.1.val v.2.val` reduces them
mod `n`; but each is already `< n` (`v.1.isLt`, `v.2.isLt`), so `Nat.mod_eq_of_lt`
makes the reduction a no-op and `Prod.ext`/`Fin.ext` close the goal. -/
theorem torusOfNat_val (n : Nat) [NeZero n] (v : Torus n) :
    torusOfNat n v.1.val v.2.val = v := by
  apply Prod.ext
  · apply Fin.ext
    show v.1.val % n = v.1.val
    exact Nat.mod_eq_of_lt v.1.isLt
  · apply Fin.ext
    show v.2.val % n = v.2.val
    exact Nat.mod_eq_of_lt v.2.isLt

/-- **The normalized automorphism of a matching rooted descent is the identity.**
`fixes_torusOfNat` applied to `normalizedAut` at the `Nat`-coordinates of `v`
fixes `torusOfNat n v.1.val v.2.val`; `torusOfNat_val` rewrites both occurrences
of that point to `v`, leaving `(normalizedAut …).toFun v = v`.  The origin/`E`/`N`
hypotheses are supplied by `normalizedAut_fixes_origin`/`_E`/`_N`. -/
theorem normalizedAut_eq_id (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (σ : SignedPerm) (hroot : IsRooted φ)
    (hEm : SignedPerm.act n σ (torusE n) = torusMap n φ (torusE n))
    (hNm : SignedPerm.act n σ (torusN n) = torusMap n φ (torusN n))
    (v : Torus n) :
    (normalizedAut n hn φ σ).toFun v = v := by
  have h := fixes_torusOfNat n hn (normalizedAut n hn φ σ)
    (normalizedAut_fixes_origin n hn φ σ hroot)
    (normalizedAut_fixes_E n hn φ σ hEm)
    (normalizedAut_fixes_N n hn φ σ hNm) v.1.val v.2.val
  rw [torusOfNat_val n v] at h
  exact h

/-- **`torusMap φ` equals the signed-permutation action `act σ` pointwise.**
Since the normalized automorphism `act (σ⁻¹) ∘ torusMap φ` is the identity
(`normalizedAut_eq_id`), we have `act (σ⁻¹) (torusMap φ v) = v`; applying `act σ`
to both sides and cancelling the inner `σ⁻¹` with `act_inv_right` yields
`torusMap φ v = act σ v`.  This is the rigidity payoff: a rooted descent whose
`E`/`N` images are realized by a signed permutation acts on the whole torus
exactly as that signed permutation. -/
theorem torusMap_eq_signedPerm_act (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (σ : SignedPerm) (hroot : IsRooted φ)
    (hEm : SignedPerm.act n σ (torusE n) = torusMap n φ (torusE n))
    (hNm : SignedPerm.act n σ (torusN n) = torusMap n φ (torusN n))
    (v : Torus n) :
    torusMap n φ v = SignedPerm.act n σ v := by
  have h := normalizedAut_eq_id n hn φ σ hroot hEm hNm v
  have h' : SignedPerm.act n (SignedPerm.inv σ) (torusMap n φ v) = v := h
  have h2 := congrArg (SignedPerm.act n σ) h'
  rw [SignedPerm.act_inv_right] at h2
  exact h2

end Q

end Heisenberg
