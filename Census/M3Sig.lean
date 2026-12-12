/-
# Census.M3Sig — the based S4-signature machinery for m = 3 (packet M3-2)

Implements the G1-APPROVED M3-2 design (consult
`20260611-m3-sig-g1-*`): generator distinctness and loop-freeness at
`m = 3` (findings 1, A), based geodesic counts by shell recursion with
general-automorphism transport via a generic duplicate-free
sum-transport lemma (findings 2–3), the multiset-free `SigLit`
signature literal with well-formedness clauses (findings 4–5), and
the intrinsic based predicate `qS4At` with its automorphism and
root transports.  Cert-free; the per-class soundness certificates and
the classification/transfer live in M3-3.

Empirical basis: notes/M3_DETECTOR_AUDIT.md (S4 gate 3339/3339).
-/

import Census.Aut

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### Generator distinctness at m = 3 -/

/-- At `m = 3` a lattice plane vector with both coordinates of
absolute value `< 3` is zero (`L₀ ⊆ 3Z²`). -/
theorem memN_small_zero_m3 (h3 : P.m = 3) {d : H} (hmem : memN P d)
    (hi : d.i.natAbs < 3) (hj : d.j.natAbs < 3) : d.i = 0 ∧ d.j = 0 := by
  obtain ⟨a, b, hdi, hdj, _⟩ := hmem
  have h11 : (P.m : Int) ∣ d.i := by
    rw [hdi]; exact dvd_mul_left' (dvdI_e11 P) a
  have h22 : (P.m : Int) ∣ d.j := by
    rw [hdj]
    exact Int.dvd_add (dvd_mul_left' (dvdI_e12 P) a)
      (dvd_mul_left' (dvdI_e22 P) b)
  exact ⟨int_eq_zero_of_dvd_of_natAbs_lt h11 (by omega),
    int_eq_zero_of_dvd_of_natAbs_lt h22 (by omega)⟩

/-- No black generator is trivial at `m = 3` (no-loop companion, G1
finding 1). -/
theorem evalStepC_ne_one_m3 (P : Shape) (h3 : P.m = 3) (s : Step) :
    evalStepC P s ≠ 1 := by
  intro h
  have hw : evalWordC P [s] = evalWordC P [] := by
    show evalStepC P s * 1 = 1
    rw [h, mul_one']
  have hmem := (evalWordC_eq_iff_memN P [s] []).mp hw
  cases s
  · have harg : evalWordH [.Ap] * (evalWordH ([] : Word))⁻¹
        = (⟨1, 0, 0⟩ : H) := by decide
    rw [harg] at hmem
    exact absurd (memN_small_zero_m3 h3 hmem (by decide) (by decide))
      (by decide)
  · have harg : evalWordH [.Am] * (evalWordH ([] : Word))⁻¹
        = (⟨-1, 0, 0⟩ : H) := by decide
    rw [harg] at hmem
    exact absurd (memN_small_zero_m3 h3 hmem (by decide) (by decide))
      (by decide)
  · have harg : evalWordH [.Cp] * (evalWordH ([] : Word))⁻¹
        = (⟨0, 1, 0⟩ : H) := by decide
    rw [harg] at hmem
    exact absurd (memN_small_zero_m3 h3 hmem (by decide) (by decide))
      (by decide)
  · have harg : evalWordH [.Cm] * (evalWordH ([] : Word))⁻¹
        = (⟨0, -1, 0⟩ : H) := by decide
    rw [harg] at hmem
    exact absurd (memN_small_zero_m3 h3 hmem (by decide) (by decide))
      (by decide)

/-- The four black generators are pairwise distinct at `m = 3`. -/
theorem evalStepC_injective_m3 (P : Shape) (h3 : P.m = 3) {s t : Step}
    (h : evalStepC P s = evalStepC P t) : s = t := by
  have hw : evalWordC P [s] = evalWordC P [t] := by
    show evalStepC P s * 1 = evalStepC P t * 1
    rw [h]
  have hmem := (evalWordC_eq_iff_memN P [s] [t]).mp hw
  cases s <;> cases t <;>
    first
      | rfl
      | exact absurd
          (memN_small_zero_m3 h3 hmem (by decide) (by decide))
          (by decide)

/-- The neighbour list is duplicate-free at `m = 3`. -/
theorem qBlackNeighbors_nodup_m3 (P : Shape) (h3 : P.m = 3) (q : QC P) :
    (qBlackNeighbors P q).Nodup := by
  have hne : ∀ s t : Step, s ≠ t →
      q * evalStepC P s ≠ q * evalStepC P t := by
    intro s t hst he
    exact hst (evalStepC_injective_m3 P h3 (left_cancel q _ _ he))
  have h1 : qBlackNeighbors P q
      = [q * evalStepC P .Ap, q * evalStepC P .Am,
         q * evalStepC P .Cp, q * evalStepC P .Cm] := by
    show [q * aC P, q * invC (aC P), q * cC P, q * invC (cC P)] = _
    rw [evalStepC_Ap, evalStepC_Am, evalStepC_Cp, evalStepC_Cm]
  rw [h1]
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (List.pairwise_singleton _ _)))
  · intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact hne .Ap .Am (by decide)
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact hne .Ap .Cp (by decide)
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact hne .Ap .Cm (by decide)
    exact absurd ha' List.not_mem_nil
  · intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact hne .Am .Cp (by decide)
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact hne .Am .Cm (by decide)
    exact absurd ha' List.not_mem_nil
  · intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact hne .Cp .Cm (by decide)
    exact absurd ha' List.not_mem_nil

/-! ### The generic duplicate-free sum transport (G1 findings 2–3) -/

/-- Sum-over-list transport along an injective map of a duplicate-free
list onto a duplicate-free list of the same length. -/
theorem sumMap_transport {α β : Type} (f : α → β) (g : β → Nat) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.Nodup → l₂.Nodup →
      (∀ a ∈ l₁, f a ∈ l₂) →
      (∀ a ∈ l₁, ∀ b ∈ l₁, f a = f b → a = b) →
      l₂.length = l₁.length →
      (l₂.map g).sum = (l₁.map (fun a => g (f a))).sum := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ _ _ hlen
    cases l₂ with
    | nil => rfl
    | cons b l₂' => simp at hlen
  | cons a l₁' ih =>
    intro l₂ hnd₁ hnd₂ hmap hinj hlen
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (hmap a List.mem_cons_self)
    have hnd₁' : l₁'.Nodup := (List.nodup_cons.mp hnd₁).2
    have hanotin : a ∉ l₁' := (List.nodup_cons.mp hnd₁).1
    have hsub : List.Sublist (u ++ v) (u ++ f a :: v) :=
      List.Sublist.append_left (List.sublist_cons_self (f a) v) u
    have hnd₂' : (u ++ v).Nodup := hnd₂.sublist hsub
    have hfa_notin : ¬(f a ∈ u ++ v) := by
      have hperm : List.Perm (u ++ f a :: v) (f a :: (u ++ v)) :=
        List.perm_middle
      have hnd'' : (f a :: (u ++ v)).Nodup := hperm.nodup hnd₂
      exact (List.nodup_cons.mp hnd'').1
    have hmap' : ∀ a' ∈ l₁', f a' ∈ u ++ v := by
      intro a' ha'
      have hfa' := hmap a' (List.mem_cons_of_mem _ ha')
      have hne : f a' ≠ f a := by
        intro he
        have : a' = a := hinj a' (List.mem_cons_of_mem _ ha') a
          List.mem_cons_self he
        rw [this] at ha'
        exact hanotin ha'
      rcases List.mem_append.mp hfa' with hu' | hv'
      · exact List.mem_append.mpr (Or.inl hu')
      · rcases List.mem_cons.mp hv' with he | hv''
        · exact absurd he hne
        · exact List.mem_append.mpr (Or.inr hv'')
    have hinj' : ∀ a' ∈ l₁', ∀ b' ∈ l₁', f a' = f b' → a' = b' := by
      intro a' ha' b' hb' he
      exact hinj a' (List.mem_cons_of_mem _ ha') b'
        (List.mem_cons_of_mem _ hb') he
    have hlen' : (u ++ v).length = l₁'.length := by
      have h := hlen
      rw [List.length_append, List.length_cons] at h
      rw [List.length_append]
      rw [List.length_cons] at h
      omega
    have hih := ih (u ++ v) hnd₁' hnd₂' hmap' hinj' hlen'
    have hsplit2 : ((u ++ v).map g).sum = (u.map g).sum + (v.map g).sum := by
      rw [List.map_append, List.sum_append]
    have hsum2 : ((u ++ f a :: v).map g).sum
        = g (f a) + ((u ++ v).map g).sum := by
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        hsplit2]
      omega
    rw [hsum2, hih, List.map_cons, List.sum_cons]

/-! ### Based geodesic counts (shell recursion) -/

/-- Exact-shell membership, level-0 aware (`qDistEqAt` is vacuously
false at level 0 by Nat truncation, so the basepoint shell is tested
by equality). -/
def qShellEq (P : Shape) (p : QC P) (n : Nat) (q : QC P) : Bool :=
  match n with
  | 0 => q == p
  | _ + 1 => qDistEqAt P p n q

/-- Based geodesic counts: `qGeoCountAt P p n q` is the number of
geodesics of length exactly `n` from `p` to `q` (shell recursion over
the duplicate-free neighbour lists; at `m = 3` this equals the
simple-graph shortest-path count of the M3-1 audit). -/
def qGeoCountAt (P : Shape) (p : QC P) : Nat → QC P → Nat
  | 0, q => if q == p then 1 else 0
  | n + 1, q =>
    if qDistEqAt P p (n + 1) q then
      ((qBlackNeighbors P q).map
        (fun u => if qShellEq P p n u then qGeoCountAt P p n u else 0)).sum
    else 0

theorem maps_qShellEq (φ : BlackAutC P) (p : QC P) (n : Nat) (q : QC P) :
    qShellEq P (φ.toFun p) n (φ.toFun q) = qShellEq P p n q := by
  cases n with
  | zero =>
    show decide (φ.toFun q = φ.toFun p) = decide (q = p)
    rw [decide_eq_decide]
    exact ⟨fun h => φ.injective h, fun h => congrArg φ.toFun h⟩
  | succ n =>
    show qDistEqAt P (φ.toFun p) (n + 1) (φ.toFun q) = _
    rw [φ.maps_qDistEqAt_iff p q (n + 1)]
    rfl

/-- **Automorphism transport for geodesic counts** (any `BlackAutC`,
not only rooted: the basepoint travels). -/
theorem maps_qGeoCountAt (h3 : P.m = 3) (φ : BlackAutC P) (p : QC P) :
    ∀ (n : Nat) (q : QC P),
      qGeoCountAt P (φ.toFun p) n (φ.toFun q) = qGeoCountAt P p n q := by
  intro n
  induction n with
  | zero =>
    intro q
    show (if φ.toFun q == φ.toFun p then 1 else 0)
        = (if q == p then 1 else 0)
    have hiff : (φ.toFun q = φ.toFun p) ↔ (q = p) :=
      ⟨fun h => φ.injective h, fun h => congrArg φ.toFun h⟩
    show (if decide (φ.toFun q = φ.toFun p) then 1 else 0)
        = (if decide (q = p) then 1 else 0)
    rw [decide_eq_decide.mpr hiff]
  | succ n ihn =>
    intro q
    show (if qDistEqAt P (φ.toFun p) (n + 1) (φ.toFun q) then
        ((qBlackNeighbors P (φ.toFun q)).map
          (fun u => if qShellEq P (φ.toFun p) n u
            then qGeoCountAt P (φ.toFun p) n u else 0)).sum else 0)
      = (if qDistEqAt P p (n + 1) q then
        ((qBlackNeighbors P q).map
          (fun u => if qShellEq P p n u
            then qGeoCountAt P p n u else 0)).sum else 0)
    rw [φ.maps_qDistEqAt_iff p q (n + 1)]
    cases hguard : qDistEqAt P p (n + 1) q with
    | false => rfl
    | true =>
      show ((qBlackNeighbors P (φ.toFun q)).map _).sum
          = ((qBlackNeighbors P q).map _).sum
      have htrans := sumMap_transport (f := φ.toFun)
        (g := fun u => if qShellEq P (φ.toFun p) n u
          then qGeoCountAt P (φ.toFun p) n u else 0)
        (qBlackNeighbors P q) (qBlackNeighbors P (φ.toFun q))
        (qBlackNeighbors_nodup_m3 P h3 q)
        (qBlackNeighbors_nodup_m3 P h3 (φ.toFun q))
        (by
          intro u hu
          exact (mem_qBlackNeighbors_iff P _ _).mpr
            ((φ.map_black q u).mp ((mem_qBlackNeighbors_iff P q u).mp hu)))
        (by
          intro u _ v _ he
          exact φ.injective he)
        (by rfl)
      rw [htrans]
      apply congrArg List.sum
      apply List.map_congr_left
      intro u _
      show (if qShellEq P (φ.toFun p) n (φ.toFun u) then
          qGeoCountAt P (φ.toFun p) n (φ.toFun u) else 0)
        = (if qShellEq P p n u then qGeoCountAt P p n u else 0)
      rw [maps_qShellEq φ p n u, ihn u]

/-! ### Pair counts and the signature literal -/

/-- Indicator. -/
def indNat (b : Bool) : Nat := if b then 1 else 0

/-- The `(d, g)`-pair test against the basepoint `p`. -/
def sigPairB (P : Shape) (p : QC P) (d g : Nat) (u : QC P) : Bool :=
  qDistEqAt P p d u && (qGeoCountAt P p d u == g)

theorem maps_sigPairB (h3 : P.m = 3) (φ : BlackAutC P) (p : QC P)
    (d g : Nat) (u : QC P) :
    sigPairB P (φ.toFun p) d g (φ.toFun u) = sigPairB P p d g u := by
  unfold sigPairB
  rw [φ.maps_qDistEqAt_iff p u d, maps_qGeoCountAt h3 φ p d u]

/-- Number of neighbours of `q` realizing the pair `(d, g)`. -/
def pairCountNbr (P : Shape) (p q : QC P) (d g : Nat) : Nat :=
  ((qBlackNeighbors P q).map (fun u => indNat (sigPairB P p d g u))).sum

/-- Number of ordered 2-walks from `q` realizing `(d, g)` at the far
end (ordered walks: endpoint multiplicities are real, G1 finding 2). -/
def pairCountTwo (P : Shape) (p q : QC P) (d g : Nat) : Nat :=
  ((qBlackNeighbors P q).map (fun w =>
    ((qBlackNeighbors P w).map (fun u => indNat (sigPairB P p d g u))).sum)).sum

theorem maps_pairCountNbr (h3 : P.m = 3) (φ : BlackAutC P) (p q : QC P)
    (d g : Nat) :
    pairCountNbr P (φ.toFun p) (φ.toFun q) d g = pairCountNbr P p q d g := by
  show ((qBlackNeighbors P (φ.toFun q)).map
      (fun u => indNat (sigPairB P (φ.toFun p) d g u))).sum
    = ((qBlackNeighbors P q).map
      (fun u => indNat (sigPairB P p d g u))).sum
  have htrans := sumMap_transport (f := φ.toFun)
    (g := fun u => indNat (sigPairB P (φ.toFun p) d g u))
    (qBlackNeighbors P q) (qBlackNeighbors P (φ.toFun q))
    (qBlackNeighbors_nodup_m3 P h3 q)
    (qBlackNeighbors_nodup_m3 P h3 (φ.toFun q))
    (by
      intro u hu
      exact (mem_qBlackNeighbors_iff P _ _).mpr
        ((φ.map_black q u).mp ((mem_qBlackNeighbors_iff P q u).mp hu)))
    (by intro u _ v _ he; exact φ.injective he)
    (by rfl)
  rw [htrans]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  show indNat (sigPairB P (φ.toFun p) d g (φ.toFun u))
      = indNat (sigPairB P p d g u)
  rw [maps_sigPairB h3 φ p d g u]

theorem maps_pairCountTwo (h3 : P.m = 3) (φ : BlackAutC P) (p q : QC P)
    (d g : Nat) :
    pairCountTwo P (φ.toFun p) (φ.toFun q) d g = pairCountTwo P p q d g := by
  show ((qBlackNeighbors P (φ.toFun q)).map (fun w =>
      ((qBlackNeighbors P w).map
        (fun u => indNat (sigPairB P (φ.toFun p) d g u))).sum)).sum
    = ((qBlackNeighbors P q).map (fun w =>
      ((qBlackNeighbors P w).map
        (fun u => indNat (sigPairB P p d g u))).sum)).sum
  have htrans := sumMap_transport (f := φ.toFun)
    (g := fun w =>
      ((qBlackNeighbors P w).map
        (fun u => indNat (sigPairB P (φ.toFun p) d g u))).sum)
    (qBlackNeighbors P q) (qBlackNeighbors P (φ.toFun q))
    (qBlackNeighbors_nodup_m3 P h3 q)
    (qBlackNeighbors_nodup_m3 P h3 (φ.toFun q))
    (by
      intro u hu
      exact (mem_qBlackNeighbors_iff P _ _).mpr
        ((φ.map_black q u).mp ((mem_qBlackNeighbors_iff P q u).mp hu)))
    (by intro u _ v _ he; exact φ.injective he)
    (by rfl)
  rw [htrans]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  -- inner transport at w
  show ((qBlackNeighbors P (φ.toFun w)).map
      (fun u => indNat (sigPairB P (φ.toFun p) d g u))).sum
    = ((qBlackNeighbors P w).map
      (fun u => indNat (sigPairB P p d g u))).sum
  have hinner := sumMap_transport (f := φ.toFun)
    (g := fun u => indNat (sigPairB P (φ.toFun p) d g u))
    (qBlackNeighbors P w) (qBlackNeighbors P (φ.toFun w))
    (qBlackNeighbors_nodup_m3 P h3 w)
    (qBlackNeighbors_nodup_m3 P h3 (φ.toFun w))
    (by
      intro u hu
      exact (mem_qBlackNeighbors_iff P _ _).mpr
        ((φ.map_black w u).mp ((mem_qBlackNeighbors_iff P w u).mp hu)))
    (by intro u _ v _ he; exact φ.injective he)
    (by rfl)
  rw [hinner]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  show indNat (sigPairB P (φ.toFun p) d g (φ.toFun u))
      = indNat (sigPairB P p d g u)
  rw [maps_sigPairB h3 φ p d g u]

/-- Number of neighbours of `q` within based distance `D` (the
near-count: pins the capped tables, L10 supplement finding 1). -/
def nearCountNbr (P : Shape) (p q : QC P) (D : Nat) : Nat :=
  ((qBlackNeighbors P q).map (fun u => indNat (qDistLeAt P p D u))).sum

/-- Number of ordered 2-walks from `q` ending within based distance
`D`. -/
def nearCountTwo (P : Shape) (p q : QC P) (D : Nat) : Nat :=
  ((qBlackNeighbors P q).map (fun w =>
    ((qBlackNeighbors P w).map (fun u => indNat (qDistLeAt P p D u))).sum)).sum

theorem maps_nearCountNbr (h3 : P.m = 3) (φ : BlackAutC P) (p q : QC P)
    (D : Nat) :
    nearCountNbr P (φ.toFun p) (φ.toFun q) D = nearCountNbr P p q D := by
  show ((qBlackNeighbors P (φ.toFun q)).map
      (fun u => indNat (qDistLeAt P (φ.toFun p) D u))).sum
    = ((qBlackNeighbors P q).map
      (fun u => indNat (qDistLeAt P p D u))).sum
  have htrans := sumMap_transport (f := φ.toFun)
    (g := fun u => indNat (qDistLeAt P (φ.toFun p) D u))
    (qBlackNeighbors P q) (qBlackNeighbors P (φ.toFun q))
    (qBlackNeighbors_nodup_m3 P h3 q)
    (qBlackNeighbors_nodup_m3 P h3 (φ.toFun q))
    (by
      intro u hu
      exact (mem_qBlackNeighbors_iff P _ _).mpr
        ((φ.map_black q u).mp ((mem_qBlackNeighbors_iff P q u).mp hu)))
    (by intro u _ v _ he; exact φ.injective he)
    (by rfl)
  rw [htrans]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  show indNat (qDistLeAt P (φ.toFun p) D (φ.toFun u))
      = indNat (qDistLeAt P p D u)
  have hb : qDistLeAt P (φ.toFun p) D (φ.toFun u) = qDistLeAt P p D u := by
    rw [Bool.eq_iff_iff]
    exact φ.maps_qDistLeAt_iff p u D
  rw [hb]

theorem maps_nearCountTwo (h3 : P.m = 3) (φ : BlackAutC P) (p q : QC P)
    (D : Nat) :
    nearCountTwo P (φ.toFun p) (φ.toFun q) D = nearCountTwo P p q D := by
  show ((qBlackNeighbors P (φ.toFun q)).map (fun w =>
      ((qBlackNeighbors P w).map
        (fun u => indNat (qDistLeAt P (φ.toFun p) D u))).sum)).sum
    = ((qBlackNeighbors P q).map (fun w =>
      ((qBlackNeighbors P w).map
        (fun u => indNat (qDistLeAt P p D u))).sum)).sum
  have htrans := sumMap_transport (f := φ.toFun)
    (g := fun w =>
      ((qBlackNeighbors P w).map
        (fun u => indNat (qDistLeAt P (φ.toFun p) D u))).sum)
    (qBlackNeighbors P q) (qBlackNeighbors P (φ.toFun q))
    (qBlackNeighbors_nodup_m3 P h3 q)
    (qBlackNeighbors_nodup_m3 P h3 (φ.toFun q))
    (by
      intro u hu
      exact (mem_qBlackNeighbors_iff P _ _).mpr
        ((φ.map_black q u).mp ((mem_qBlackNeighbors_iff P q u).mp hu)))
    (by intro u _ v _ he; exact φ.injective he)
    (by rfl)
  rw [htrans]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  show ((qBlackNeighbors P (φ.toFun w)).map
      (fun u => indNat (qDistLeAt P (φ.toFun p) D u))).sum
    = ((qBlackNeighbors P w).map
      (fun u => indNat (qDistLeAt P p D u))).sum
  have hinner := sumMap_transport (f := φ.toFun)
    (g := fun u => indNat (qDistLeAt P (φ.toFun p) D u))
    (qBlackNeighbors P w) (qBlackNeighbors P (φ.toFun w))
    (qBlackNeighbors_nodup_m3 P h3 w)
    (qBlackNeighbors_nodup_m3 P h3 (φ.toFun w))
    (by
      intro u hu
      exact (mem_qBlackNeighbors_iff P _ _).mpr
        ((φ.map_black w u).mp ((mem_qBlackNeighbors_iff P w u).mp hu)))
    (by intro u _ v _ he; exact φ.injective he)
    (by rfl)
  rw [hinner]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  show indNat (qDistLeAt P (φ.toFun p) D (φ.toFun u))
      = indNat (qDistLeAt P p D u)
  have hb : qDistLeAt P (φ.toFun p) D (φ.toFun u) = qDistLeAt P p D u := by
    rw [Bool.eq_iff_iff]
    exact φ.maps_qDistLeAt_iff p u D
  rw [hb]

/-- The audited per-class signature literal (G1 findings 4–5, capped
form per the L10 supplement): the `(d, g)`-keyed near-count lists. -/
structure SigLit where
  zd : Nat
  gz : Nat
  nbr : List ((Nat × Nat) × Nat)
  two : List ((Nat × Nat) × Nat)
deriving Repr, DecidableEq

/-- Sum of the literal neighbour counts (the NEAR total — capped
keys only; far neighbours are pinned by the near-count clause). -/
def SigLit.nbrTotal (c : SigLit) : Nat := (c.nbr.map (·.2)).sum

/-- Sum of the literal 2-walk counts (the NEAR total). -/
def SigLit.twoTotal (c : SigLit) : Nat := (c.two.map (·.2)).sum

/-- Literal well-formedness (G1 finding 4 + L10 supplement finding 4):
duplicate-free keys and the L = 10 caps, mechanically auditable —
shell ≤ 4, neighbour keys at distance ≤ 3, 2-walk keys at ≤ 4. -/
def SigLit.wf (c : SigLit) : Bool :=
  decide (c.nbr.map Prod.fst).Nodup && decide (c.two.map Prod.fst).Nodup
    && decide (c.zd ≤ 4)
    && c.nbr.all (fun e => decide (e.1.1 ≤ 3))
    && c.two.all (fun e => decide (e.1.1 ≤ 4))

/-- **The intrinsic based S4 predicate**: `q` sits at distance `c.zd`
from `p`, has geodesic count `c.gz`, and realizes exactly the literal
neighbour and 2-walk `(d, g)`-count tables.  Fully intrinsic — the
literal replaces any reference to `z`, which is what makes the
automorphism transport non-circular. -/
def qS4At (c : SigLit) (P : Shape) (p q : QC P) : Bool :=
  c.wf
    && qDistEqAt P p c.zd q
    && (qGeoCountAt P p c.zd q == c.gz)
    && c.nbr.all (fun e => pairCountNbr P p q e.1.1 e.1.2 == e.2)
    && (nearCountNbr P p q 3 == c.nbrTotal)
    && c.two.all (fun e => pairCountTwo P p q e.1.1 e.1.2 == e.2)
    && (nearCountTwo P p q 4 == c.twoTotal)

/-- **Automorphism transport for the S4 predicate** (any `BlackAutC`). -/
theorem maps_qS4At_iff (h3 : P.m = 3) (c : SigLit) (φ : BlackAutC P)
    (p q : QC P) :
    qS4At c P (φ.toFun p) (φ.toFun q) = qS4At c P p q := by
  unfold qS4At
  rw [φ.maps_qDistEqAt_iff p q c.zd, maps_qGeoCountAt h3 φ p c.zd q]
  have hpf : (fun e : (Nat × Nat) × Nat =>
      pairCountNbr P (φ.toFun p) (φ.toFun q) e.1.1 e.1.2 == e.2)
      = (fun e => pairCountNbr P p q e.1.1 e.1.2 == e.2) := by
    funext e
    rw [maps_pairCountNbr h3 φ p q e.1.1 e.1.2]
  have hpg : (fun e : (Nat × Nat) × Nat =>
      pairCountTwo P (φ.toFun p) (φ.toFun q) e.1.1 e.1.2 == e.2)
      = (fun e => pairCountTwo P p q e.1.1 e.1.2 == e.2) := by
    funext e
    rw [maps_pairCountTwo h3 φ p q e.1.1 e.1.2]
  rw [hpf, hpg, maps_nearCountNbr h3 φ p q 3, maps_nearCountTwo h3 φ p q 4]

/-- Root transport: the based predicate is the root predicate of the
left-translated pair (via `leftMulAut`, no separate proof). -/
theorem qS4At_root_transport (h3 : P.m = 3) (c : SigLit) (p q : QC P) :
    qS4At c P p q = qS4At c P 1 (invC p * q) := by
  have h := maps_qS4At_iff h3 c (leftMulAut (invC p)) p q
  show qS4At c P p q = qS4At c P (1 : QC P) (invC p * q)
  rw [← h]
  show qS4At c P (invC p * p) (invC p * q) = _
  rw [invC_mul]

end QC

end Census
