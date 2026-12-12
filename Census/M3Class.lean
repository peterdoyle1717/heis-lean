/-
# Census.M3Class — the parameterized kernel transfer for the S4 layer (M3-3a)

Implements the transfer half of the G1-APPROVED M3-3 design (consult
`20260611-m3-sig-g1-*`): `sameKernelL` parameterized by the length
budget (finding 7), word-equality/distance transfer in the ℓ¹ form,
and the geodesic-count / pair-count / `qS4At` transfers with the
conserved budget invariant `wordLength + level ≤ L` (finding 6).
Instantiated at `L = 10` by M3-3's certificates: the capped S4
literals (neighbour keys at distance ≤ 3, 2-walk keys at ≤ 4, shell
≤ 4) read the kernel only on combined word lengths ≤ 10.

Cert-free.
-/

import Census.M3Sig

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### Root forms of the based predicates -/

theorem invC_one (P : Shape) : invC (1 : QC P) = 1 := by
  show reduceC P (liftC (1 : QC P))⁻¹ = 1
  rw [liftC_one]
  have h : ((1 : H))⁻¹ = (1 : H) := rfl
  rw [h, reduceC_one]

theorem qDistLeAt_one (P : Shape) (r : Nat) (q : QC P) :
    qDistLeAt P 1 r q = qDistLe P r q := by
  rw [qDistLeAt_transport P 1 r q, invC_one, one_mul']

theorem qDistEqAt_one (P : Shape) (r : Nat) (q : QC P) :
    qDistEqAt P 1 r q = qDistEq P r q := by
  unfold qDistEqAt qDistEq
  rw [qDistLeAt_one, qDistLeAt_one]

/-! ### The parameterized kernel-agreement relation (G1 finding 7) -/

/-- Two shapes agree on the kernel within combined ℓ¹ budget `L`. -/
def sameKernelL (L : Nat) (P P' : Shape) : Prop :=
  ∀ d : H, d.i.natAbs + d.j.natAbs ≤ L → (memN P d ↔ memN P' d)

/-- Word-equality transfers along `sameKernelL` on combined length
`≤ L`. -/
theorem evalWordC_eq_transferL {L : Nat} {P P' : Shape}
    (h : sameKernelL L P P') {u v : Word}
    (hsum : u.length + v.length ≤ L) :
    (evalWordC P u = evalWordC P v) ↔ (evalWordC P' u = evalWordC P' v) := by
  rw [evalWordC_eq_iff_memN, evalWordC_eq_iff_memN]
  apply h
  have h1 := evalWordH_i_natAbs_le u
  have h2 := evalWordH_i_natAbs_le v
  have h3 := evalWordH_j_natAbs_le u
  have h4 := evalWordH_j_natAbs_le v
  have h5 := aCount_add_cCount u
  have h6 := aCount_add_cCount v
  show ((evalWordH u).i + -(evalWordH v).i).natAbs
      + ((evalWordH u).j + -(evalWordH v).j).natAbs ≤ L
  have hi := Int.natAbs_add_le (evalWordH u).i (-(evalWordH v).i)
  have hj := Int.natAbs_add_le (evalWordH u).j (-(evalWordH v).j)
  have hni : (-(evalWordH v).i).natAbs = (evalWordH v).i.natAbs :=
    Int.natAbs_neg _
  have hnj : (-(evalWordH v).j).natAbs = (evalWordH v).j.natAbs :=
    Int.natAbs_neg _
  omega

theorem qDistLe_transferL {L : Nat} {P P' : Shape} (h : sameKernelL L P P')
    (u : Word) (r : Nat) (hlen : u.length + r ≤ L) :
    qDistLe P r (evalWordC P u) = qDistLe P' r (evalWordC P' u) := by
  rw [Bool.eq_iff_iff, qDistLe_iff, qDistLe_iff]
  constructor
  · rintro ⟨w, hw, hwq⟩
    refine ⟨w, hw, ?_⟩
    have hwlen := length_le_of_mem_wordsUpToLength hw
    exact (evalWordC_eq_transferL h (by omega)).mp hwq
  · rintro ⟨w, hw, hwq⟩
    refine ⟨w, hw, ?_⟩
    have hwlen := length_le_of_mem_wordsUpToLength hw
    exact (evalWordC_eq_transferL h (by omega)).mpr hwq

theorem qDistEq_transferL {L : Nat} {P P' : Shape} (h : sameKernelL L P P')
    (u : Word) (r : Nat) (hlen : u.length + r ≤ L) :
    qDistEq P r (evalWordC P u) = qDistEq P' r (evalWordC P' u) := by
  unfold qDistEq
  rw [qDistLe_transferL h u r hlen, qDistLe_transferL h u (r - 1) (by omega)]

theorem qDistEqAt_one_transferL {L : Nat} {P P' : Shape}
    (h : sameKernelL L P P') (u : Word) (r : Nat) (hlen : u.length + r ≤ L) :
    qDistEqAt P 1 r (evalWordC P u) = qDistEqAt P' 1 r (evalWordC P' u) := by
  rw [qDistEqAt_one, qDistEqAt_one]
  exact qDistEq_transferL h u r hlen

theorem qShellEq_one_transferL {L : Nat} {P P' : Shape}
    (h : sameKernelL L P P') (u : Word) (n : Nat) (hlen : u.length + n ≤ L) :
    qShellEq P 1 n (evalWordC P u) = qShellEq P' 1 n (evalWordC P' u) := by
  cases n with
  | zero =>
    show decide (evalWordC P u = 1) = decide (evalWordC P' u = 1)
    rw [decide_eq_decide]
    exact evalWordC_eq_transferL (v := ([] : Word)) h (by simpa using hlen)
  | succ n =>
    show qDistEqAt P 1 (n + 1) (evalWordC P u) = _
    rw [qDistEqAt_one_transferL h u (n + 1) hlen]
    rfl

/-! ### Geodesic-count transfer (the budget invariant, G1 finding 6) -/

/-- The neighbour list of a word evaluation, in word form. -/
theorem qBlackNeighbors_eval (P : Shape) (u : Word) :
    qBlackNeighbors P (evalWordC P u)
      = [evalWordC P (u ++ [.Ap]), evalWordC P (u ++ [.Am]),
         evalWordC P (u ++ [.Cp]), evalWordC P (u ++ [.Cm])] := by
  show [evalWordC P u * aC P, evalWordC P u * invC (aC P),
      evalWordC P u * cC P, evalWordC P u * invC (cC P)] = _
  rw [← evalStepC_Am P, ← evalStepC_Cm P, ← evalStepC_Ap P, ← evalStepC_Cp P,
    evalWordC_append_step, evalWordC_append_step, evalWordC_append_step,
    evalWordC_append_step]

/-- **Geodesic counts transfer** along `sameKernelL` with the
conserved invariant `u.length + n ≤ L`: the recursion walks outward
(`u` grows) exactly as the level `n` decreases. -/
theorem qGeoCountAt_transferL {L : Nat} {P P' : Shape}
    (h : sameKernelL L P P') :
    ∀ (n : Nat) (u : Word), u.length + n ≤ L →
      qGeoCountAt P 1 n (evalWordC P u)
        = qGeoCountAt P' 1 n (evalWordC P' u) := by
  intro n
  induction n with
  | zero =>
    intro u hu
    show (if evalWordC P u == 1 then 1 else 0)
        = (if evalWordC P' u == 1 then 1 else 0)
    have h1 : (evalWordC P u = 1) ↔ (evalWordC P' u = 1) :=
      evalWordC_eq_transferL (v := ([] : Word)) h (by simpa using hu)
    show (if decide (evalWordC P u = 1) then (1 : Nat) else 0)
        = (if decide (evalWordC P' u = 1) then 1 else 0)
    rw [decide_eq_decide.mpr h1]
  | succ n ihn =>
    intro u hu
    show (if qDistEqAt P 1 (n + 1) (evalWordC P u) then
        ((qBlackNeighbors P (evalWordC P u)).map
          (fun x => if qShellEq P 1 n x then qGeoCountAt P 1 n x else 0)).sum
      else 0)
      = (if qDistEqAt P' 1 (n + 1) (evalWordC P' u) then
        ((qBlackNeighbors P' (evalWordC P' u)).map
          (fun x => if qShellEq P' 1 n x then qGeoCountAt P' 1 n x else 0)).sum
      else 0)
    rw [qDistEqAt_one_transferL h u (n + 1) hu]
    cases hguard : qDistEqAt P' 1 (n + 1) (evalWordC P' u) with
    | false => rfl
    | true =>
      show ((qBlackNeighbors P (evalWordC P u)).map _).sum
          = ((qBlackNeighbors P' (evalWordC P' u)).map _).sum
      rw [qBlackNeighbors_eval P u, qBlackNeighbors_eval P' u]
      show (if qShellEq P 1 n (evalWordC P (u ++ [.Ap])) then
              qGeoCountAt P 1 n (evalWordC P (u ++ [.Ap])) else 0)
          + ((if qShellEq P 1 n (evalWordC P (u ++ [.Am])) then
              qGeoCountAt P 1 n (evalWordC P (u ++ [.Am])) else 0)
          + ((if qShellEq P 1 n (evalWordC P (u ++ [.Cp])) then
              qGeoCountAt P 1 n (evalWordC P (u ++ [.Cp])) else 0)
          + ((if qShellEq P 1 n (evalWordC P (u ++ [.Cm])) then
              qGeoCountAt P 1 n (evalWordC P (u ++ [.Cm])) else 0) + 0)))
        = (if qShellEq P' 1 n (evalWordC P' (u ++ [.Ap])) then
              qGeoCountAt P' 1 n (evalWordC P' (u ++ [.Ap])) else 0)
          + ((if qShellEq P' 1 n (evalWordC P' (u ++ [.Am])) then
              qGeoCountAt P' 1 n (evalWordC P' (u ++ [.Am])) else 0)
          + ((if qShellEq P' 1 n (evalWordC P' (u ++ [.Cp])) then
              qGeoCountAt P' 1 n (evalWordC P' (u ++ [.Cp])) else 0)
          + ((if qShellEq P' 1 n (evalWordC P' (u ++ [.Cm])) then
              qGeoCountAt P' 1 n (evalWordC P' (u ++ [.Cm])) else 0) + 0)))
      have hlen : ∀ s : Step, (u ++ [s]).length + n ≤ L := by
        intro s
        rw [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [qShellEq_one_transferL h (u ++ [Step.Ap]) n (hlen Step.Ap),
        qShellEq_one_transferL h (u ++ [Step.Am]) n (hlen Step.Am),
        qShellEq_one_transferL h (u ++ [Step.Cp]) n (hlen Step.Cp),
        qShellEq_one_transferL h (u ++ [Step.Cm]) n (hlen Step.Cm),
        ihn (u ++ [Step.Ap]) (hlen Step.Ap), ihn (u ++ [Step.Am]) (hlen Step.Am),
        ihn (u ++ [Step.Cp]) (hlen Step.Cp), ihn (u ++ [Step.Cm]) (hlen Step.Cm)]

/-! ### Pair-count and predicate transfer -/

theorem sigPairB_transferL {L : Nat} {P P' : Shape} (h : sameKernelL L P P')
    (d g : Nat) (u : Word) (hlen : u.length + d ≤ L) :
    sigPairB P 1 d g (evalWordC P u) = sigPairB P' 1 d g (evalWordC P' u) := by
  unfold sigPairB
  rw [qDistEqAt_one_transferL h u d hlen, qGeoCountAt_transferL h d u hlen]

theorem pairCountNbr_transferL {L : Nat} {P P' : Shape}
    (h : sameKernelL L P P') (d g : Nat) (u : Word)
    (hlen : u.length + 1 + d ≤ L) :
    pairCountNbr P 1 (evalWordC P u) d g
      = pairCountNbr P' 1 (evalWordC P' u) d g := by
  show ((qBlackNeighbors P (evalWordC P u)).map
      (fun x => indNat (sigPairB P 1 d g x))).sum
    = ((qBlackNeighbors P' (evalWordC P' u)).map
      (fun x => indNat (sigPairB P' 1 d g x))).sum
  rw [qBlackNeighbors_eval P u, qBlackNeighbors_eval P' u]
  show indNat (sigPairB P 1 d g (evalWordC P (u ++ [.Ap])))
      + (indNat (sigPairB P 1 d g (evalWordC P (u ++ [.Am])))
      + (indNat (sigPairB P 1 d g (evalWordC P (u ++ [.Cp])))
      + (indNat (sigPairB P 1 d g (evalWordC P (u ++ [.Cm]))) + 0)))
    = indNat (sigPairB P' 1 d g (evalWordC P' (u ++ [.Ap])))
      + (indNat (sigPairB P' 1 d g (evalWordC P' (u ++ [.Am])))
      + (indNat (sigPairB P' 1 d g (evalWordC P' (u ++ [.Cp])))
      + (indNat (sigPairB P' 1 d g (evalWordC P' (u ++ [.Cm]))) + 0)))
  have hlen' : ∀ s : Step, (u ++ [s]).length + d ≤ L := by
    intro s
    rw [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [sigPairB_transferL h d g (u ++ [Step.Ap]) (hlen' Step.Ap),
    sigPairB_transferL h d g (u ++ [Step.Am]) (hlen' Step.Am),
    sigPairB_transferL h d g (u ++ [Step.Cp]) (hlen' Step.Cp),
    sigPairB_transferL h d g (u ++ [Step.Cm]) (hlen' Step.Cm)]

theorem pairCountTwo_transferL {L : Nat} {P P' : Shape}
    (h : sameKernelL L P P') (d g : Nat) (u : Word)
    (hlen : u.length + 2 + d ≤ L) :
    pairCountTwo P 1 (evalWordC P u) d g
      = pairCountTwo P' 1 (evalWordC P' u) d g := by
  show ((qBlackNeighbors P (evalWordC P u)).map (fun w =>
      ((qBlackNeighbors P w).map (fun x => indNat (sigPairB P 1 d g x))).sum)).sum
    = ((qBlackNeighbors P' (evalWordC P' u)).map (fun w =>
      ((qBlackNeighbors P' w).map (fun x => indNat (sigPairB P' 1 d g x))).sum)).sum
  rw [qBlackNeighbors_eval P u, qBlackNeighbors_eval P' u]
  have hinner : ∀ s : Step,
      ((qBlackNeighbors P (evalWordC P (u ++ [s]))).map
        (fun x => indNat (sigPairB P 1 d g x))).sum
      = ((qBlackNeighbors P' (evalWordC P' (u ++ [s]))).map
        (fun x => indNat (sigPairB P' 1 d g x))).sum := by
    intro s
    have hpc := pairCountNbr_transferL h d g (u ++ [s]) (by
      rw [List.length_append, List.length_cons, List.length_nil]
      omega)
    exact hpc
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hinner Step.Ap, hinner Step.Am, hinner Step.Cp, hinner Step.Cm]

theorem qDistLeAt_one_transferL {L : Nat} {P P' : Shape}
    (h : sameKernelL L P P') (u : Word) (r : Nat) (hlen : u.length + r ≤ L) :
    qDistLeAt P 1 r (evalWordC P u) = qDistLeAt P' 1 r (evalWordC P' u) := by
  rw [qDistLeAt_one, qDistLeAt_one]
  exact qDistLe_transferL h u r hlen

theorem nearCountNbr_transferL {L : Nat} {P P' : Shape}
    (h : sameKernelL L P P') (D : Nat) (u : Word)
    (hlen : u.length + 1 + D ≤ L) :
    nearCountNbr P 1 (evalWordC P u) D
      = nearCountNbr P' 1 (evalWordC P' u) D := by
  show ((qBlackNeighbors P (evalWordC P u)).map
      (fun x => indNat (qDistLeAt P 1 D x))).sum
    = ((qBlackNeighbors P' (evalWordC P' u)).map
      (fun x => indNat (qDistLeAt P' 1 D x))).sum
  rw [qBlackNeighbors_eval P u, qBlackNeighbors_eval P' u]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hstep : ∀ s : Step,
      indNat (qDistLeAt P 1 D (evalWordC P (u ++ [s])))
        = indNat (qDistLeAt P' 1 D (evalWordC P' (u ++ [s]))) := by
    intro s
    have hd := qDistLeAt_one_transferL h (u ++ [s]) D (by
      rw [List.length_append, List.length_cons, List.length_nil]
      omega)
    rw [hd]
  rw [hstep Step.Ap, hstep Step.Am, hstep Step.Cp, hstep Step.Cm]

theorem nearCountTwo_transferL {L : Nat} {P P' : Shape}
    (h : sameKernelL L P P') (D : Nat) (u : Word)
    (hlen : u.length + 2 + D ≤ L) :
    nearCountTwo P 1 (evalWordC P u) D
      = nearCountTwo P' 1 (evalWordC P' u) D := by
  show ((qBlackNeighbors P (evalWordC P u)).map (fun w =>
      ((qBlackNeighbors P w).map (fun x => indNat (qDistLeAt P 1 D x))).sum)).sum
    = ((qBlackNeighbors P' (evalWordC P' u)).map (fun w =>
      ((qBlackNeighbors P' w).map (fun x => indNat (qDistLeAt P' 1 D x))).sum)).sum
  rw [qBlackNeighbors_eval P u, qBlackNeighbors_eval P' u]
  have hinner : ∀ s : Step,
      ((qBlackNeighbors P (evalWordC P (u ++ [s]))).map
        (fun x => indNat (qDistLeAt P 1 D x))).sum
      = ((qBlackNeighbors P' (evalWordC P' (u ++ [s]))).map
        (fun x => indNat (qDistLeAt P' 1 D x))).sum := by
    intro s
    have hpc := nearCountNbr_transferL h D (u ++ [s]) (by
      rw [List.length_append, List.length_cons, List.length_nil]
      omega)
    exact hpc
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hinner Step.Ap, hinner Step.Am, hinner Step.Cp, hinner Step.Cm]

/-- **The S4 predicate transfers** along `sameKernelL L` at root-based
word arguments, under the capped-literal budget hypotheses (the M3
instantiation: `L = 10`, `c.zd ≤ 4`, neighbour keys at `≤ 3`, 2-walk
keys at `≤ 4`). -/
theorem qS4At_transferL {L : Nat} {P P' : Shape} (h : sameKernelL L P P')
    (c : SigLit) (u : Word)
    (hzd : u.length + c.zd ≤ L)
    (hnbr : ∀ e ∈ c.nbr, u.length + 1 + e.1.1 ≤ L)
    (htwo : ∀ e ∈ c.two, u.length + 2 + e.1.1 ≤ L)
    (hnear3 : u.length + 1 + 3 ≤ L)
    (hnear4 : u.length + 2 + 4 ≤ L) :
    qS4At c P 1 (evalWordC P u) = qS4At c P' 1 (evalWordC P' u) := by
  unfold qS4At
  rw [qDistEqAt_one_transferL h u c.zd hzd,
    qGeoCountAt_transferL h c.zd u hzd]
  have hn : c.nbr.all (fun e =>
      pairCountNbr P 1 (evalWordC P u) e.1.1 e.1.2 == e.2)
      = c.nbr.all (fun e =>
      pairCountNbr P' 1 (evalWordC P' u) e.1.1 e.1.2 == e.2) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro hall e he
      rw [← pairCountNbr_transferL h e.1.1 e.1.2 u (hnbr e he)]
      exact hall e he
    · intro hall e he
      rw [pairCountNbr_transferL h e.1.1 e.1.2 u (hnbr e he)]
      exact hall e he
  have ht : c.two.all (fun e =>
      pairCountTwo P 1 (evalWordC P u) e.1.1 e.1.2 == e.2)
      = c.two.all (fun e =>
      pairCountTwo P' 1 (evalWordC P' u) e.1.1 e.1.2 == e.2) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro hall e he
      rw [← pairCountTwo_transferL h e.1.1 e.1.2 u (htwo e he)]
      exact hall e he
    · intro hall e he
      rw [pairCountTwo_transferL h e.1.1 e.1.2 u (htwo e he)]
      exact hall e he
  rw [hn, ht, nearCountNbr_transferL h 3 u hnear3,
    nearCountTwo_transferL h 4 u hnear4]

end QC

end Census
