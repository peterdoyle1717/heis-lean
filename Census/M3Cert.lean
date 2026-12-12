/-
# Census.M3Cert — the word-count certificate bridge (M3-3b, spec half)

The efficient certificate side of the G1-APPROVED M3-3 design
(20260611-m3-sig-g1-* item F + the L10 supplement): a concat-built
word enumeration `wordsOfLengthR`, word counts `gW`, and the
structural bridges

  * `gW` satisfies the same right-neighbour recursion as
    `qGeoCountAt` and equals it on the exact shell
    (`gW_eq_qGeoCountAt`);
  * `distLeW`/`distEqW` (any-length-witness Bools over `gW`) equal
    the based distance predicates;
  * the efficient mirror `qS4W` equals `qS4At` at the root.

The folded native_decide certificates over the generated rows
evaluate `qS4W`; these bridges convert them into `qS4At` root facts.
Cert-free.
-/

import Census.M3Class
import Census.M3RefData
import Census.GridRigidity
import Census.Red5

namespace Census

open Heisenberg

namespace QC

variable {P : Shape}

/-! ### The concat-built enumeration -/

/-- All words of length `n`, built by appending (so the count
recursion matches the right-multiplication neighbour structure). -/
def wordsOfLengthR : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLengthR n).flatMap
      (fun w => [w ++ [Step.Ap], w ++ [Step.Am], w ++ [Step.Cp],
                 w ++ [Step.Cm]])

theorem length_of_mem_wordsOfLengthR :
    ∀ (n : Nat) (w : Word), w ∈ wordsOfLengthR n → w.length = n := by
  intro n
  induction n with
  | zero =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rfl
    · exact absurd hw List.not_mem_nil
  | succ n ih =>
    intro w hw
    obtain ⟨w', hw', hmem⟩ := List.mem_flatMap.mp hw
    have hlen := ih w' hw'
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [List.length_append, hlen]; rfl
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [List.length_append, hlen]; rfl
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [List.length_append, hlen]; rfl
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [List.length_append, hlen]; rfl
    exact absurd hmem List.not_mem_nil

theorem mem_wordsOfLengthR :
    ∀ (n : Nat) (w : Word), w.length = n → w ∈ wordsOfLengthR n := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have : w = [] := List.eq_nil_of_length_eq_zero hw
    rw [this]
    exact List.mem_cons_self
  | succ n ih =>
    intro w hw
    rcases List.eq_nil_or_concat w with rfl | ⟨w', s, rfl⟩
    · simp at hw
    rw [List.concat_eq_append] at hw ⊢
    have hlen : w'.length = n := by
      rw [List.length_append, List.length_cons, List.length_nil] at hw
      omega
    apply List.mem_flatMap.mpr
    refine ⟨w', ih w' hlen, ?_⟩
    cases s
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))

/-! ### Word counts -/

/-- The number of length-`n` words evaluating to `q`. -/
def gW (P : Shape) (n : Nat) (q : QC P) : Nat :=
  ((wordsOfLengthR n).map (fun w => indNat (evalWordC P w == q))).sum

/-- Splitting a sum over a flatMap. -/
theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β)
    (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

/-- Pointwise-sum exchange over a list. -/
theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons]
    omega

/-- The count recursion: counts split over the last letter, i.e. over
the right-multiplication neighbours. -/
theorem gW_succ (P : Shape) (n : Nat) (q : QC P) :
    gW P (n + 1) q
      = gW P n (q * evalStepC P Step.Ap.inv)
        + gW P n (q * evalStepC P Step.Am.inv)
        + gW P n (q * evalStepC P Step.Cp.inv)
        + gW P n (q * evalStepC P Step.Cm.inv) := by
  show ((( wordsOfLengthR n).flatMap
      (fun w => [w ++ [Step.Ap], w ++ [Step.Am], w ++ [Step.Cp],
                 w ++ [Step.Cm]])).map
      (fun w => indNat (evalWordC P w == q))).sum = _
  rw [sum_map_flatMap]
  have hpt : ∀ w : Word,
      (([w ++ [Step.Ap], w ++ [Step.Am], w ++ [Step.Cp],
        w ++ [Step.Cm]].map (fun v => indNat (evalWordC P v == q))).sum)
      = indNat (evalWordC P w == q * evalStepC P Step.Ap.inv)
        + (indNat (evalWordC P w == q * evalStepC P Step.Am.inv)
        + (indNat (evalWordC P w == q * evalStepC P Step.Cp.inv)
        + (indNat (evalWordC P w == q * evalStepC P Step.Cm.inv) + 0))) := by
    intro w
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hsw : ∀ s : Step,
        (evalWordC P (w ++ [s]) == q)
          = (evalWordC P w == q * evalStepC P s.inv) := by
      intro s
      show decide (evalWordC P (w ++ [s]) = q)
          = decide (evalWordC P w = q * evalStepC P s.inv)
      rw [decide_eq_decide]
      rw [evalWordC_append_step]
      constructor
      · intro h
        rw [← h, mul_step_inv]
      · intro h
        have h2 : (q * evalStepC P s.inv) * evalStepC P s.inv.inv = q :=
          mul_step_inv P q s.inv
        rw [step_inv_inv] at h2
        rw [h, h2]
    rw [hsw Step.Ap, hsw Step.Am, hsw Step.Cp, hsw Step.Cm]
  have hcong : ((wordsOfLengthR n).map (fun w =>
      (([w ++ [Step.Ap], w ++ [Step.Am], w ++ [Step.Cp],
        w ++ [Step.Cm]].map (fun v => indNat (evalWordC P v == q))).sum))).sum
      = ((wordsOfLengthR n).map (fun w =>
        indNat (evalWordC P w == q * evalStepC P Step.Ap.inv)
        + (indNat (evalWordC P w == q * evalStepC P Step.Am.inv)
        + (indNat (evalWordC P w == q * evalStepC P Step.Cp.inv)
        + (indNat (evalWordC P w == q * evalStepC P Step.Cm.inv) + 0))))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro w _
    exact hpt w
  rw [hcong]
  have e1 := sum_map_add (wordsOfLengthR n)
    (fun w => indNat (evalWordC P w == q * evalStepC P Step.Ap.inv))
    (fun w => indNat (evalWordC P w == q * evalStepC P Step.Am.inv)
      + (indNat (evalWordC P w == q * evalStepC P Step.Cp.inv)
      + (indNat (evalWordC P w == q * evalStepC P Step.Cm.inv) + 0)))
  have e2 := sum_map_add (wordsOfLengthR n)
    (fun w => indNat (evalWordC P w == q * evalStepC P Step.Am.inv))
    (fun w => indNat (evalWordC P w == q * evalStepC P Step.Cp.inv)
      + (indNat (evalWordC P w == q * evalStepC P Step.Cm.inv) + 0))
  have e3 := sum_map_add (wordsOfLengthR n)
    (fun w => indNat (evalWordC P w == q * evalStepC P Step.Cp.inv))
    (fun w => indNat (evalWordC P w == q * evalStepC P Step.Cm.inv) + 0)
  have e4 := sum_map_add (wordsOfLengthR n)
    (fun w => indNat (evalWordC P w == q * evalStepC P Step.Cm.inv))
    (fun _ => 0)
  have ezero : ((wordsOfLengthR n).map (fun _ => (0 : Nat))).sum = 0 := by
    induction wordsOfLengthR n with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih]
  rw [e1, e2, e3, e4, ezero]
  show gW P n _ + (gW P n _ + (gW P n _ + (gW P n _ + 0))) = _
  omega

/-! ### Distance bridges -/

/-- Indicator sums are positive only on a witness. -/
theorem sum_indNat_pos {α : Type} (l : List α) (f : α → Bool)
    (h : (l.map (fun x => indNat (f x))).sum ≠ 0) :
    ∃ x ∈ l, f x = true := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons] at h
    cases hfa : f a with
    | true => exact ⟨a, List.mem_cons_self, hfa⟩
    | false =>
      have hz : indNat (f a) = 0 := by rw [hfa]; rfl
      rw [hz] at h
      obtain ⟨x, hx, hfx⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- A positive count yields a distance witness. -/
theorem qDistLeAt_of_gW_pos (P : Shape) (n : Nat) (q : QC P)
    (h : gW P n q ≠ 0) : ∀ r : Nat, n ≤ r → qDistLeAt P 1 r q = true := by
  intro r hr
  obtain ⟨w, hw, hb⟩ := sum_indNat_pos (wordsOfLengthR n)
    (fun w => evalWordC P w == q) h
  have heval : evalWordC P w = q := of_decide_eq_true hb
  rw [qDistLeAt_one]
  apply (qDistLe_iff P r q).mpr
  refine ⟨w, mem_wordsUpToLength w ?_, heval⟩
  rw [length_of_mem_wordsOfLengthR n w hw]
  exact hr

/-- Far points have zero count (contrapositive form). -/
theorem gW_eq_zero_of_far (P : Shape) (n : Nat) (q : QC P)
    (h : qDistLeAt P 1 n q = false) : gW P n q = 0 := by
  rcases Decidable.em (gW P n q = 0) with h0 | h0
  · exact h0
  · exact absurd (qDistLeAt_of_gW_pos P n q h0 n (Nat.le_refl n))
      (by rw [h]; intro hc; cases hc)

/-- **The count bridge**: on its exact shell the word count equals the
shell-recursion geodesic count. -/
theorem gW_eq_qGeoCountAt (P : Shape) :
    ∀ (n : Nat) (q : QC P), qDistEqAt P 1 n q = true →
      gW P n q = qGeoCountAt P 1 n q := by
  intro n
  induction n with
  | zero =>
    intro q hq
    -- distance 0: q = 1
    have hq1 : q = 1 := by
      have hle : qDistLeAt P 1 0 q = true := band_left hq
      rw [qDistLeAt_one] at hle
      obtain ⟨w, hw, hwq⟩ := (qDistLe_iff P 0 q).mp hle
      have hlen := length_le_of_mem_wordsUpToLength hw
      have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [this] at hwq
      exact hwq.symm
    rw [hq1]
    show indNat ((1 : QC P) == 1) + 0 = (if (1 : QC P) == 1 then 1 else 0)
    have hb : ((1 : QC P) == 1) = true := by
      show decide ((1 : QC P) = 1) = true
      exact decide_eq_true rfl
    rw [hb]
    rfl
  | succ n ih =>
    intro q hq
    rw [gW_succ]
    show _ = qGeoCountAt P 1 (n + 1) q
    have hgc : qGeoCountAt P 1 (n + 1) q
        = ((qBlackNeighbors P q).map
          (fun u => if qShellEq P 1 n u then qGeoCountAt P 1 n u else 0)).sum := by
      show (if qDistEqAt P 1 (n + 1) q then
          ((qBlackNeighbors P q).map
            (fun u => if qShellEq P 1 n u then qGeoCountAt P 1 n u else 0)).sum
        else 0) = _
      rw [hq]
      exact if_pos rfl
    rw [hgc]
    -- expand the neighbour list: q * S s for s in [Ap, Am, Cp, Cm]
    have hnb : qBlackNeighbors P q
        = [q * evalStepC P Step.Ap, q * evalStepC P Step.Am,
           q * evalStepC P Step.Cp, q * evalStepC P Step.Cm] := by
      show [q * aC P, q * invC (aC P), q * cC P, q * invC (cC P)] = _
      rw [evalStepC_Ap, evalStepC_Am, evalStepC_Cp, evalStepC_Cm]
    rw [hnb]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    -- per neighbour: the guarded gc equals gW (zero off-shell, ih on-shell)
    -- a helper: q is NOT within distance n (else distEq (n+1) q fails)
    have hq_far : qDistLeAt P 1 n q = false := by
      have hq_eq : qDistEqAt P 1 (n + 1) q
          = (qDistLeAt P 1 (n + 1) q && ! qDistLeAt P 1 n q) := rfl
      cases hb : qDistLeAt P 1 n q with
      | false => rfl
      | true =>
        rw [hq_eq, hb] at hq
        have hfalse : (qDistLeAt P 1 (n + 1) q && !true) = false := by
          cases qDistLeAt P 1 (n + 1) q <;> rfl
        rw [hfalse] at hq
        cases hq
    have hterm : ∀ s : Step,
        gW P n (q * evalStepC P s)
          = (if qShellEq P 1 n (q * evalStepC P s)
              then qGeoCountAt P 1 n (q * evalStepC P s) else 0) := by
      intro s
      cases hcase : qShellEq P 1 n (q * evalStepC P s) with
      | true =>
        -- on the shell: ih applies (level 0 separately)
        cases n with
        | zero =>
          -- shell-0: q·S s = 1, so q = S s.inv is at distance ≤ 1;
          -- gW 0 (1) = 1 = gc 0 (1)
          have hu1 : q * evalStepC P s = 1 := of_decide_eq_true hcase
          rw [hu1]
          show gW P 0 1 = (if true = true then qGeoCountAt P 1 0 1 else 0)
          have hg : gW P 0 (1 : QC P) = 1 := by
            show indNat ((1 : QC P) == 1) + 0 = 1
            have hb : ((1 : QC P) == 1) = true := decide_eq_true rfl
            rw [hb]
            rfl
          rw [hg, if_pos rfl]
          show 1 = (if (1 : QC P) == 1 then 1 else 0)
          have hb : ((1 : QC P) == 1) = true := decide_eq_true rfl
          rw [hb]
          rfl
        | succ m =>
          have hd : qDistEqAt P 1 (m + 1) (q * evalStepC P s) = true := hcase
          rw [ih (q * evalStepC P s) hd]
          exact (if_pos rfl).symm
      | false =>
        show gW P n (q * evalStepC P s) = 0
        cases n with
        | zero =>
          -- shell-0 false: q·S s ≠ 1, so the single empty word misses
          have hne : ¬(q * evalStepC P s = 1) := by
            intro he
            have : qShellEq P 1 0 (q * evalStepC P s) = true := by
              show decide (q * evalStepC P s = 1) = true
              exact decide_eq_true he
            rw [this] at hcase
            cases hcase
          show indNat (evalWordC P [] == q * evalStepC P s) + 0 = 0
          have hb : ((1 : QC P) == q * evalStepC P s) = false := by
            show decide ((1 : QC P) = q * evalStepC P s) = false
            exact decide_eq_false (fun he => hne he.symm)
          show indNat ((1 : QC P) == q * evalStepC P s) + 0 = 0
          rw [hb]
          rfl
        | succ m =>
          have hcase' : qDistEqAt P 1 (m + 1) (q * evalStepC P s) = false :=
            hcase
          rcases Decidable.em
            (qDistLeAt P 1 (m + 1) (q * evalStepC P s) = true) with hle | hle
          · -- within m+1 but not exactly: within m; then q within m+1 = n,
            -- contradicting hq_far
            exfalso
            have hlt : qDistLeAt P 1 m (q * evalStepC P s) = true := by
              have hunfold : qDistEqAt P 1 (m + 1) (q * evalStepC P s)
                  = (qDistLeAt P 1 (m + 1) (q * evalStepC P s)
                    && ! qDistLeAt P 1 m (q * evalStepC P s)) := rfl
              rw [hunfold, hle] at hcase'
              cases hc2 : qDistLeAt P 1 m (q * evalStepC P s) with
              | true => rfl
              | false => rw [hc2] at hcase'; cases hcase'
            have hq_le : qDistLeAt P 1 (m + 1) q = true := by
              rw [qDistLeAt_one] at hlt ⊢
              obtain ⟨w, hw, hwq⟩ :=
                (qDistLe_iff P m (q * evalStepC P s)).mp hlt
              apply (qDistLe_iff P (m + 1) q).mpr
              refine ⟨w ++ [s.inv], ?_, ?_⟩
              · apply mem_wordsUpToLength
                rw [List.length_append, List.length_cons, List.length_nil]
                have := length_le_of_mem_wordsUpToLength hw
                omega
              · rw [evalWordC_append_step, hwq, mul_step_inv]
            rw [hq_le] at hq_far
            cases hq_far
          · -- not even within m+1: zero count
            apply gW_eq_zero_of_far
            cases hb : qDistLeAt P 1 (m + 1) (q * evalStepC P s) with
            | false => rfl
            | true => exact absurd hb hle
    rw [← hterm Step.Ap, ← hterm Step.Am, ← hterm Step.Cp, ← hterm Step.Cm]
    -- match the s.inv-reindexing of gW_succ: q·S(s.inv) ranges over the
    -- same four neighbours
    have hAp : q * evalStepC P Step.Ap.inv = q * evalStepC P Step.Am := rfl
    have hAm : q * evalStepC P Step.Am.inv = q * evalStepC P Step.Ap := rfl
    have hCp : q * evalStepC P Step.Cp.inv = q * evalStepC P Step.Cm := rfl
    have hCm : q * evalStepC P Step.Cm.inv = q * evalStepC P Step.Cp := rfl
    rw [hAp, hAm, hCp, hCm]
    omega

/-! ### Efficient distance mirrors -/

/-- Positive witness in an indicator sum. -/
theorem sum_indNat_witness_pos {α : Type} (l : List α) (f : α → Bool)
    {x : α} (hx : x ∈ l) (hfx : f x = true) :
    (l.map (fun y => indNat (f y))).sum ≠ 0 := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with he | hx'
    · have h1 : indNat (f a) = 1 := by rw [← he, hfx]; rfl
      omega
    · have h2 := ih hx'
      omega

/-- Word-list distance: some length `k ≤ r` has a positive count. -/
def distLeW (P : Shape) (r : Nat) (q : QC P) : Bool :=
  (List.range (r + 1)).any (fun k => gW P k q != 0)

theorem distLeW_eq (P : Shape) (r : Nat) (q : QC P) :
    distLeW P r q = qDistLeAt P 1 r q := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨k, hk, hgk⟩ := List.any_eq_true.mp h
    have hkr : k ≤ r := by
      have := List.mem_range.mp hk
      omega
    exact qDistLeAt_of_gW_pos P k q
      (by
        intro h0
        rw [h0] at hgk
        cases hgk) r hkr
  · intro h
    rw [qDistLeAt_one] at h
    obtain ⟨w, hw, hwq⟩ := (qDistLe_iff P r q).mp h
    apply List.any_eq_true.mpr
    refine ⟨w.length, List.mem_range.mpr ?_, ?_⟩
    · have := length_le_of_mem_wordsUpToLength hw
      omega
    · have hpos := sum_indNat_witness_pos (wordsOfLengthR w.length)
        (fun v => evalWordC P v == q)
        (mem_wordsOfLengthR w.length w rfl)
        (decide_eq_true hwq)
      show (gW P w.length q != 0) = true
      cases hg : gW P w.length q with
      | zero => exact absurd hg hpos
      | succ k => rfl

def distEqW (P : Shape) (r : Nat) (q : QC P) : Bool :=
  distLeW P r q && ! distLeW P (r - 1) q

theorem distEqW_eq (P : Shape) (r : Nat) (q : QC P) :
    distEqW P r q = qDistEqAt P 1 r q := by
  unfold distEqW
  have h : qDistEqAt P 1 r q
      = (qDistLeAt P 1 r q && ! qDistLeAt P 1 (r - 1) q) := rfl
  rw [h, distLeW_eq, distLeW_eq]

def shellW (P : Shape) (n : Nat) (q : QC P) : Bool :=
  match n with
  | 0 => q == 1
  | _ + 1 => distEqW P n q

theorem shellW_eq (P : Shape) (n : Nat) (q : QC P) :
    shellW P n q = qShellEq P 1 n q := by
  cases n with
  | zero => rfl
  | succ n =>
    show distEqW P (n + 1) q = qDistEqAt P 1 (n + 1) q
    exact distEqW_eq P (n + 1) q

/-! ### Efficient predicate mirror -/

def sigPairW (P : Shape) (d g : Nat) (u : QC P) : Bool :=
  distEqW P d u && (gW P d u == g)

theorem sigPairW_eq (P : Shape) (d g : Nat) (u : QC P) :
    sigPairW P d g u = sigPairB P 1 d g u := by
  unfold sigPairW sigPairB
  rw [distEqW_eq]
  cases hd : qDistEqAt P 1 d u with
  | false =>
    cases (gW P d u == g) <;> cases (qGeoCountAt P 1 d u == g) <;> rfl
  | true =>
    rw [gW_eq_qGeoCountAt P d u hd]

def pairCountNbrW (P : Shape) (q : QC P) (d g : Nat) : Nat :=
  ((qBlackNeighbors P q).map (fun u => indNat (sigPairW P d g u))).sum

theorem pairCountNbrW_eq (P : Shape) (q : QC P) (d g : Nat) :
    pairCountNbrW P q d g = pairCountNbr P 1 q d g := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  rw [sigPairW_eq]

def pairCountTwoW (P : Shape) (q : QC P) (d g : Nat) : Nat :=
  ((qBlackNeighbors P q).map (fun w =>
    ((qBlackNeighbors P w).map (fun u => indNat (sigPairW P d g u))).sum)).sum

theorem pairCountTwoW_eq (P : Shape) (q : QC P) (d g : Nat) :
    pairCountTwoW P q d g = pairCountTwo P 1 q d g := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  rw [sigPairW_eq]

def nearCountNbrW (P : Shape) (q : QC P) (D : Nat) : Nat :=
  ((qBlackNeighbors P q).map (fun u => indNat (distLeW P D u))).sum

theorem nearCountNbrW_eq (P : Shape) (q : QC P) (D : Nat) :
    nearCountNbrW P q D = nearCountNbr P 1 q D := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  rw [distLeW_eq]

def nearCountTwoW (P : Shape) (q : QC P) (D : Nat) : Nat :=
  ((qBlackNeighbors P q).map (fun w =>
    ((qBlackNeighbors P w).map (fun u => indNat (distLeW P D u))).sum)).sum

theorem nearCountTwoW_eq (P : Shape) (q : QC P) (D : Nat) :
    nearCountTwoW P q D = nearCountTwo P 1 q D := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  rw [distLeW_eq]

/-- The efficient root mirror of `qS4At`. -/
def qS4W (c : SigLit) (P : Shape) (q : QC P) : Bool :=
  c.wf
    && distEqW P c.zd q
    && (gW P c.zd q == c.gz)
    && c.nbr.all (fun e => pairCountNbrW P q e.1.1 e.1.2 == e.2)
    && (nearCountNbrW P q 3 == c.nbrTotal)
    && c.two.all (fun e => pairCountTwoW P q e.1.1 e.1.2 == e.2)
    && (nearCountTwoW P q 4 == c.twoTotal)

theorem qS4W_eq (c : SigLit) (P : Shape) (q : QC P) :
    qS4W c P q = qS4At c P 1 q := by
  unfold qS4W qS4At
  rw [distEqW_eq]
  have hn : (fun e : (Nat × Nat) × Nat =>
      pairCountNbrW P q e.1.1 e.1.2 == e.2)
      = (fun e => pairCountNbr P 1 q e.1.1 e.1.2 == e.2) := by
    funext e
    rw [pairCountNbrW_eq]
  have ht : (fun e : (Nat × Nat) × Nat =>
      pairCountTwoW P q e.1.1 e.1.2 == e.2)
      = (fun e => pairCountTwo P 1 q e.1.1 e.1.2 == e.2) := by
    funext e
    rw [pairCountTwoW_eq]
  rw [hn, ht, nearCountNbrW_eq, nearCountTwoW_eq]
  -- remaining mismatch: the gz clause (gW vs qGeoCountAt), guarded by
  -- the shared distEq factor
  cases hd : qDistEqAt P 1 c.zd q with
  | false =>
    cases c.wf <;>
      cases (gW P c.zd q == c.gz) <;>
        cases (qGeoCountAt P 1 c.zd q == c.gz) <;>
          cases c.nbr.all (fun e => pairCountNbr P 1 q e.1.1 e.1.2 == e.2) <;>
            cases (nearCountNbr P 1 q 3 == c.nbrTotal) <;>
              cases c.two.all (fun e => pairCountTwo P 1 q e.1.1 e.1.2 == e.2) <;>
                cases (nearCountTwo P 1 q 4 == c.twoTotal) <;> rfl
  | true =>
    rw [gW_eq_qGeoCountAt P c.zd q hd]


/-! ### Row certificates -/

/-- Legality-checked shape of a generated row. -/
def rowShape? (r : M3Ref) : Option Shape :=
  if h : 0 < r.e11 ∧ 0 < r.e22 ∧ r.e12 < r.e22 ∧ r.t1 < 3 ∧ r.t2 < 3
      ∧ 3 ∣ r.e11 ∧ 3 ∣ r.e12 ∧ 3 ∣ r.e22 then
    some ⟨r.e11, r.e12, r.e22, 3, r.t1, r.t2, h.1, h.2.1, by omega,
      h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2⟩
  else none

/-- The per-row certificate: the literal detects exactly the central
pair at the root of the row's shape. -/
def sigCheckRow (r : M3Ref) : Bool :=
  match rowShape? r with
  | none => false
  | some P =>
    qS4W r.lit P (zC P) && qS4W r.lit P (invC (zC P))
      && (wordsOfLengthR r.lit.zd).all (fun w =>
           !(qS4W r.lit P (evalWordC P w))
             || (evalWordC P w == zC P) || (evalWordC P w == invC (zC P)))

/-- **The certificate spec**: a passing row pins the detector set of
its literal to the central pair. -/
theorem sigCheckRow_spec (r : M3Ref) {P : Shape} (hP : rowShape? r = some P)
    (hc : sigCheckRow r = true) (q : QC P) :
    qS4At r.lit P 1 q = true ↔ (q = zC P ∨ q = invC (zC P)) := by
  have hc' : (qS4W r.lit P (zC P) && qS4W r.lit P (invC (zC P))
      && (wordsOfLengthR r.lit.zd).all (fun w =>
           !(qS4W r.lit P (evalWordC P w))
             || (evalWordC P w == zC P) || (evalWordC P w == invC (zC P))))
      = true := by
    have h := hc
    unfold sigCheckRow at h
    rw [hP] at h
    exact h
  have hz : qS4W r.lit P (zC P) = true :=
    band_left (band_left hc')
  have hzi : qS4W r.lit P (invC (zC P)) = true :=
    band_right (band_left hc')
  have hall := band_right hc'
  constructor
  · intro hq
    -- q is on the zd-shell: extract a word of length exactly zd
    have hshell : qDistEqAt P 1 r.lit.zd q = true := by
      have h1 := band_left (band_left (band_left (band_left
        (band_left (by
          have : qS4At r.lit P 1 q = true := hq
          unfold qS4At at this
          exact this)))))
      exact band_right h1
    have hle : qDistLeAt P 1 r.lit.zd q = true := by
      have hunfold : qDistEqAt P 1 r.lit.zd q
          = (qDistLeAt P 1 r.lit.zd q
            && ! qDistLeAt P 1 (r.lit.zd - 1) q) := rfl
      rw [hunfold] at hshell
      exact band_left hshell
    have hnotlt : qDistLeAt P 1 (r.lit.zd - 1) q = false := by
      have hunfold : qDistEqAt P 1 r.lit.zd q
          = (qDistLeAt P 1 r.lit.zd q
            && ! qDistLeAt P 1 (r.lit.zd - 1) q) := rfl
      rw [hunfold] at hshell
      have h2 := band_right hshell
      cases hb : qDistLeAt P 1 (r.lit.zd - 1) q with
      | false => rfl
      | true => rw [hb] at h2; cases h2
    rw [qDistLeAt_one] at hle
    obtain ⟨w, hw, hwq⟩ := (qDistLe_iff P r.lit.zd q).mp hle
    have hwlen : w.length = r.lit.zd := by
      have hub := length_le_of_mem_wordsUpToLength hw
      rcases Nat.lt_or_ge w.length r.lit.zd with hlt | hge
      · exfalso
        have : qDistLeAt P 1 (r.lit.zd - 1) q = true := by
          rw [qDistLeAt_one]
          apply (qDistLe_iff P (r.lit.zd - 1) q).mpr
          exact ⟨w, mem_wordsUpToLength w (by omega), hwq⟩
        rw [this] at hnotlt
        cases hnotlt
      · omega
    -- the all-scan at w
    have hwmem := mem_wordsOfLengthR r.lit.zd w hwlen
    have hwline := List.all_eq_true.mp hall w hwmem
    have hqw : qS4W r.lit P (evalWordC P w) = true := by
      rw [qS4W_eq, hwq]
      exact hq
    rw [hqw] at hwline
    have hwline2 : ((evalWordC P w == zC P)
        || (evalWordC P w == invC (zC P))) = true := by
      cases h1 : (evalWordC P w == zC P) with
      | true => rfl
      | false =>
        cases h2 : (evalWordC P w == invC (zC P)) with
        | true => rfl
        | false =>
          rw [h1, h2] at hwline
          exact absurd hwline (by decide)
    cases h1 : (evalWordC P w == zC P) with
    | true =>
      exact Or.inl (by rw [← hwq]; exact of_decide_eq_true h1)
    | false =>
      cases h2 : (evalWordC P w == invC (zC P)) with
      | true =>
        exact Or.inr (by rw [← hwq]; exact of_decide_eq_true h2)
      | false =>
        exfalso
        rw [h1, h2] at hwline2
        cases hwline2
  · rintro (rfl | rfl)
    · rw [← qS4W_eq]
      exact hz
    · rw [← qS4W_eq]
      exact hzi

/-- **THE M3 REFERENCE CERTIFICATE**: every generated row passes
(415 shapes: the bounded box and the 217 L = 10 class references). -/
theorem m3RefRows_cert : m3RefRows.all sigCheckRow = true := by
  native_decide

end QC

end Census
