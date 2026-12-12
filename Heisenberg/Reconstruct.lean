import Heisenberg.Rigidity

/-!
# Reconstruction step 1: signed substitution on black steps, and projection-pinning

This file begins the reconstruction packet.  It contributes two pieces:

* `SignedPerm.step` — the action of a signed permutation on a single black step
  symbol `H.Step`, transcribed from the architect's substitution table (induced
  by `SignedPerm.act` on directions).

* `black_neighbor_eq_of_proj` — a root black neighbour of `p` is determined by
  its `(i, j)`-projection.  If `q` is black-adjacent to `p` and `proj q` equals
  the projection of the candidate translate `p * Q.evalStep s`, then in fact
  `q = p * Q.evalStep s`.  This is the "no two distinct black neighbours share a
  projection" fact, proved for general `n ≥ 5` with no `native_decide`.
-/

namespace Heisenberg

namespace Q

variable {n : Nat}

/-- **Signed substitution on black step symbols.**  The signed permutation `σ`
acts on a single black step `s : H.Step` by the architect's table (induced by
`SignedPerm.act` on the four torus directions).  A pure substitution: this is
the symbol-level companion to the direction action. -/
def SignedPerm.step : SignedPerm → H.Step → H.Step
  | SignedPerm.id,          s          => s
  | SignedPerm.negI,        H.Step.Ap  => H.Step.Am
  | SignedPerm.negI,        H.Step.Am  => H.Step.Ap
  | SignedPerm.negI,        H.Step.Cp  => H.Step.Cp
  | SignedPerm.negI,        H.Step.Cm  => H.Step.Cm
  | SignedPerm.negJ,        H.Step.Ap  => H.Step.Ap
  | SignedPerm.negJ,        H.Step.Am  => H.Step.Am
  | SignedPerm.negJ,        H.Step.Cp  => H.Step.Cm
  | SignedPerm.negJ,        H.Step.Cm  => H.Step.Cp
  | SignedPerm.negBoth,     H.Step.Ap  => H.Step.Am
  | SignedPerm.negBoth,     H.Step.Am  => H.Step.Ap
  | SignedPerm.negBoth,     H.Step.Cp  => H.Step.Cm
  | SignedPerm.negBoth,     H.Step.Cm  => H.Step.Cp
  | SignedPerm.swap,        H.Step.Ap  => H.Step.Cp
  | SignedPerm.swap,        H.Step.Am  => H.Step.Cm
  | SignedPerm.swap,        H.Step.Cp  => H.Step.Ap
  | SignedPerm.swap,        H.Step.Cm  => H.Step.Am
  | SignedPerm.swapNegI,    H.Step.Ap  => H.Step.Cp
  | SignedPerm.swapNegI,    H.Step.Am  => H.Step.Cm
  | SignedPerm.swapNegI,    H.Step.Cp  => H.Step.Am
  | SignedPerm.swapNegI,    H.Step.Cm  => H.Step.Ap
  | SignedPerm.swapNegJ,    H.Step.Ap  => H.Step.Cm
  | SignedPerm.swapNegJ,    H.Step.Am  => H.Step.Cp
  | SignedPerm.swapNegJ,    H.Step.Cp  => H.Step.Ap
  | SignedPerm.swapNegJ,    H.Step.Cm  => H.Step.Am
  | SignedPerm.swapNegBoth, H.Step.Ap  => H.Step.Cm
  | SignedPerm.swapNegBoth, H.Step.Am  => H.Step.Cp
  | SignedPerm.swapNegBoth, H.Step.Cp  => H.Step.Am
  | SignedPerm.swapNegBoth, H.Step.Cm  => H.Step.Ap

/-- **A root black neighbour is pinned by its projection** (`n ≥ 5`).  If `q` is
black-adjacent to `p` and shares the projection of the candidate translate
`p * Q.evalStep s`, then `q = p * Q.evalStep s`.

`blackAdjP_iff_exists_step` rewrites `q = p * Q.evalStep t` for some step `t`;
the goal is then `Q.evalStep t = Q.evalStep s` (up to the common `p *`).  Casing
on `t, s` (16 cases): on the four diagonals `t = s` it is `rfl`; on the twelve
off-diagonals the two projections clash in one coordinate.  Each off-diagonal
pair (`Q.evalStep` reducing to `a n`/`inv (a n)`/`c n`/`inv (c n)`) is refuted
by one of `finSucc_ne_finPred`, `finSucc_ne_self`, `finPred_ne_self` applied to
the clashing coordinate, extracted by `congrArg Prod.fst`/`Prod.snd`. -/
theorem black_neighbor_eq_of_proj (n : Nat) [NeZero n] (hn : 5 ≤ n) {p q : Q n} {s : H.Step}
    (hblack : blackAdjP n p q) (hproj : proj q = proj (p * Q.evalStep s)) :
    q = p * Q.evalStep s := by
  obtain ⟨t, rfl⟩ := (blackAdjP_iff_exists_step n p q).1 hblack
  cases t <;> cases s <;>
    first
      | rfl
      | (exfalso
         simp only [Q.evalStep, proj_mul_a, proj_mul_ainv, proj_mul_c, proj_mul_cinv] at hproj
         first
           | exact finSucc_ne_finPred n hn p.i (congrArg Prod.fst hproj)
           | exact finSucc_ne_finPred n hn p.i (congrArg Prod.fst hproj).symm
           | exact finSucc_ne_self n hn p.i (congrArg Prod.fst hproj)
           | exact finSucc_ne_self n hn p.i (congrArg Prod.fst hproj).symm
           | exact finPred_ne_self n hn p.i (congrArg Prod.fst hproj)
           | exact finPred_ne_self n hn p.i (congrArg Prod.fst hproj).symm
           | exact finSucc_ne_finPred n hn p.j (congrArg Prod.snd hproj)
           | exact finSucc_ne_finPred n hn p.j (congrArg Prod.snd hproj).symm)

/-! ### Direction-step companion to the black substitution

The black-step substitution `SignedPerm.step` is the symbol-level companion of
the four cardinal torus directions.  `stepDir` names those directions, and the
two theorems below pin down (i) that projecting a black translate `p * evalStep
s` performs the matching direction-step on `proj p`, and (ii) that `act σ`
conjugates the direction-steps exactly as `SignedPerm.step` permutes the
symbols. -/

/-- **Direction of a black step on the torus.**  Each black step symbol moves
the `(i, j)`-projection by one cyclic unit in a cardinal direction:
`Ap` east, `Am` west, `Cp` north, `Cm` south. -/
def stepDir (n : Nat) [NeZero n] : H.Step → Torus n → Torus n
  | H.Step.Ap, v => tEast n v
  | H.Step.Am, v => tWest n v
  | H.Step.Cp, v => tNorth n v
  | H.Step.Cm, v => tSouth n v

/-- **Projecting a black step is the matching direction-step on the projection.**
`proj (p * evalStep s) = stepDir s (proj p)`.  Casing on `s` reduces `evalStep`
to the four generators; each `proj_mul_*` formula matches the corresponding
`tEast`/`tWest`/`tNorth`/`tSouth` after `proj` unfolds `(proj p).1 = p.i`,
`(proj p).2 = p.j`. -/
theorem proj_mul_evalStep_eq_stepDir (n : Nat) [NeZero n] (p : Q n) (s : H.Step) :
    proj (p * Q.evalStep s) = stepDir n s (proj p) := by
  cases s <;>
    simp only [Q.evalStep, stepDir, tEast, tWest, tNorth, tSouth,
      proj_mul_a, proj_mul_ainv, proj_mul_c, proj_mul_cinv] <;>
    rfl

/-- **Directional equivariance of the signed action.**  `act σ` carries the
`s`-direction-step to the `(step σ s)`-direction-step on the moved point:
`act σ (stepDir s v) = stepDir (step σ s) (act σ v)`.  The 32 cases (8 signed
permutations × 4 steps) reduce by the cyclic-shift identities
`finNeg_finSucc` (`finNeg (finSucc x) = finPred (finNeg x)`) and
`finNeg_finPred` (`finNeg (finPred x) = finSucc (finNeg x)`); the `swap*` cases
exchange coordinates by defeq. -/
theorem SignedPerm.act_stepDir (n : Nat) [NeZero n] (σ : SignedPerm) (s : H.Step) (v : Torus n) :
    SignedPerm.act n σ (stepDir n s v) = stepDir n (SignedPerm.step σ s) (SignedPerm.act n σ v) := by
  cases σ <;> cases s <;>
    simp only [SignedPerm.act, SignedPerm.step, stepDir, tEast, tWest, tNorth, tSouth,
      finNeg_finSucc, finNeg_finPred]

/-- **A black automorphism realised by a signed permutation steps by `step σ`.**
If `torusMap n φ` agrees with `SignedPerm.act n σ` on the torus, then `φ` carries
the black translate `p * evalStep s` to `φ p * evalStep (step σ s)`.  The black
edge `p ~ p * evalStep s` pushes through `φ.map_black`, so the image is a root
black neighbour of `φ p`; `black_neighbor_eq_of_proj` pins it down once the two
projections agree.  The left projection rewrites through the descent square
(`torusMap_proj`), the hypothesis `htorus`, and `proj_mul_evalStep_eq_stepDir`
to `act σ (stepDir s (proj p))`; the right projection rewrites to
`stepDir (step σ s) (act σ (proj p))`; `act_stepDir` equates them. -/
theorem BlackAut.maps_step_by_signed (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (σ : SignedPerm)
    (htorus : ∀ v, torusMap n φ v = SignedPerm.act n σ v)
    (p : Q n) (s : H.Step) :
    φ.toFun (p * Q.evalStep s) = φ.toFun p * Q.evalStep (SignedPerm.step σ s) := by
  have hblack : blackAdjP n (φ.toFun p) (φ.toFun (p * Q.evalStep s)) :=
    φ.map_black.mp ((blackAdjP_iff_exists_step n p (p * Q.evalStep s)).2 ⟨s, rfl⟩)
  apply black_neighbor_eq_of_proj (n := n) (hn := hn) (s := SignedPerm.step σ s) hblack
  have hL : proj (φ.toFun (p * Q.evalStep s)) = SignedPerm.act n σ (stepDir n s (proj p)) := by
    rw [← torusMap_proj n hn φ (p * Q.evalStep s), htorus, proj_mul_evalStep_eq_stepDir]
  have hR : proj (φ.toFun p * Q.evalStep (SignedPerm.step σ s))
      = stepDir n (SignedPerm.step σ s) (SignedPerm.act n σ (proj p)) := by
    rw [proj_mul_evalStep_eq_stepDir, ← torusMap_proj n hn φ p, htorus]
  rw [hL, hR, SignedPerm.act_stepDir]

/-- **Signed substitution on a black word.**  Apply the symbol-level black
substitution `SignedPerm.step σ` to every step of a word. -/
def SignedPerm.mapWord (σ : SignedPerm) (w : H.Word) : H.Word :=
  w.map (SignedPerm.step σ)

/-- **A black automorphism realised by a signed permutation maps a whole word by
`mapWord σ`.**  Induction on `w` (generalizing the base point `p`): the `nil`
case collapses both sides to `φ p` via `mul_one_Q` (`mapWord σ [] = []`); the
`cons` case reassociates the source to `(p * evalStep s) * evalWord ss`
(`mul_assoc_Q` backward), applies the induction hypothesis at `p * evalStep s`,
then `maps_step_by_signed` turns `φ (p * evalStep s)` into
`φ p * evalStep (step σ s)`, and a forward `mul_assoc_Q` matches the
`step σ s :: mapWord σ ss` shape of the right-hand side. -/
theorem BlackAut.maps_word_by_signed (n : Nat) [NeZero n] (hn : 5 ≤ n)
    (φ : BlackAut n) (σ : SignedPerm)
    (htorus : ∀ v, torusMap n φ v = SignedPerm.act n σ v)
    (p : Q n) (w : H.Word) :
    φ.toFun (p * Q.evalWord w) = φ.toFun p * Q.evalWord (SignedPerm.mapWord σ w) := by
  induction w generalizing p with
  | nil =>
    show φ.toFun (p * Q.evalWord ([] : H.Word)) = φ.toFun p * Q.evalWord (SignedPerm.mapWord σ ([] : H.Word))
    rw [show Q.evalWord ([] : H.Word) = Q.one n from rfl, mul_one_Q,
        show SignedPerm.mapWord σ ([] : H.Word) = ([] : H.Word) from rfl,
        show Q.evalWord ([] : H.Word) = Q.one n from rfl, mul_one_Q]
  | cons s ss ih =>
    have hassoc : p * Q.evalWord (s :: ss) = (p * Q.evalStep s) * Q.evalWord ss := by
      show p * (Q.evalStep s * Q.evalWord ss) = (p * Q.evalStep s) * Q.evalWord ss
      rw [← mul_assoc_Q]
    rw [hassoc, ih (p * Q.evalStep s), maps_step_by_signed n hn φ σ htorus p s]
    show (φ.toFun p * Q.evalStep (SignedPerm.step σ s)) * Q.evalWord (SignedPerm.mapWord σ ss)
        = φ.toFun p * Q.evalWord (SignedPerm.mapWord σ (s :: ss))
    rw [show SignedPerm.mapWord σ (s :: ss) = SignedPerm.step σ s :: SignedPerm.mapWord σ ss from rfl,
        show Q.evalWord (SignedPerm.step σ s :: SignedPerm.mapWord σ ss)
              = Q.evalStep (SignedPerm.step σ s) * Q.evalWord (SignedPerm.mapWord σ ss) from rfl,
        mul_assoc_Q]

/-! ### Relator words and their `H`-level evaluations

The two black relators of `H` are the `n`-fold powers `A^n`, `C^n` of the
non-central generators, and the commutator `A C A⁻¹ C⁻¹`.  This block records
the words (`wordA`, `wordC`, `commAC`) and computes their `H`-evaluations:
`A^n = ⟨n,0,0⟩`, `C^n = ⟨0,n,0⟩`, and `A C A⁻¹ C⁻¹ = Z` (with the reversed-sign
companion `A⁻¹ C⁻¹ A C = Z` as well).  All are `Int`-level (no `NeZero`/`n > 0`
hypothesis needed).  The four `replicate` evaluations go by induction on `n`,
each successor step a single `H`-multiplication (`H.A * ⟨k,0,0⟩ = ⟨k+1,0,0⟩`,
etc.) proved coordinatewise via `H.ext` + the generator coordinates + `omega`. -/

/-- The relator word `A^n` (the `i`-direction relator). -/
def wordA (n : Nat) : H.Word := List.replicate n H.Step.Ap

/-- The relator word `C^n` (the `j`-direction relator). -/
def wordC (n : Nat) : H.Word := List.replicate n H.Step.Cp

/-- The commutator relator word `A C A⁻¹ C⁻¹`. -/
def commAC : H.Word := [H.Step.Ap, H.Step.Cp, H.Step.Am, H.Step.Cm]

/-- **`H.evalWord (A^n) = ⟨n, 0, 0⟩`.**  Induction on `n`: the base case is
`evalWord [] = 1 = ⟨0,0,0⟩`; each successor multiplies on the left by
`Step.eval Ap = H.A = ⟨1,0,0⟩`, advancing the `i`-coordinate. -/
theorem H.evalWord_replicate_Ap (n : Nat) :
    H.evalWord (List.replicate n H.Step.Ap) = ⟨(n : Int), 0, 0⟩ := by
  induction n with
  | zero => show (1 : H) = ⟨((0:Nat) : Int), 0, 0⟩; ext <;> simp
  | succ k ih =>
    rw [List.replicate_succ, H.evalWord_cons, ih]
    show H.A * (⟨(k:Int),0,0⟩ : H) = ⟨((k+1 : Nat) : Int), 0, 0⟩
    ext
    · show H.A.i + (k:Int) = ((k+1:Nat):Int); rw [H.A_i]; push_cast; omega
    · show H.A.j + 0 = 0; rw [H.A_j]; omega
    · show H.A.k + 0 + H.A.i * 0 = 0; rw [H.A_k, H.A_i]; omega

/-- **`H.evalWord (A⁻ⁿ) = ⟨-n, 0, 0⟩`.**  Same induction with `Step.eval Am =
H.A⁻¹ = ⟨-1,0,0⟩` retarding the `i`-coordinate. -/
theorem H.evalWord_replicate_Am (n : Nat) :
    H.evalWord (List.replicate n H.Step.Am) = ⟨-(n : Int), 0, 0⟩ := by
  induction n with
  | zero => show (1 : H) = ⟨-((0:Nat) : Int), 0, 0⟩; ext <;> simp
  | succ k ih =>
    rw [List.replicate_succ, H.evalWord_cons, ih]
    show H.A⁻¹ * (⟨-(k:Int),0,0⟩ : H) = ⟨-((k+1 : Nat) : Int), 0, 0⟩
    ext
    · show H.A⁻¹.i + -(k:Int) = -((k+1:Nat):Int); rw [H.inv_i, H.A_i]; push_cast; omega
    · show H.A⁻¹.j + 0 = 0; rw [H.inv_j, H.A_j]; omega
    · show H.A⁻¹.k + 0 + H.A⁻¹.i * 0 = 0; rw [H.inv_k, H.A_i, H.A_j, H.A_k]; omega

/-- **`H.evalWord (C^n) = ⟨0, n, 0⟩`.**  Mirror of `evalWord_replicate_Ap` with
`Step.eval Cp = H.C = ⟨0,1,0⟩` advancing the `j`-coordinate. -/
theorem H.evalWord_replicate_Cp (n : Nat) :
    H.evalWord (List.replicate n H.Step.Cp) = ⟨0, (n : Int), 0⟩ := by
  induction n with
  | zero => show (1 : H) = ⟨0, ((0:Nat) : Int), 0⟩; ext <;> simp
  | succ k ih =>
    rw [List.replicate_succ, H.evalWord_cons, ih]
    show H.C * (⟨0,(k:Int),0⟩ : H) = ⟨0, ((k+1 : Nat) : Int), 0⟩
    ext
    · show H.C.i + 0 = 0; rw [H.C_i]; omega
    · show H.C.j + (k:Int) = ((k+1:Nat):Int); rw [H.C_j]; push_cast; omega
    · show H.C.k + 0 + H.C.i * (k:Int) = 0; rw [H.C_k, H.C_i]; omega

/-- **`H.evalWord (C⁻ⁿ) = ⟨0, -n, 0⟩`.**  Mirror with `Step.eval Cm = H.C⁻¹ =
⟨0,-1,0⟩` retarding the `j`-coordinate. -/
theorem H.evalWord_replicate_Cm (n : Nat) :
    H.evalWord (List.replicate n H.Step.Cm) = ⟨0, -(n : Int), 0⟩ := by
  induction n with
  | zero => show (1 : H) = ⟨0, -((0:Nat) : Int), 0⟩; ext <;> simp
  | succ k ih =>
    rw [List.replicate_succ, H.evalWord_cons, ih]
    show H.C⁻¹ * (⟨0,-(k:Int),0⟩ : H) = ⟨0, -((k+1 : Nat) : Int), 0⟩
    ext
    · show H.C⁻¹.i + 0 = 0; rw [H.inv_i, H.C_i]; omega
    · show H.C⁻¹.j + -(k:Int) = -((k+1:Nat):Int); rw [H.inv_j, H.C_j]; push_cast; omega
    · show H.C⁻¹.k + 0 + H.C⁻¹.i * -(k:Int) = 0;
      rw [H.inv_k, H.inv_i, H.C_i, H.C_j, H.C_k]; omega

/-- **`H.evalWord (A C A⁻¹ C⁻¹) = Z`.**  The black commutator evaluates to the
central generator in the `+ i·j'` convention; a direct four-fold product,
closed coordinatewise. -/
theorem H.evalWord_commAC : H.evalWord commAC = H.Z := by
  show H.A * (H.C * (H.A⁻¹ * (H.C⁻¹ * 1))) = H.Z
  ext <;> simp [H.A, H.C, H.Z] <;> omega

/-- **`H.evalWord (A⁻¹ C⁻¹ A C) = Z`.**  The reversed-sign companion of
`evalWord_commAC` (the commutator `[A⁻¹, C⁻¹]`), also central, value `Z`. -/
theorem H.evalWord_commAC_negBoth :
    H.evalWord [H.Step.Am, H.Step.Cm, H.Step.Ap, H.Step.Cp] = H.Z := by
  show H.A⁻¹ * (H.C⁻¹ * (H.A * (H.C * 1))) = H.Z
  ext <;> simp [H.A, H.C, H.Z] <;> omega

/-! ### Reduce endpoints of the relator words

The `H`-endpoints of the relator words (`⟨±n,0,0⟩`, `⟨0,±n,0⟩`) reduce to the
two central elements `z n` and `(z n)⁻¹` of the finite quotient.  The `i`/`j`
coordinates land on `0` (`(±n).emod n = 0`), and the `k`-coordinate carries
`(±n).ediv n = ±1` through `reduce`'s carry term, giving `intToFin n (±1)` —
`(1 : Fin n)` for `+1` (the `z n` cases) and the `n - 1` value of `(z n)⁻¹`
for `-1` (matched via `invz_i`/`invz_j`/`invz_k_val`).

Int facts used: `(n:Int).emod n = 0` (`Int.emod_self`), `(-(n:Int)).emod n = 0`
(`-(n) = n·(-1)`, `Int.mul_emod_right`), `(n:Int).ediv n = 1` (`Int.ediv_self`),
`(-(n:Int)).ediv n = -1` (`Int.mul_ediv_cancel_left`). -/

/-- **`reduce n ⟨n, 0, 0⟩ = z n`.**  `A^n`'s endpoint: `i = intToFin n n = 0`
(`n ≡ 0`), `j = 0`, `k = intToFin n (0 + n/n - 0/n) = intToFin n 1 = 1`. -/
theorem reduce_posA_n (n : Nat) [NeZero n] : reduce n ⟨(n : Int), 0, 0⟩ = Q.z n := by
  refine Q_ext ?_ ?_ ?_
  · show intToFin n (n:Int) = (Q.z n).i
    apply Fin.ext
    rw [show (Q.z n).i.val = 0 from rfl]
    apply intToFin_val_eq_of_emod
    show (n:Int) % n = ((0:Nat):Int)
    rw [Int.emod_self]; rfl
  · show intToFin n (0:Int) = (Q.z n).j
    rw [intToFin_zero]; rfl
  · show intToFin n ((0:Int) + (n:Int).ediv n - (0:Int).ediv n) = (Q.z n).k
    have hnd : (n:Int).ediv n = 1 := by
      show (n:Int)/n = 1; exact Int.ediv_self (by exact_mod_cast (NeZero.ne n))
    have hzd : (0:Int).ediv n = 0 := by show (0:Int)/n = 0; exact Int.zero_ediv n
    rw [hnd, hzd, Int.zero_add, Int.sub_zero, intToFin_one]; rfl

/-- **`reduce n ⟨-n, 0, 0⟩ = (z n)⁻¹`.**  `A⁻ⁿ`'s endpoint: `i = intToFin n (-n)
= 0`, `j = 0`, `k = intToFin n (0 + (-n)/n - 0/n) = intToFin n (-1)`, whose
`.val` is `n - 1` (`negOne_emod_nat`), matching `(z n)⁻¹` via `invz_i`/`invz_j`/
`invz_k_val`. -/
theorem reduce_negA_n (n : Nat) [NeZero n] : reduce n ⟨-(n : Int), 0, 0⟩ = Q.inv (Q.z n) := by
  refine Q_ext ?_ ?_ (Fin.ext ?_)
  · show intToFin n (-(n:Int)) = (Q.inv (Q.z n)).i
    rw [invz_i n]
    apply Fin.ext
    rw [show (0:Fin n).val = 0 from rfl]
    apply intToFin_val_eq_of_emod
    show (-(n:Int)) % n = ((0:Nat):Int)
    have h : (-(n:Int)) = (n:Int) * (-1) := by rw [Int.mul_neg_one]
    rw [h, Int.mul_emod_right]; rfl
  · show intToFin n (0:Int) = (Q.inv (Q.z n)).j
    rw [invz_j n, intToFin_zero]
  · rw [invz_k_val n]
    show (intToFin n ((0:Int) + (-(n:Int)).ediv n - (0:Int).ediv n)).val = n - 1
    have hnd : (-(n:Int)).ediv n = -1 := by
      show (-(n:Int))/n = -1
      have h : (-(n:Int)) = (n:Int) * (-1) := by rw [Int.mul_neg_one]
      rw [h, Int.mul_ediv_cancel_left _ (by exact_mod_cast (NeZero.ne n))]
    have hzd : (0:Int).ediv n = 0 := by show (0:Int)/n = 0; exact Int.zero_ediv n
    rw [hnd, hzd, Int.zero_add, Int.sub_zero]
    exact intToFin_val_eq_of_emod n (negOne_emod_nat n)

/-- **`reduce n ⟨0, n, 0⟩ = (z n)⁻¹`.**  `C^n`'s endpoint: `j = intToFin n n =
0`, `i = 0`, `k = intToFin n (0 + 0/n - n/n) = intToFin n (-1)` (the `-j/n`
carry gives `-1`), value `n - 1` matching `(z n)⁻¹`. -/
theorem reduce_posC_n (n : Nat) [NeZero n] : reduce n ⟨0, (n : Int), 0⟩ = Q.inv (Q.z n) := by
  refine Q_ext ?_ ?_ (Fin.ext ?_)
  · show intToFin n (0:Int) = (Q.inv (Q.z n)).i
    rw [invz_i n, intToFin_zero]
  · show intToFin n (n:Int) = (Q.inv (Q.z n)).j
    rw [invz_j n]
    apply Fin.ext
    rw [show (0:Fin n).val = 0 from rfl]
    apply intToFin_val_eq_of_emod
    show (n:Int) % n = ((0:Nat):Int)
    rw [Int.emod_self]; rfl
  · rw [invz_k_val n]
    show (intToFin n ((0:Int) + (0:Int).ediv n - (n:Int).ediv n)).val = n - 1
    have hnd : (n:Int).ediv n = 1 := by
      show (n:Int)/n = 1; exact Int.ediv_self (by exact_mod_cast (NeZero.ne n))
    have hzd : (0:Int).ediv n = 0 := by show (0:Int)/n = 0; exact Int.zero_ediv n
    rw [hnd, hzd, Int.zero_add, Int.zero_sub]
    exact intToFin_val_eq_of_emod n (negOne_emod_nat n)

/-- **`reduce n ⟨0, -n, 0⟩ = z n`.**  `C⁻ⁿ`'s endpoint: `j = intToFin n (-n) =
0`, `i = 0`, `k = intToFin n (0 + 0/n - (-n)/n) = intToFin n 1 = 1`. -/
theorem reduce_negC_n (n : Nat) [NeZero n] : reduce n ⟨0, -(n : Int), 0⟩ = Q.z n := by
  refine Q_ext ?_ ?_ ?_
  · show intToFin n (0:Int) = (Q.z n).i
    rw [intToFin_zero]; rfl
  · show intToFin n (-(n:Int)) = (Q.z n).j
    apply Fin.ext
    rw [show (Q.z n).j.val = 0 from rfl]
    apply intToFin_val_eq_of_emod
    show (-(n:Int)) % n = ((0:Nat):Int)
    have h : (-(n:Int)) = (n:Int) * (-1) := by rw [Int.mul_neg_one]
    rw [h, Int.mul_emod_right]; rfl
  · show intToFin n ((0:Int) + (0:Int).ediv n - (-(n:Int)).ediv n) = (Q.z n).k
    have hnd : (-(n:Int)).ediv n = -1 := by
      show (-(n:Int))/n = -1
      have h : (-(n:Int)) = (n:Int) * (-1) := by rw [Int.mul_neg_one]
      rw [h, Int.mul_ediv_cancel_left _ (by exact_mod_cast (NeZero.ne n))]
    have hzd : (0:Int).ediv n = 0 := by show (0:Int)/n = 0; exact Int.zero_ediv n
    rw [hnd, hzd, Int.zero_add, Int.zero_sub, Int.neg_neg, intToFin_one]; rfl

/-! ### `z` and `z⁻¹` are distinct for `n ≥ 5` -/

/-- **`z n ≠ (z n)⁻¹` for `n ≥ 5`.**  Compare central coordinates:
`(z n).k.val = 1 % n = 1` (since `n ≥ 5 > 1`) while `(z n)⁻¹.k.val = n - 1`
(`invz_k_val`); `1 = n - 1` contradicts `n ≥ 5` by `omega`. -/
theorem z_ne_zinv_nge5 (n : Nat) [NeZero n] (hn : 5 ≤ n) : Q.z n ≠ Q.inv (Q.z n) := by
  intro h
  have hk := congrArg (fun q => q.k.val) h
  simp only at hk
  rw [invz_k_val n] at hk
  have hzk : (Q.z n).k.val = 1 := by
    show (1 % n) = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [hzk] at hk
  omega

/-! ### `Q`-evaluations of the relator words and their signed substitutes

Each relator word evaluates in the finite quotient `Q n` to a central element
(`z n` or `(z n)⁻¹`).  The mechanism is uniform: `reduce_evalWord` rewrites the
`Q`-evaluation as `reduce n (H.evalWord w)`; the `H`-evaluation of the word is
one of the `⟨±n,0,0⟩`/`⟨0,±n,0⟩`/`Z` values computed above; and the matching
`reduce_*`/`reduce_Z` lands the central element.  For the signed substitutes,
`SignedPerm.mapWord σ w = w.map (SignedPerm.step σ)` and `List.map_replicate`
turn a `replicate`-word into another `replicate`-word (each `step σ s` computing
by `rfl`); the four-element `commAC` is rewritten by `simp [SignedPerm.step]`. -/

/-- **`Q.evalWord (A^n) = z n`** (`n ≥ 1`). -/
theorem eval_wordA (n : Nat) [NeZero n] : Q.evalWord (wordA n) = Q.z n := by
  rw [reduce_evalWord,
      show H.evalWord (wordA n) = (⟨(n : Int), 0, 0⟩ : H) from H.evalWord_replicate_Ap n]
  exact reduce_posA_n n

/-- **`Q.evalWord (C^n) = (z n)⁻¹`** (`n ≥ 1`). -/
theorem eval_wordC (n : Nat) [NeZero n] : Q.evalWord (wordC n) = Q.inv (Q.z n) := by
  rw [reduce_evalWord,
      show H.evalWord (wordC n) = (⟨0, (n : Int), 0⟩ : H) from H.evalWord_replicate_Cp n]
  exact reduce_posC_n n

/-- **`Q.evalWord (A C A⁻¹ C⁻¹) = z n`** (`n ≥ 1`). -/
theorem eval_commAC (n : Nat) [NeZero n] : Q.evalWord commAC = Q.z n := by
  rw [reduce_evalWord, H.evalWord_commAC, reduce_Z]

/-- **`Q.evalWord (negI · A^n) = (z n)⁻¹`.**  `step negI Ap = Am`, so the signed
substitute is `A⁻ⁿ`, whose endpoint reduces to `(z n)⁻¹`. -/
theorem eval_mapWord_negI_wordA (n : Nat) [NeZero n] :
    Q.evalWord (SignedPerm.mapWord SignedPerm.negI (wordA n)) = Q.inv (Q.z n) := by
  rw [show SignedPerm.mapWord SignedPerm.negI (wordA n) = List.replicate n H.Step.Am by
        unfold SignedPerm.mapWord wordA; rw [List.map_replicate]; rfl]
  rw [reduce_evalWord, H.evalWord_replicate_Am, reduce_negA_n]

/-- **`Q.evalWord (negI · C^n) = (z n)⁻¹`.**  `step negI Cp = Cp`, so the signed
substitute is `C^n`, whose endpoint reduces to `(z n)⁻¹`. -/
theorem eval_mapWord_negI_wordC (n : Nat) [NeZero n] :
    Q.evalWord (SignedPerm.mapWord SignedPerm.negI (wordC n)) = Q.inv (Q.z n) := by
  rw [show SignedPerm.mapWord SignedPerm.negI (wordC n) = List.replicate n H.Step.Cp by
        unfold SignedPerm.mapWord wordC; rw [List.map_replicate]; rfl]
  rw [reduce_evalWord, H.evalWord_replicate_Cp, reduce_posC_n]

/-- **`Q.evalWord (negBoth · A^n) = (z n)⁻¹`.**  `step negBoth Ap = Am`, so the
signed substitute is `A⁻ⁿ`, whose endpoint reduces to `(z n)⁻¹`. -/
theorem eval_mapWord_negBoth_wordA (n : Nat) [NeZero n] :
    Q.evalWord (SignedPerm.mapWord SignedPerm.negBoth (wordA n)) = Q.inv (Q.z n) := by
  rw [show SignedPerm.mapWord SignedPerm.negBoth (wordA n) = List.replicate n H.Step.Am by
        unfold SignedPerm.mapWord wordA; rw [List.map_replicate]; rfl]
  rw [reduce_evalWord, H.evalWord_replicate_Am, reduce_negA_n]

/-- **`Q.evalWord (negBoth · A C A⁻¹ C⁻¹) = z n`.**  `step negBoth` sends the
commutator `[A,C]` to `[A⁻¹,C⁻¹] = A⁻¹ C⁻¹ A C`, which is again central with
value `Z`, reducing to `z n`. -/
theorem eval_mapWord_negBoth_commAC (n : Nat) [NeZero n] :
    Q.evalWord (SignedPerm.mapWord SignedPerm.negBoth commAC) = Q.z n := by
  rw [show SignedPerm.mapWord SignedPerm.negBoth commAC
        = [H.Step.Am, H.Step.Cm, H.Step.Ap, H.Step.Cp] by
        simp [SignedPerm.mapWord, commAC, SignedPerm.step]]
  rw [reduce_evalWord, H.evalWord_commAC_negBoth, reduce_Z]

end Q

end Heisenberg
