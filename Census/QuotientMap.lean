import Census.XBFamiliesGen

namespace Census.QC

open Heisenberg

/-- The map induced by an inclusion of census lattices. -/
def quotientMap (P R : Shape) (_hN : ∀ h : H, memN P h → memN R h)
    (p : QC P) : QC R := reduceC R (liftC p)

theorem reduceC_eq_of_memN_diff (R : Shape) {a b : H}
    (h : memN R (a * b⁻¹)) : reduceC R a = reduceC R b := by
  have key := reduceC_left_coset R h b
  rw [H.mul_assoc', H.inv_mul_self', H.mul_one'] at key
  exact key

theorem quotientMap_reduce (P R : Shape) (hN : ∀ h : H, memN P h → memN R h)
    (h : H) : quotientMap P R hN (reduceC P h) = reduceC R h := by
  apply reduceC_eq_of_memN_diff
  apply hN
  apply memN_of_reduceC_eq
  exact reduceC_liftC _

theorem quotientMap_mul (P R : Shape) (hN : ∀ h : H, memN P h → memN R h)
    (p q : QC P) : quotientMap P R hN (p * q) =
      quotientMap P R hN p * quotientMap P R hN q := by
  rw [mul_def, quotientMap_reduce, reduceC_mul]
  rfl

theorem quotientMap_one (P R : Shape) (hN : ∀ h : H, memN P h → memN R h) :
    quotientMap P R hN 1 = 1 := by
  exact reduceC_one R

theorem quotientMap_step (P R : Shape) (hN : ∀ h : H, memN P h → memN R h)
    (s : Step) : quotientMap P R hN (evalStepC P s) = evalStepC R s :=
  quotientMap_reduce P R hN _

theorem quotientMap_surjective (P R : Shape)
    (hN : ∀ h : H, memN P h → memN R h) :
    ∀ q : QC R, ∃ p : QC P, quotientMap P R hN p = q := by
  intro q
  exact ⟨reduceC P (liftC q), by rw [quotientMap_reduce, reduceC_liftC]⟩

theorem quotientMap_adj (P R : Shape) (hN : ∀ h : H, memN P h → memN R h)
    {p q : QC P} (h : blackAdjC P p q) :
    blackAdjC R (quotientMap P R hN p) (quotientMap P R hN q) := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s, by rw [quotientMap_mul, quotientMap_step]⟩

theorem quotientMap_kernel_iff (P R : Shape)
    (hN : ∀ h : H, memN P h → memN R h) (p : QC P) :
    quotientMap P R hN p = 1 ↔ memN R (liftC p) :=
  ⟨memN_of_reduceC_eq_one R, reduceC_eq_one_of_memN R⟩

theorem quotientMap_fiber_iff (P R : Shape)
    (hN : ∀ h : H, memN P h → memN R h) (p q : QC P) :
    quotientMap P R hN p = quotientMap P R hN q ↔
      memN R (liftC p * (liftC q)⁻¹) :=
  ⟨memN_of_reduceC_eq R, reduceC_eq_of_memN_diff R⟩

/-- Reducing the central period enlarges the lattice. -/
theorem memN_centralQuotientTo (F : Shape) (m : Nat) (hm0 : 0 < m)
    (hm : m ∣ F.m) {h : H} (hh : memN F h) :
    memN (centralQuotientTo F m hm0 hm) h := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm0⟩
  obtain ⟨a, b, hi, hj, ht⟩ := hh
  refine ⟨a, b, hi, hj, ?_⟩
  have hmI : (m : Int) ∣ (F.m : Int) := by exact_mod_cast hm
  have ht' := Int.dvd_trans hmI ht
  have h1 := dvd_mul_left' (intToFinP_dvd_sub m (F.t1 : Int)) a
  have h2 := dvd_mul_left' (intToFinP_dvd_sub m (F.t2 : Int)) b
  have hd := Int.dvd_sub ht' (Int.dvd_add h1 h2)
  change (m : Int) ∣ h.k -
    (a * ((intToFinP m (F.t1 : Int)).val : Int) +
     b * ((intToFinP m (F.t2 : Int)).val : Int))
  have heq : h.k -
      (a * ((intToFinP m (F.t1 : Int)).val : Int) +
       b * ((intToFinP m (F.t2 : Int)).val : Int)) =
      (h.k - (a * (F.t1 : Int) + b * (F.t2 : Int))) -
      (a * (((intToFinP m (F.t1 : Int)).val : Int) - (F.t1 : Int)) +
       b * (((intToFinP m (F.t2 : Int)).val : Int) - (F.t2 : Int))) := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  rw [heq]
  exact hd

def centralMap (F : Shape) (m : Nat) (hm0 : 0 < m) (hm : m ∣ F.m) :
    QC F → QC (centralQuotientTo F m hm0 hm) :=
  quotientMap F _ (fun _ => memN_centralQuotientTo F m hm0 hm)

theorem centralMap_coordinates (F : Shape) (m : Nat) (hm0 : 0 < m)
    (hm : m ∣ F.m) (p : QC F) :
    centralMap F m hm0 hm p =
      ⟨p.x, p.y, @intToFinP m ⟨Nat.ne_of_gt hm0⟩ (p.t.val : Int)⟩ := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm0⟩
  let D := centralQuotientTo F m hm0 hm
  have hx : carry1 D (liftC p) = 0 := carry1_liftC p
  have hy : carry2 D (liftC p) = 0 := carry2_liftC p
  apply QC.ext
  · exact intToFinP_natCast F.e11 p.x
  · change intToFinP F.e22 (yShift D (liftC p)) = p.y
    simp only [yShift, hx, Int.zero_mul, Int.sub_zero, liftC_j]
    exact intToFinP_natCast F.e22 p.y
  · change intToFinP m ((liftC p).k - carry1 D (liftC p) * (D.t1 : Int) -
      carry2 D (liftC p) * (D.t2 : Int)) = _
    rw [hx, hy, Int.zero_mul, Int.sub_zero, Int.zero_mul, Int.sub_zero]
    rfl

theorem centralMap_mul (F : Shape) (m : Nat) (hm0 : 0 < m)
    (hm : m ∣ F.m) (p q : QC F) :
    centralMap F m hm0 hm (p * q) =
      centralMap F m hm0 hm p * centralMap F m hm0 hm q :=
  quotientMap_mul F _ _ p q

theorem centralMap_surjective (F : Shape) (m : Nat) (hm0 : 0 < m)
    (hm : m ∣ F.m) : ∀ q, ∃ p, centralMap F m hm0 hm p = q :=
  quotientMap_surjective F _ _

theorem centralMap_kernel_central (F : Shape) (m : Nat) (hm0 : 0 < m)
    (hm : m ∣ F.m) {p : QC F} (hp : centralMap F m hm0 hm p = 1)
    (q : QC F) : p * q = q * p := by
  rw [centralMap_coordinates] at hp
  have hx : p.x.val = 0 := congrArg (fun r => r.x.val) hp
  have hy : p.y.val = 0 := congrArg (fun r => r.y.val) hp
  have hc : liftC p * liftC q = liftC q * liftC p := by
    apply H.ext <;> simp only [H.mul_i, H.mul_j, H.mul_k, liftC_i, liftC_j, liftC_k,
      hx, hy, Int.natCast_zero, Int.zero_mul, Int.mul_zero] <;> omega
  exact congrArg (reduceC F) hc

end Census.QC
