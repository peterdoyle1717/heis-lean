import Census.PlaneIdentities
import Census.Covering

namespace Census.QC
open Heisenberg

theorem memN_center_iff (P : Shape) (k : Int) :
    memN P ⟨0,0,k⟩ ↔ (P.m : Int) ∣ k := by
  constructor
  · rintro ⟨A,B,hi,hj,hk⟩
    change 0=A*(P.e11 : Int) at hi
    have hA : A=0 := (Int.mul_eq_zero.mp hi.symm).resolve_right (ne11I P)
    change 0=A*(P.e12 : Int)+B*(P.e22 : Int) at hj
    rw [hA,Int.zero_mul,Int.zero_add] at hj
    have hB : B=0 := (Int.mul_eq_zero.mp hj.symm).resolve_right (ne22I P)
    simpa only [hA,hB,Int.zero_mul,Int.add_zero,Int.sub_zero] using hk
  · intro hk
    exact ⟨0,0,by simp,by simp,by simpa using hk⟩

private theorem map_inv (P R : Shape) (hN : ∀ h, memN P h → memN R h) (p : QC P) :
    quotientMap P R hN (invC p)=invC (quotientMap P R hN p) := by
  change quotientMap P R hN (reduceC P (liftC p)⁻¹)=invC (reduceC R (liftC p))
  rw [quotientMap_reduce,reduceC_inv]

private theorem mul_inv_eq_transport {P : Shape} {p q d : QC P}
    (he : q*invC p=d) : q=d*p := by
  have h := congrArg (fun x : QC P => x*p) he
  dsimp only at h
  rw [mul_assoc',invC_mul,mul_one'] at h
  exact h

/-- An explicitly proved two-point kernel gives the exact two-point fibers. -/
theorem quotientMap_two_point_fiber (P R : Shape)
    (hN : ∀ h, memN P h → memN R h) (d : QC P)
    (hK : ∀ x, quotientMap P R hN x=1 ↔ x=1 ∨ x=d) (p q : QC P) :
    quotientMap P R hN q=quotientMap P R hN p ↔ q=p ∨ q=d*p := by
  constructor
  · intro he
    have hx : quotientMap P R hN (q*invC p)=1 := by
      rw [quotientMap_mul,map_inv,he,mul_invC]
    rcases (hK _).mp hx with hx | hx
    · have h := mul_inv_eq_transport hx
      rw [one_mul'] at h
      exact Or.inl h
    · exact Or.inr (mul_inv_eq_transport hx)
  · rintro (rfl | rfl)
    · rfl
    · have hd := (hK d).mpr (Or.inr rfl)
      rw [quotientMap_mul,hd,one_mul']

/-- The existing left-translation graph automorphism is a free involution on each fiber. -/
theorem quotientMap_deck_action (P R : Shape)
    (hN : ∀ h, memN P h → memN R h) (hm : R.m=P.m) (d : QC P)
    (hd : d≠1) (hdd : d*d=1) (hmap : quotientMap P R hN d=1) :
    ∀ p, (leftMulAut d).toFun ((leftMulAut d).toFun p)=p ∧
      (leftMulAut d).toFun p≠p ∧
      quotientMap P R hN ((leftMulAut d).toFun p)=quotientMap P R hN p ∧ d*p=p*d := by
  intro p
  refine ⟨?_,?_,?_,quotientMap_kernel_central P R hN hm hmap p⟩
  ·
    change d*(d*p)=p
    rw [← mul_assoc',hdd,one_mul']
  · intro he
    change d*p=p at he
    have h := congrArg (fun x : QC P => x*invC p) he
    dsimp only at h
    rw [mul_assoc',mul_invC,mul_one'] at h
    exact hd h
  ·
    change quotientMap P R hN (d*p)=quotientMap P R hN p
    rw [quotientMap_mul,hmap,one_mul']

/-- Actual H cosets, rather than a cardinality assumption, identify the deck element. -/
theorem two_coset_deck (P R : Shape) (hN : ∀ h, memN P h → memN R h)
    (W : H) (hW : memN R W) (hnW : ¬ memN P W) (hWW : memN P (W*W))
    (hcos : ∀ h, memN R h ↔ memN P h ∨ memN P (h*W⁻¹)) :
    let d := reduceC P W
    d≠1 ∧ d*d=1 ∧ quotientMap P R hN d=1 ∧
      (∀ p q, quotientMap P R hN q=quotientMap P R hN p ↔ q=p ∨ q=d*p) := by
  dsimp only
  have hmap : quotientMap P R hN (reduceC P W)=1 := by
    rw [quotientMap_reduce]
    exact reduceC_eq_one_of_memN R hW
  have hK : ∀ p, quotientMap P R hN p=1 ↔ p=1 ∨ p=reduceC P W := by
    intro p
    constructor
    · intro hp
      have hh := (quotientMap_kernel_iff P R hN p).mp hp
      rcases (hcos _).mp hh with hh | hh
      · have he := reduceC_eq_one_of_memN P hh
        rw [reduceC_liftC] at he
        exact Or.inl he
      · have he := reduceC_eq_of_memN_diff P hh
        rw [reduceC_liftC] at he
        exact Or.inr he
    · rintro (rfl | rfl)
      · exact quotientMap_one P R hN
      · exact hmap
  refine ⟨fun hd => hnW (memN_of_reduceC_eq_one P hd),?_,hmap,?_⟩
  · rw [← reduceC_mul]
    exact reduceC_eq_one_of_memN P hWW
  · exact quotientMap_two_point_fiber P R hN _ hK

/-- A nonzero plane half-coset supplies an actual central deck involution and its fibers. -/
theorem half_plane_deck_exists (P R : Shape)
    (hN : ∀ h, memN P h → memN R h) (hm : R.m=P.m) (w : Int × Int)
    (hw : planeMem ((P.e11 : Int),P.e12) (0,P.e22) (2*w.1,2*w.2))
    (hnw : ¬ planeMem ((P.e11 : Int),P.e12) (0,P.e22) w)
    (hp : ∀ p : Int × Int, (∃ k, memN R ⟨p.1,p.2,k⟩) ↔
      halfExtension ((P.e11 : Int),P.e12) (0,P.e22) w p) :
    ∃ W : H, memN R W ∧ W.i=w.1 ∧ W.j=w.2 ∧
      let d := reduceC P W
      d≠1 ∧ d*d=1 ∧ quotientMap P R hN d=1 ∧
        (∀ p q, quotientMap P R hN q=quotientMap P R hN p ↔ q=p ∨ q=d*p) ∧
        (∀ p, (leftMulAut d).toFun ((leftMulAut d).toFun p)=p ∧
          (leftMulAut d).toFun p≠p ∧
          quotientMap P R hN ((leftMulAut d).toFun p)=quotientMap P R hN p ∧ d*p=p*d) := by
  let u : H := ⟨P.e11,P.e12,P.t1⟩
  let v : H := ⟨0,P.e22,P.t2⟩
  have hbase : ∀ h, basisMem P.m u v h ↔ memN P h := basisMem_hnf P
  have hz : ∀ k, memN R ⟨0,0,k⟩ ↔ (P.m : Int) ∣ k := by
    intro k
    rw [memN_center_iff,hm]
  have hinc : ∀ h, basisMem P.m u v h → memN R h := fun h hh => hN h ((hbase h).mp hh)
  obtain ⟨W,hW,hWi,hWj,hcos,_⟩ := extension_two_cosets_exists P.m u v (memN R)
    (fun hx hy => memN_mul hx hy) (fun hx => memN_inv hx) hz hinc w hnw hp
  have hnW : ¬ memN P W := by
    intro hh
    have hpW := (basisMem_projection P.m u v (W.i,W.j)).mp ⟨W.k,(hbase W).mpr hh⟩
    have he : (W.i,W.j)=w := Prod.ext hWi hWj
    exact hnw (he ▸ hpW)
  have hwW : planeMem (u.i,u.j) (v.i,v.j) (2*W.i,2*W.j) := by
    rw [hWi,hWj]; exact hw
  have hWW : memN P (W*W) := (hbase _).mp
    (extension_square P.m u v (memN R) (fun hx hy => memN_mul hx hy)
      (fun hx => memN_inv hx) hz hinc hW hwW)
  have hcos' : ∀ h, memN R h ↔ memN P h ∨ memN P (h*W⁻¹) := by
    intro h
    exact (hcos h).trans (or_congr (hbase h) (hbase (h*W⁻¹)))
  obtain ⟨hd,hdd,hmap,hfib⟩ := two_coset_deck P R hN W hW hnW hWW hcos'
  exact ⟨W,hW,hWi,hWj,hd,hdd,hmap,hfib,quotientMap_deck_action P R hN hm _ hd hdd hmap⟩

def funnelDeckXB : QC funnelX := ⟨0,12,1⟩
def funnelDeckBB : QC funnelB := ⟨0,6,2⟩
def funnelDeckBX : QC funnelBouwer := ⟨0,3,1⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem funnel_XB_kernel_pair (p : QC funnelX) :
    funnelXB p=1 ↔ p=1 ∨ p=funnelDeckXB := by
  have hc : (allQC funnelX).all (fun p => decide (funnelXB p=1 ↔ p=1 ∨ p=funnelDeckXB))=true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) p (mem_allQC _ p))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem funnel_BB_kernel_pair (p : QC funnelB) :
    funnelBB p=1 ↔ p=1 ∨ p=funnelDeckBB := by
  have hc : (allQC funnelB).all (fun p => decide (funnelBB p=1 ↔ p=1 ∨ p=funnelDeckBB))=true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) p (mem_allQC _ p))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem funnel_BX_kernel_pair (p : QC funnelBouwer) :
    funnelBX p=1 ↔ p=1 ∨ p=funnelDeckBX := by
  have hc : (allQC funnelBouwer).all (fun p => decide (funnelBX p=1 ↔ p=1 ∨ p=funnelDeckBX))=true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) p (mem_allQC _ p))

theorem funnel_deck_fibers :
    (∀ p q, funnelXB q=funnelXB p ↔ q=p ∨ q=funnelDeckXB*p) ∧
    (∀ p q, funnelBB q=funnelBB p ↔ q=p ∨ q=funnelDeckBB*p) ∧
    (∀ p q, funnelBX q=funnelBX p ↔ q=p ∨ q=funnelDeckBX*p) := by
  exact ⟨quotientMap_two_point_fiber _ _ funnel_XB_inclusion _ funnel_XB_kernel_pair,
    quotientMap_two_point_fiber _ _ funnel_BB_inclusion _ funnel_BB_kernel_pair,
    quotientMap_two_point_fiber _ _ funnel_BX_inclusion _ funnel_BX_kernel_pair⟩

theorem funnel_deck_actions :
    (∀ p, funnelDeckXB*(funnelDeckXB*p)=p ∧ funnelDeckXB*p≠p ∧
      funnelXB (funnelDeckXB*p)=funnelXB p ∧ funnelDeckXB*p=p*funnelDeckXB) ∧
    (∀ p, funnelDeckBB*(funnelDeckBB*p)=p ∧ funnelDeckBB*p≠p ∧
      funnelBB (funnelDeckBB*p)=funnelBB p ∧ funnelDeckBB*p=p*funnelDeckBB) ∧
    (∀ p, funnelDeckBX*(funnelDeckBX*p)=p ∧ funnelDeckBX*p≠p ∧
      funnelBX (funnelDeckBX*p)=funnelBX p ∧ funnelDeckBX*p=p*funnelDeckBX) := by
  exact ⟨quotientMap_deck_action _ _ funnel_XB_inclusion rfl _ (by decide) (by decide) (by decide),
    quotientMap_deck_action _ _ funnel_BB_inclusion rfl _ (by decide) (by decide) (by decide),
    quotientMap_deck_action _ _ funnel_BX_inclusion rfl _ (by decide) (by decide) (by decide)⟩

end Census.QC
