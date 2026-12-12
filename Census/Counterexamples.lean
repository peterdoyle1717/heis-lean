import Census.TwistIso

namespace Census.QC

open Heisenberg

/-- A swap-stable target whose maximal-period lifts cannot be swap-stable. -/
def coverObstruction : Shape :=
  { e11 := 12, e12 := 12, e22 := 24, m := 6, t1 := 3, t2 := 2
    pos11 := by decide
    pos22 := by decide
    posm := by decide
    e12_lt := by decide
    t1_lt := by decide
    t2_lt := by decide
    dvd11 := by decide
    dvd12 := by decide
    dvd22 := by decide }

theorem coverObstruction_isXB : IsXB coverObstruction := by
  apply (isXB_iff_rows _).mpr
  exact ⟨⟨1,0,by decide,by decide,by decide⟩,⟨2,-1,by decide,by decide,by decide⟩⟩

theorem no_stable_same_plane_lift (F : Shape)
    (h11 : F.e11 = 12) (h12 : F.e12 = 12) (h22 : F.e22 = 24)
    (hm : F.m = 12) (ht : (intToFinP 6 (F.t1 : Int)).val = 3) : ¬ IsXB F := by
  intro hXB
  obtain ⟨⟨a,b,hi,hj,hk⟩,_⟩ := (isXB_iff_rows F).mp hXB
  simp only [row1H,frameH,h11,h12,h22,hm] at hi hj hk
  have ha : a = 1 := by omega
  have hb : b = 0 := by rw [ha] at hj; omega
  rw [ha,hb,Int.one_mul,Int.zero_mul,Int.add_zero] at hk
  have hlt : F.t1 < 12 := by rw [← hm]; exact F.t1_lt
  have hmod : (F.t1 : Int) % 6 = 3 := by
    have he := congrArg (fun n : Nat => (n : Int)) ht
    change (((intToFinP 6 (F.t1 : Int)).val : Int)) = 3 at he
    rw [intToFinP_val_int] at he
    exact he
  obtain ⟨k,hk⟩ := hk
  omega

theorem no_stable_central_cover (F : Shape)
    (h11 : F.e11 = 12) (h12 : F.e12 = 12) (h22 : F.e22 = 24)
    (hm : F.m = 12) (hd : 6 ∣ F.m) (hXB : IsXB F) :
    centralQuotientTo F 6 (by decide) hd ≠ coverObstruction := by
  intro he
  have ht : (intToFinP 6 (F.t1 : Int)).val = 3 := congrArg Shape.t1 he
  exact no_stable_same_plane_lift F h11 h12 h22 hm ht hXB

theorem simultaneous_vector_negation (m x y t : Int) (hx : m ∣ x) (h : H) :
    rhombMem m x y t h ↔ rhombMem m (-x) (-y) (-t) h := by
  have he : rhombMem m x y (-t) (iotaH h) ↔ rhombMem m (-x) (-y) (-t) h := by
    have hh := basisMem_iota_iff m (⟨x,y,-(-t)⟩ : H) ⟨y,x,x*y+(-t)⟩ (iotaH h)
    simpa only [rhombMem,iotaH,iotaH_involutive,Int.neg_mul_neg,Int.neg_neg] using hh
  exact (rhomb_twist_flip m x y t hx h).trans he

theorem vector_negation_fixed_twist_counterexample :
    rhombMem 3 3 0 1 ⟨3,0,-1⟩ ∧ ¬ rhombMem 3 (-3) 0 1 ⟨3,0,-1⟩ := by
  constructor
  · exact basisMem_u _ _ _
  · rintro ⟨a,b,hi,hj,hk⟩
    change (3 : Int) = a*(-3)+b*0 at hi
    change (0 : Int) = a*0+b*(-3) at hj
    have ha : a = -1 := by omega
    have hb : b = 0 := by omega
    change (3 : Int) ∣ -1-(a*(-1)+b*((-3)*0+1)) at hk
    rw [ha,hb] at hk
    omega

end Census.QC
