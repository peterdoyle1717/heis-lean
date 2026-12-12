import Census.AffineX

namespace Census.QC
open Heisenberg

theorem rectMem_shear_iff (m a b τ i l μ : Int) (ha : m ∣ a) (hb : m ∣ b) (h : H) :
    rectMem m a b τ i (shearH l μ h) ↔ rectMem m a b τ i h :=
  basisMem_shear_iff m _ _ ha hb ha (Int.dvd_neg.mpr hb) l μ h

theorem rect_twists_congr (m a b τ τ' i j : Int)
    (hτ : m ∣ τ-τ') (hi : m ∣ i-j) (h : H) :
    rectMem m a b τ i h ↔ rectMem m a b τ' j h := by
  have hf : ∀ τ τ' i j, m ∣ τ-τ' → m ∣ i-j → ∀ h,
      rectMem m a b τ i h → rectMem m a b τ' j h := by
    intro τ τ' i j hτ hi
    apply basisMem_mono (Int.dvd_refl m)
    · exact ⟨1,0,by simp,by simp,by simpa using hτ⟩
    · exact ⟨0,1,by simp,by simp,by simpa using hi⟩
  exact ⟨hf τ τ' i j hτ hi h,
    hf τ' τ j i (by simpa only [Int.neg_sub] using Int.dvd_neg.mpr hτ)
      (by simpa only [Int.neg_sub] using Int.dvd_neg.mpr hi) h⟩

private theorem rect_offset (m a b τ i : Int) (ha : m ∣ a) (hb : m ∣ b)
    (hpa : 0 < a) (hpb : 0 < b) {h g : H}
    (hh : rectMem m a b τ i h) (hg : rectMem m a b τ i g)
    (hi : h.i=g.i) (hj : h.j=g.j) : m ∣ h.k-g.k :=
  same_center_offset m (rectMem m a b τ i) (basisMem_mul ha hb) (basisMem_inv ha hb)
    (fun k => (rectMem_center m a b τ i k hpa hpb).mp) hh hg hi hj

private theorem rect_diagonal_div (m a b τ i : Int) (hb : 0 < b) {h : H}
    (hh : rectMem m a b τ i h) (hd : h.i=h.j) : a ∣ h.i := by
  obtain ⟨A,B,hi,hj,_⟩ := hh
  change h.i=A*a+B*b at hi
  change h.j=A*a+B*(-b) at hj
  rw [Int.mul_neg] at hj
  have he : B*b=0 := by omega
  have hB : B=0 := (Int.mul_eq_zero.mp he).resolve_right (by omega)
  refine ⟨A,?_⟩
  rw [hB,Int.zero_mul,Int.add_zero,Int.mul_comm] at hi
  exact hi

private theorem rect_antidiagonal_div (m a b τ i : Int) (ha : 0 < a) {h : H}
    (hh : rectMem m a b τ i h) (hd : h.i= -h.j) : b ∣ h.i := by
  obtain ⟨A,B,hi,hj,_⟩ := hh
  change h.i=A*a+B*b at hi
  change h.j=A*a+B*(-b) at hj
  rw [Int.mul_neg] at hj
  have he : A*a=0 := by omega
  have hA : A=0 := (Int.mul_eq_zero.mp he).resolve_right (by omega)
  refine ⟨B,?_⟩
  rw [hA,Int.zero_mul,Int.zero_add,Int.mul_comm] at hi
  exact hi

private theorem outside_square (m a b τ i j : Int) (ha : 0 < a) (hb : 0 < b)
    (σ : SignedPerm) (hσ : σ=.negI ∨ σ=.negJ ∨ σ=.swapNegI ∨ σ=.swapNegJ)
    (hu : rectMem m a b τ j (frameH σ ⟨a,a,τ⟩))
    (hv : rectMem m a b τ j (frameH σ ⟨b,-b,i⟩)) : a=b := by
  have hd : b ∣ a ∧ a ∣ b := by
    rcases hσ with rfl | rfl | rfl | rfl
    · have h1 := rect_antidiagonal_div m a b τ j ha hu (by change -a= -a; rfl)
      have h2 := rect_diagonal_div m a b τ j hb hv (by rfl)
      exact ⟨Int.dvd_neg.mp h1,Int.dvd_neg.mp h2⟩
    · have h1 := rect_antidiagonal_div m a b τ j ha hu (by change a= -(-a); omega)
      have h2 := rect_diagonal_div m a b τ j hb hv (by change b= -(-b); omega)
      exact ⟨h1,h2⟩
    · have h1 := rect_antidiagonal_div m a b τ j ha hu (by rfl)
      have h2 := rect_diagonal_div m a b τ j hb hv (by change -(-b)=b; omega)
      exact ⟨Int.dvd_neg.mp h1,by simpa only [frameH,Int.neg_neg] using h2⟩
    · have h1 := rect_antidiagonal_div m a b τ j ha hu (by change a= -(-a); omega)
      have h2 := rect_diagonal_div m a b τ j hb hv (by rfl)
      exact ⟨h1,Int.dvd_neg.mp h2⟩
  exact Int.dvd_antisymm (by omega) (by omega) hd.2 hd.1

/-- Forward membership of both rectangular rows forces the two twist residues. -/
theorem rect_frame_twist_necessary (m a b τ i j : Int) (ha : m ∣ a) (hb : m ∣ b)
    (hpa : 0 < a) (hpb : 0 < b) (σ : SignedPerm)
    (hu : rectMem m a b τ j (frameH σ ⟨a,a,τ⟩))
    (hv : rectMem m a b τ j (frameH σ ⟨b,-b,i⟩)) :
    m ∣ i-j ∨ m ∣ i+j := by
  have hU : rectMem m a b τ j ⟨a,a,τ⟩ := basisMem_u _ _ _
  have hV : rectMem m a b τ j ⟨b,-b,j⟩ := basisMem_v _ _ _
  have hIU := basisMem_inv ha hb hU
  have hIV := basisMem_inv ha hb hV
  have haa := dvd_mul_right' ha a
  have hbb := dvd_mul_right' hb b
  cases σ with
  | id =>
    have hd := rect_offset m a b τ j ha hb hpa hpb hv hV rfl rfl
    exact Or.inl hd
  | swap =>
    have hd := rect_offset m a b τ j ha hb hpa hpb hv hIV rfl (by change b= -(-b); omega)
    change m ∣ (b*(-b)-i)-(-j+b*(-b)) at hd
    have he : (b*(-b)-i)-(-j+b*(-b))=-(i-j) := by omega
    exact Or.inl (Int.dvd_neg.mp (he ▸ hd))
  | negBoth =>
    have hd := rect_offset m a b τ j ha hb hpa hpb hv hIV rfl rfl
    change m ∣ i-(-j+b*(-b)) at hd
    rw [Int.mul_neg] at hd
    have he : (i-(-j+ -(b*b)))-b*b=i+j := by omega
    exact Or.inr (he ▸ Int.dvd_sub hd hbb)
  | swapNegBoth =>
    have hd := rect_offset m a b τ j ha hb hpa hpb hv hV (by change -(-b)=b; omega) rfl
    change m ∣ (b*(-b)-i)-j at hd
    rw [Int.mul_neg] at hd
    have he : ((-(b*b)-i)-j)+b*b=-(i+j) := by omega
    exact Or.inr (Int.dvd_neg.mp (he ▸ Int.dvd_add hd hbb))
  | negI =>
    have hab := outside_square m a b τ i j hpa hpb .negI (Or.inl rfl) hu hv
    subst b
    have h1 := rect_offset m a a τ j ha hb hpa hpb hu hIV rfl (by change a= -(-a); omega)
    have h2 := rect_offset m a a τ j ha hb hpa hpb hv hIU rfl rfl
    change m ∣ -τ-(-j+a*(-a)) at h1
    change m ∣ -i-(-τ+a*a) at h2
    rw [Int.mul_neg] at h1
    have he : (-τ-(-j+ -(a*a)))+(-i-(-τ+a*a))=-(i-j) := by omega
    exact Or.inl (Int.dvd_neg.mp (he ▸ Int.dvd_add h1 h2))
  | negJ =>
    have hab := outside_square m a b τ i j hpa hpb .negJ (Or.inr (Or.inl rfl)) hu hv
    subst b
    have h1 := rect_offset m a a τ j ha hb hpa hpb hu hV rfl rfl
    have h2 := rect_offset m a a τ j ha hb hpa hpb hv hU rfl (by change -(-a)=a; omega)
    change m ∣ -τ-j at h1
    change m ∣ -i-τ at h2
    have he : (-τ-j)-(-i-τ)=i-j := by omega
    exact Or.inl (he ▸ Int.dvd_sub h1 h2)
  | swapNegI =>
    have hab := outside_square m a b τ i j hpa hpb .swapNegI (Or.inr (Or.inr (Or.inl rfl))) hu hv
    subst b
    have h1 := rect_offset m a a τ j ha hb hpa hpb hu hIV rfl (by change a= -(-a); omega)
    have h2 := rect_offset m a a τ j ha hb hpa hpb hv hU (by change -(-a)=a; omega) rfl
    change m ∣ (τ-a*a)-(-j+a*(-a)) at h1
    change m ∣ (i-a*(-a))-τ at h2
    rw [Int.mul_neg] at h1 h2
    have he : ((τ-a*a)-(-j+ -(a*a)))+((i- -(a*a))-τ)-a*a=i+j := by omega
    exact Or.inr (he ▸ Int.dvd_sub (Int.dvd_add h1 h2) haa)
  | swapNegJ =>
    have hab := outside_square m a b τ i j hpa hpb .swapNegJ (Or.inr (Or.inr (Or.inr rfl))) hu hv
    subst b
    have h1 := rect_offset m a a τ j ha hb hpa hpb hu hV rfl rfl
    have h2 := rect_offset m a a τ j ha hb hpa hpb hv hIU rfl rfl
    change m ∣ (τ-a*a)-j at h1
    change m ∣ (i-a*(-a))-(-τ+a*a) at h2
    rw [Int.mul_neg] at h2
    have he : ((i- -(a*a))-(-τ+a*a))-((τ-a*a)-j)-a*a=i+j := by omega
    exact Or.inr (he ▸ Int.dvd_sub (Int.dvd_sub h2 h1) haa)

/-- At a fixed B branch, affine lattice identifications give exactly ±twist. -/
theorem rect_affine_twists_iff (m a b τ i j : Int) (ha : m ∣ a) (hb : m ∣ b)
    (hpa : 0 < a) (hpb : 0 < b) (hτ : m ∣ 2*τ) :
    (∃ σ : SignedPerm, ∃ l μ : Int, ∀ h,
      rectMem m a b τ i h ↔ rectMem m a b τ j (shearH l μ (frameH σ h))) ↔
      (m ∣ i-j ∨ m ∣ i+j) := by
  constructor
  · rintro ⟨σ,l,μ,he⟩
    have hU := (he ⟨a,a,τ⟩).mp (basisMem_u _ _ _)
    have hV := (he ⟨b,-b,i⟩).mp (basisMem_v _ _ _)
    exact rect_frame_twist_necessary m a b τ i j ha hb hpa hpb σ
      ((rectMem_shear_iff m a b τ j l μ ha hb _).mp hU)
      ((rectMem_shear_iff m a b τ j l μ ha hb _).mp hV)
  · rintro (hd | hd)
    · refine ⟨.id,0,0,?_⟩
      intro h
      simpa only [shearH,frameH,Int.zero_mul,Int.add_zero] using
        rect_twists_congr m a b τ τ i j (by simp) hd h
    · refine ⟨.negBoth,0,0,?_⟩
      intro h
      have hτ' : m ∣ (-τ)-τ := by
        have he : (-τ)-τ= -(2*τ) := by omega
        rw [he]; exact Int.dvd_neg.mpr hτ
      have hij : m ∣ (-i)-j := by
        have he : (-i)-j= -(i+j) := by omega
        rw [he]; exact Int.dvd_neg.mpr hd
      have he := (rect_twist_flip m a b τ i h).trans
        (rect_twists_congr m a b (-τ) τ (-i) j hτ' hij (iotaH h))
      simpa only [shearH,frameH,iotaH,Int.zero_mul,Int.add_zero] using he

end Census.QC
