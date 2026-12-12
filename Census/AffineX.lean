import Census.Chirality

namespace Census.QC
open Heisenberg

/-- A central shear of the integer Heisenberg group. -/
def shearH (l μ : Int) (h : H) : H := ⟨h.i,h.j,h.k+l*h.i+μ*h.j⟩

theorem shearH_mul (l μ : Int) (h g : H) :
    shearH l μ (h*g)=shearH l μ h * shearH l μ g := by
  apply H.ext <;> simp only [shearH,H.mul_i,H.mul_j,H.mul_k,Int.mul_add] <;> omega

theorem shearH_inverse (l μ : Int) (h : H) :
    shearH (-l) (-μ) (shearH l μ h)=h := by
  apply H.ext <;> simp only [shearH,Int.neg_mul] <;> omega

private theorem basis_shift (m : Int) (u v h g : H)
    (hi : h.i=g.i) (hj : h.j=g.j) (hk : m ∣ h.k-g.k) :
    basisMem m u v h ↔ basisMem m u v g := by
  constructor
  · rintro ⟨A,B,ha,hb,ht⟩
    refine ⟨A,B,hi ▸ ha,hj ▸ hb,?_⟩
    have hd := Int.dvd_sub ht hk
    have he : (h.k-(A*u.k+B*v.k))-(h.k-g.k)=g.k-(A*u.k+B*v.k) := by omega
    rwa [he] at hd
  · rintro ⟨A,B,ha,hb,ht⟩
    refine ⟨A,B,hi.symm ▸ ha,hj.symm ▸ hb,?_⟩
    have hd := Int.dvd_add ht hk
    have he : (g.k-(A*u.k+B*v.k))+(h.k-g.k)=h.k-(A*u.k+B*v.k) := by omega
    rwa [he] at hd

/-- Shears preserve a lattice setwise when its plane coordinates are period multiples. -/
theorem basisMem_shear_iff (m : Int) (u v : H)
    (hui : m ∣ u.i) (hvi : m ∣ v.i) (huj : m ∣ u.j) (hvj : m ∣ v.j)
    (l μ : Int) (h : H) : basisMem m u v (shearH l μ h) ↔ basisMem m u v h := by
  have hf : ∀ l μ h, basisMem m u v h → basisMem m u v (shearH l μ h) := by
    intro l μ h hh
    have hi := basisMem_plane hui hvi hh
    obtain ⟨A,B,ha,hb,ht⟩ := hh
    have hj : m ∣ h.j := by
      rw [hb]; exact Int.dvd_add (dvd_mul_left' huj A) (dvd_mul_left' hvj B)
    have hc := Int.dvd_add (dvd_mul_left' hi l) (dvd_mul_left' hj μ)
    have hk : m ∣ (shearH l μ h).k-h.k := by
      change m ∣ (h.k+l*h.i+μ*h.j)-h.k
      have he : (h.k+l*h.i+μ*h.j)-h.k=l*h.i+μ*h.j := by omega
      rwa [he]
    exact (basis_shift m u v (shearH l μ h) h rfl rfl hk).mpr ⟨A,B,ha,hb,ht⟩
  refine ⟨?_,hf l μ h⟩
  intro hh
  simpa only [shearH_inverse] using hf (-l) (-μ) (shearH l μ h) hh

theorem rhombMem_shear_iff (m x y i l μ : Int) (hx : m ∣ x) (hy : m ∣ y) (h : H) :
    rhombMem m x y i (shearH l μ h) ↔ rhombMem m x y i h :=
  basisMem_shear_iff m _ _ hx hy hy hx l μ h

private theorem rhomb_offset (m x y i : Int) (hx : m ∣ x) (hy : m ∣ y)
    (hp : 0 < x+y) (hn : 0 < x-y) {h g : H}
    (hh : rhombMem m x y i h) (hg : rhombMem m x y i g)
    (hi : h.i=g.i) (hj : h.j=g.j) : m ∣ h.k-g.k :=
  same_center_offset m (rhombMem m x y i) (basisMem_mul hx hy) (basisMem_inv hx hy)
    (fun k => (rhombMem_center m x y i k hp hn).mp) hh hg hi hj

theorem rhomb_first_fiber (m x y i k : Int) (hx : m ∣ x) (hy : m ∣ y)
    (hp : 0 < x+y) (hn : 0 < x-y) :
    rhombMem m x y i ⟨x,y,k⟩ ↔ m ∣ k+i := by
  constructor
  · intro hh
    have hd := rhomb_offset m x y i hx hy hp hn hh (basisMem_u _ _ _) rfl rfl
    have he : k-(-i)=k+i := by omega
    exact he ▸ hd
  · intro hk
    exact ⟨1,0,by simp,by simp,by simpa using hk⟩

theorem rhomb_twist_congr (m x y i j : Int) (hij : m ∣ i-j) (h : H) :
    rhombMem m x y i h ↔ rhombMem m x y j h := by
  have hf : ∀ i j, m ∣ i-j → ∀ h, rhombMem m x y i h → rhombMem m x y j h := by
    intro i j hd
    apply basisMem_mono (Int.dvd_refl m)
    · refine ⟨1,0,by simp,by simp,?_⟩
      change m ∣ -i-(1*(-j)+0*(x*y+j))
      have he : -i-(1*(-j)+0*(x*y+j))=-(i-j) := by omega
      rw [he]; exact Int.dvd_neg.mpr hd
    · refine ⟨0,1,by simp,by simp,?_⟩
      change m ∣ (x*y+i)-(0*(-j)+1*(x*y+j))
      have he : (x*y+i)-(0*(-j)+1*(x*y+j))=i-j := by omega
      rwa [he]
  exact ⟨hf i j hij h,hf j i (by simpa only [Int.neg_sub] using Int.dvd_neg.mpr hij) h⟩

private theorem rhomb_plane_sums (m x y i : Int) {h : H} (hh : rhombMem m x y i h) :
    (x+y) ∣ h.i+h.j ∧ (x-y) ∣ h.i-h.j := by
  obtain ⟨A,B,hi,hj,_⟩ := hh
  change h.i=A*x+B*y at hi
  change h.j=A*y+B*x at hj
  constructor
  · refine ⟨A+B,?_⟩
    rw [Int.mul_comm (x+y) (A+B),Int.add_mul,Int.mul_add,Int.mul_add]
    omega
  · refine ⟨A-B,?_⟩
    rw [Int.mul_comm (x-y) (A-B),Int.sub_mul,Int.mul_sub,Int.mul_sub]
    omega

private theorem outside_y_zero (m x y i j : Int) (hp : 0 < x+y) (hn : 0 < x-y)
    (σ : SignedPerm) (hσ : σ=.negI ∨ σ=.negJ ∨ σ=.swapNegI ∨ σ=.swapNegJ)
    (hh : rhombMem m x y j (frameH σ ⟨x,y,-i⟩)) : y=0 := by
  have hs := rhomb_plane_sums m x y j hh
  have hd : (x+y) ∣ x-y ∧ (x-y) ∣ x+y := by
    rcases hσ with rfl | rfl | rfl | rfl
    · change (x+y) ∣ -x+y ∧ (x-y) ∣ -x-y at hs
      have h1 : -x+y=-(x-y) := by omega
      have h2 : -x-y=-(x+y) := by omega
      rw [h1,h2] at hs
      exact ⟨Int.dvd_neg.mp hs.1,Int.dvd_neg.mp hs.2⟩
    · simpa only [frameH,Int.sub_eq_add_neg,Int.neg_neg] using hs
    · change (x+y) ∣ -y+x ∧ (x-y) ∣ -y-x at hs
      have h1 : -y+x=x-y := by omega
      have h2 : -y-x=-(x+y) := by omega
      rw [h1,h2] at hs
      exact ⟨hs.1,Int.dvd_neg.mp hs.2⟩
    · change (x+y) ∣ y+(-x) ∧ (x-y) ∣ y-(-x) at hs
      have h1 : y+(-x)=-(x-y) := by omega
      have h2 : y-(-x)=x+y := by omega
      rw [h1,h2] at hs
      exact ⟨Int.dvd_neg.mp hs.1,hs.2⟩
  have he := Int.dvd_antisymm (by omega : 0 ≤ x+y) (by omega : 0 ≤ x-y) hd.1 hd.2
  omega

/-- Even forward membership of the first raw row forces the two twist residues. -/
theorem rhomb_frame_twist_necessary (m x y i j : Int) (hx : m ∣ x) (hy : m ∣ y)
    (hp : 0 < x+y) (hn : 0 < x-y) (σ : SignedPerm)
    (hh : rhombMem m x y j (frameH σ ⟨x,y,-i⟩)) :
    m ∣ i-j ∨ m ∣ i+j := by
  have hu : rhombMem m x y j ⟨x,y,-j⟩ := basisMem_u _ _ _
  have hv : rhombMem m x y j ⟨y,x,x*y+j⟩ := basisMem_v _ _ _
  have hiu := basisMem_inv hx hy hu
  have hiv := basisMem_inv hx hy hv
  have hxy := dvd_mul_right' hx y
  cases σ with
  | id =>
    have hd := rhomb_offset m x y j hx hy hp hn hh hu rfl rfl
    change m ∣ -i-(-j) at hd
    have he : -i-(-j)=-(i-j) := by omega
    rw [he] at hd; exact Or.inl (Int.dvd_neg.mp hd)
  | swap =>
    have hd := rhomb_offset m x y j hx hy hp hn hh hv rfl rfl
    change m ∣ (x*y-(-i))-(x*y+j) at hd
    have he : (x*y-(-i))-(x*y+j)=i-j := by omega
    exact Or.inl (he ▸ hd)
  | negBoth =>
    have hd := rhomb_offset m x y j hx hy hp hn hh hiu rfl rfl
    change m ∣ -i-(-(-j)+x*y) at hd
    have he : (-i-(-(-j)+x*y))+x*y=-(i+j) := by omega
    exact Or.inr (Int.dvd_neg.mp (he ▸ Int.dvd_add hd hxy))
  | swapNegBoth =>
    have hd := rhomb_offset m x y j hx hy hp hn hh hiv rfl rfl
    change m ∣ (x*y-(-i))-(-(x*y+j)+y*x) at hd
    rw [Int.mul_comm y x] at hd
    have he : ((x*y-(-i))-(-(x*y+j)+x*y))-x*y=i+j := by omega
    exact Or.inr (he ▸ Int.dvd_sub hd hxy)
  | negI =>
    have hy0 := outside_y_zero m x y i j hp hn .negI (Or.inl rfl) hh
    subst y
    have hd := rhomb_offset m x 0 j hx hy hp hn hh hiu rfl rfl
    change m ∣ -(-i)-(-(-j)+x*0) at hd
    have he : -(-i)-(-(-j)+x*0)=i-j := by omega
    exact Or.inl (he ▸ hd)
  | negJ =>
    have hy0 := outside_y_zero m x y i j hp hn .negJ (Or.inr (Or.inl rfl)) hh
    subst y
    have hd := rhomb_offset m x 0 j hx hy hp hn hh hu rfl rfl
    change m ∣ -(-i)-(-j) at hd
    have he : -(-i)-(-j)=i+j := by omega
    exact Or.inr (he ▸ hd)
  | swapNegI =>
    have hy0 := outside_y_zero m x y i j hp hn .swapNegI (Or.inr (Or.inr (Or.inl rfl))) hh
    subst y
    have hd := rhomb_offset m x 0 j hx hy hp hn hh hv rfl rfl
    change m ∣ (-i-x*0)-(x*0+j) at hd
    have he : (-i-x*0)-(x*0+j)=-(i+j) := by omega
    exact Or.inr (Int.dvd_neg.mp (he ▸ hd))
  | swapNegJ =>
    have hy0 := outside_y_zero m x y i j hp hn .swapNegJ (Or.inr (Or.inr (Or.inr rfl))) hh
    subst y
    have hd := rhomb_offset m x 0 j hx hy hp hn hh hiv rfl rfl
    change m ∣ (-i-x*0)-(-(x*0+j)+0*x) at hd
    have he : (-i-x*0)-(-(x*0+j)+0*x)=-(i-j) := by omega
    exact Or.inl (Int.dvd_neg.mp (he ▸ hd))

/-- The affine lattice identifications of a signed rhombic family are exactly ±twist. -/
theorem rhomb_affine_twists_iff (m x y i j : Int) (hx : m ∣ x) (hy : m ∣ y)
    (hp : 0 < x+y) (hn : 0 < x-y) :
    (∃ σ : SignedPerm, ∃ l μ : Int, ∀ h,
      rhombMem m x y i h ↔ rhombMem m x y j (shearH l μ (frameH σ h))) ↔
      (m ∣ i-j ∨ m ∣ i+j) := by
  constructor
  · rintro ⟨σ,l,μ,he⟩
    have hh := (he ⟨x,y,-i⟩).mp (basisMem_u _ _ _)
    exact rhomb_frame_twist_necessary m x y i j hx hy hp hn σ
      ((rhombMem_shear_iff m x y j l μ hx hy _).mp hh)
  · rintro (hd | hd)
    · refine ⟨.id,0,0,?_⟩
      intro h
      simpa only [shearH,frameH,Int.zero_mul,Int.add_zero] using rhomb_twist_congr m x y i j hd h
    · refine ⟨.negBoth,0,0,?_⟩
      intro h
      have hij : m ∣ (-i)-j := by
        have he : (-i)-j=-(i+j) := by omega
        rw [he]; exact Int.dvd_neg.mpr hd
      have he := (rhomb_twist_flip m x y i hx h).trans
        (rhomb_twist_congr m x y (-i) j hij (iotaH h))
      simpa only [shearH,frameH,iotaH,Int.zero_mul,Int.add_zero] using he

end Census.QC
