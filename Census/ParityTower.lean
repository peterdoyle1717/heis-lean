import Census.Deck

namespace Census.QC
open Heisenberg

/-- Finite radius-halving paths; the second radius is halved only after the first is odd. -/
inductive BParityPath (c : Nat) : Nat → Nat → Int → Nat → Nat → Int → Nat → Prop where
  | done (r s : Nat) (i : Int) (hr : r%2=1) (hs : s%2=1) :
      BParityPath c r s i r s i 0
  | halveA {a b r s n : Nat} {i j : Int} (tail : BParityPath c a b i r s j n) :
      BParityPath c (2*a) b i r s j (n+1)
  | halveB {a b r s n : Nat} {i k j : Int} (ha : a%2=1)
      (hik : (c : Int) ∣ i-2*k) (tail : BParityPath c a b k r s j n) :
      BParityPath c a (2*b) i r s j (n+1)

theorem bParityPath_inclusion {c a b r s n : Nat} {i j : Int}
    (path : BParityPath c a b i r s j n) :
    ∀ h, rectMem c ((c : Int)*a) ((c : Int)*b) 0 i h →
      rectMem c ((c : Int)*r) ((c : Int)*s) 0 j h := by
  induction path with
  | done => exact fun _ hh => hh
  | @halveA a b r s n i j tail ih =>
    intro h hh
    apply ih h
    have he : (c : Int)*(2*a : Nat)=2*((c : Int)*a) := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [he] at hh
    exact rect_halve_a c ((c : Int)*a) ((c : Int)*b) 0 0 i (by simp) h hh
  | @halveB a b r s n i k j ha hik tail ih =>
    intro h hh
    apply ih h
    have he : (c : Int)*(2*b : Nat)=2*((c : Int)*b) := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [he] at hh
    exact rect_halve_b c ((c : Int)*a) ((c : Int)*b) 0 i k hik h hh

theorem bParityPath_geometry {c a b r s n : Nat} {i j : Int}
    (path : BParityPath c a b i r s j n) :
    r%2=1 ∧ s%2=1 ∧ ∃ u v : Nat, a=2^u*r ∧ b=2^v*s ∧ n=u+v := by
  induction path with
  | done r s i hr hs => exact ⟨hr,hs,0,0,by simp,by simp,by simp⟩
  | @halveA a b r s n i j tail ih =>
    obtain ⟨hr,hs,u,v,ha,hb,hn⟩ := ih
    refine ⟨hr,hs,u+1,v,?_,hb,by omega⟩
    rw [ha,Nat.pow_succ]; ac_rfl
  | @halveB a b r s n i k j ha hik tail ih =>
    obtain ⟨hr,hs,u,v,ha,hb,hn⟩ := ih
    refine ⟨hr,hs,u,v+1,ha,?_,by omega⟩
    rw [hb,Nat.pow_succ]; ac_rfl

private theorem two_power_odd_unique (u v r s : Nat) (hr : r%2=1) (hs : s%2=1)
    (he : 2^u*r=2^v*s) : u=v ∧ r=s := by
  induction u generalizing v with
  | zero =>
    cases v with
    | zero => simpa using he
    | succ v =>
      have h := congrArg (fun n : Nat => n%2) he
      simp [Nat.pow_succ,Nat.mul_mod,hr] at h
  | succ u ih =>
    cases v with
    | zero =>
      have h := congrArg (fun n : Nat => n%2) he
      simp [Nat.pow_succ,Nat.mul_mod,hs] at h
    | succ v =>
      have h : 2*(2^u*r)=2*(2^v*s) := by
        simpa only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using he
      obtain ⟨huv,hrs⟩ := ih v (by omega)
      exact ⟨by omega,hrs⟩

theorem bParityPath_count {c r s r0 s0 n u v : Nat} {i j : Int}
    (hr : r%2=1) (hs : s%2=1)
    (path : BParityPath c (2^u*r) (2^v*s) i r0 s0 j n) :
    r0=r ∧ s0=s ∧ n=u+v := by
  obtain ⟨hr0,hs0,U,V,hU,hV,hn⟩ := bParityPath_geometry path
  obtain ⟨hu,heR⟩ := two_power_odd_unique u U r r0 hr hr0 hU
  obtain ⟨hv,heS⟩ := two_power_odd_unique v V s s0 hs hs0 hV
  exact ⟨heR.symm,heS.symm,by omega⟩

theorem bParityPath_exists (c : Nat) (hc : 0 < c) (ho : c%2=1)
    (u v r s : Nat) (hr : r%2=1) (hs : s%2=1) (i : Int) :
    ∃ j : Int, BParityPath c (2^u*r) (2^v*s) i r s j (u+v) := by
  induction u generalizing i with
  | zero =>
    induction v generalizing i with
    | zero => exact ⟨i,by simpa using BParityPath.done (c:=c) r s i hr hs⟩
    | succ v ih =>
      obtain ⟨k,hk,_⟩ := odd_half_twist c hc ho i
      obtain ⟨j,hj⟩ := ih (k.val : Int)
      have hik : (c : Int) ∣ i-2*(k.val : Int) := by
        have h := Int.dvd_neg.mpr hk
        simpa only [Int.neg_sub] using h
      refine ⟨j,?_⟩
      have h := BParityPath.halveB (by simpa using hr) hik hj
      simpa only [Nat.pow_zero,Nat.one_mul,Nat.zero_add,Nat.pow_succ,
        Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  | succ u ih =>
    obtain ⟨j,hj⟩ := ih i
    refine ⟨j,?_⟩
    have h := BParityPath.halveA hj
    simpa only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
      Nat.succ_add,Nat.add_succ] using h

/-- Odd determinant parity rules out a new integral half-coset, including signed coordinates. -/
theorem signed_x_half_floor (x y : Int) (ho : (x+y)%2=1) (w : Int × Int)
    (hw : planeMem (x,y) (y,x) (2*w.1,2*w.2)) : planeMem (x,y) (y,x) w := by
  obtain ⟨A,B,h1,h2⟩ := hw
  change 2*w.1=A*x+B*y at h1
  change 2*w.2=A*y+B*x at h2
  have hm1 := congrArg (fun z : Int => z%2) h1
  have hm2 := congrArg (fun z : Int => z%2) h2
  dsimp only at hm1 hm2
  rw [Int.add_emod,Int.mul_emod A,Int.mul_emod B] at hm1 hm2
  have hAB : A%2=0 ∧ B%2=0 := by
    have heA : A%2=0 ∨ A%2=1 := by omega
    have heB : B%2=0 ∨ B%2=1 := by omega
    have heX : x%2=0 ∨ x%2=1 := by omega
    have heY : y%2=0 ∨ y%2=1 := by omega
    rcases heA with hA | hA <;> rcases heB with hB | hB <;>
      rcases heX with hX | hX <;> rcases heY with hY | hY <;>
      simp only [hA,hB,hX,hY] at hm1 hm2 <;> omega
  have hA : A=2*(A/2) := by omega
  have hB : B=2*(B/2) := by omega
  refine ⟨A/2,B/2,?_,?_⟩
  · change w.1=(A/2)*x+(B/2)*y
    rw [hA,hB] at h1
    simp only [Int.mul_assoc] at h1
    omega
  · change w.2=(A/2)*y+(B/2)*x
    rw [hA,hB] at h2
    simp only [Int.mul_assoc] at h2
    omega

/-- Exactly u+v B halvings, then one X step to a plane with no new integral half-coset. -/
theorem odd_tower_to_X (c : Nat) (hc : 0 < c) (ho : c%2=1)
    (u v r s : Nat) (hr : r%2=1) (hs : s%2=1) (i : Int) :
    ∃ j t : Int, BParityPath c (2^u*r) (2^v*s) i r s j (u+v) ∧
      (c : Int) ∣ j+2*t ∧
      let x := (c : Int)*(((r : Int)+s)/2)
      let y := (c : Int)*(((r : Int)-s)/2)
      (∀ h, rectMem c ((c : Int)*(2^u*r)) ((c : Int)*(2^v*s)) 0 i h →
        rhombMem c x y t h) ∧
      (∀ w, planeMem (x,y) (y,x) (2*w.1,2*w.2) → planeMem (x,y) (y,x) w) := by
  obtain ⟨j,hpath⟩ := bParityPath_exists c hc ho u v r s hr hs i
  obtain ⟨t,ht,_⟩ := odd_half_twist c hc ho (-j)
  have hjt : (c : Int) ∣ j+2*(t.val : Int) := by
    simpa only [Int.sub_neg,Int.add_comm] using ht
  refine ⟨j,t.val,hpath,hjt,?_⟩
  dsimp only
  let x := (c : Int)*(((r : Int)+s)/2)
  let y := (c : Int)*(((r : Int)-s)/2)
  have hrI : (r : Int)%2=1 := by omega
  have hsI : (s : Int)%2=1 := by omega
  have hsum : ((r : Int)+s)/2+((r : Int)-s)/2=(r : Int) := by omega
  have hdiff : ((r : Int)+s)/2-((r : Int)-s)/2=(s : Int) := by omega
  have hxy : x+y=(c : Int)*r := by dsimp [x,y]; rw [← Int.mul_add,hsum]
  have hxy' : x-y=(c : Int)*s := by dsimp [x,y]; rw [← Int.mul_sub,hdiff]
  have hx : (c : Int) ∣ x := ⟨_,rfl⟩
  have hodd : (x+y)%2=1 := by
    rw [hxy,Int.mul_emod,hrI]
    have hco : (c : Int)%2=1 := by omega
    rw [hco]; decide
  constructor
  · intro h hh
    have hh' := bParityPath_inclusion hpath h hh
    rw [← hxy,← hxy'] at hh'
    exact rect_to_rhomb c x y 0 j t.val hx (by simp) hjt h hh'
  · exact signed_x_half_floor x y hodd

end Census.QC
