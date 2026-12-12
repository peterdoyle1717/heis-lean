import Extraspecial.Basic
import Heisenberg.FiniteEnumeration

namespace Extraspecial

open Heisenberg.FiniteEnumeration

/-- Head-first enumeration of all finite coordinate functions. -/
def allFunctions : (k n : Nat) → List (Fin k → Fin n)
  | 0, _ => [fun i => i.elim0]
  | k+1, n => (List.finRange n).flatMap (fun x =>
      (allFunctions k n).map (fun f => Fin.cases x f))

theorem mem_allFunctions (k n : Nat) (f : Fin k → Fin n) : f ∈ allFunctions k n := by
  induction k with
  | zero =>
    have he : f = (fun i : Fin 0 => i.elim0) := by funext i; exact i.elim0
    rw [he]; exact List.mem_cons_self
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0,List.mem_finRange _,List.mem_map.mpr ⟨(fun j => f j.succ),ih _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

theorem nodup_allFunctions (k n : Nat) : (allFunctions k n).Nodup := by
  induction k with
  | zero => simp [allFunctions,List.nodup_cons]
  | succ k ih =>
    apply nodup_flatMap_of_key _ _ (fun f => f 0) (finRange_nodup n)
    · intro x
      apply nodup_map_of_injective _ _ ih
      intro f g h
      funext j
      exact congrArg (fun q => q j.succ) h
    · intro x f hf
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
      rfl

theorem length_allFunctions (k n : Nat) : (allFunctions k n).length = n^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [allFunctions,List.length_flatMap,List.map_const',List.sum_replicate_nat,ih,
      Nat.pow_succ,Nat.mul_comm]

/-- Enumerate both horizontal vectors, then the central coordinate. -/
def allX (k n : Nat) : List (X k n) :=
  (allFunctions k n).flatMap (fun a => (allFunctions k n).flatMap (fun c =>
    (List.finRange n).map (fun z => ⟨a,c,z⟩)))

theorem mem_allX (k n : Nat) (x : X k n) : x ∈ allX k n := by
  apply List.mem_flatMap.mpr
  refine ⟨x.a,mem_allFunctions _ _ _,List.mem_flatMap.mpr ?_⟩
  exact ⟨x.c,mem_allFunctions _ _ _,List.mem_map.mpr ⟨x.z,List.mem_finRange _,rfl⟩⟩

theorem nodup_allX (k n : Nat) : (allX k n).Nodup := by
  apply nodup_flatMap_of_key _ _ X.a (nodup_allFunctions k n)
  · intro a
    apply nodup_flatMap_of_key _ _ X.c (nodup_allFunctions k n)
    · intro c
      exact nodup_map_of_injective _ _ (finRange_nodup n)
        (fun _ _ h => congrArg X.z h)
    · intro c x hx
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      rfl
  · intro a x hx
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hc
    rfl

theorem length_allX (k n : Nat) : (allX k n).length = n^(2*k+1) := by
  simp only [allX,List.length_flatMap,List.length_map,List.length_finRange,
    length_allFunctions,List.map_const',List.sum_replicate_nat]
  rw [Nat.pow_succ,show 2*k=k+k from by omega,Nat.pow_add]
  ac_rfl

theorem enumeration_complete (k n : Nat) :
    (∀ x : X k n, x ∈ allX k n) ∧ (allX k n).Nodup ∧
      (allX k n).length = n^(2*k+1) :=
  ⟨mem_allX k n,nodup_allX k n,length_allX k n⟩

end Extraspecial
