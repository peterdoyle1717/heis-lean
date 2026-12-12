import Census.Basic
import Heisenberg.FiniteEnumeration

namespace Census.QC

open Heisenberg.FiniteEnumeration

/-- Enumerate the HNF box, with the central coordinate varying fastest. -/
def allQC (P : Shape) : List (QC P) :=
  (List.finRange P.e11).flatMap (fun x =>
    (List.finRange P.e22).flatMap (fun y =>
      (List.finRange P.m).map (fun t => ⟨x, y, t⟩)))

theorem mem_allQC (P : Shape) (q : QC P) : q ∈ allQC P := by
  apply List.mem_flatMap.mpr
  refine ⟨q.x, List.mem_finRange _, ?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨q.y, List.mem_finRange _, List.mem_map.mpr ⟨q.t, List.mem_finRange _, rfl⟩⟩

theorem nodup_allQC (P : Shape) : (allQC P).Nodup := by
  apply nodup_flatMap_of_key _ _ QC.x (finRange_nodup P.e11)
  · intro x
    apply nodup_flatMap_of_key _ _ QC.y (finRange_nodup P.e22)
    · intro y
      exact nodup_map_of_injective _ _ (finRange_nodup P.m)
        (fun _ _ h => congrArg QC.t h)
    · intro y q hq
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
      rfl
  · intro x q hq
    obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hq
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
    rfl

theorem length_allQC (P : Shape) : (allQC P).length = P.e11 * P.e22 * P.m := by
  simp [allQC, List.length_flatMap, List.map_const', List.sum_replicate_nat,
    Nat.mul_assoc]

/-- A complete, duplicate-free enumeration with the asserted quotient order. -/
theorem enumeration_complete (P : Shape) :
    (∀ q : QC P, q ∈ allQC P) ∧ (allQC P).Nodup ∧
      (allQC P).length = P.e11 * P.e22 * P.m :=
  ⟨mem_allQC P, nodup_allQC P, length_allQC P⟩

end Census.QC
