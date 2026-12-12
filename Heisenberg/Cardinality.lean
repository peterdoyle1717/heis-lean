import Heisenberg.Q
import Heisenberg.FiniteEnumeration

namespace Heisenberg.Q

open FiniteEnumeration

/-- The existing enumeration lists every triple without repetition. -/
theorem nodup_allQ (n : Nat) : (allQ n).Nodup := by
  apply nodup_flatMap_of_key _ _ Q.i (finRange_nodup n)
  · intro i
    apply nodup_flatMap_of_key _ _ Q.j (finRange_nodup n)
    · intro j
      exact nodup_map_of_injective _ _ (finRange_nodup n)
        (fun _ _ h => congrArg Q.k h)
    · intro j q hq
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
      rfl
  · intro i q hq
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hq
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
    rfl

/-- The order-`n³` carrier has exactly `n³` entries in its enumeration. -/
theorem length_allQ (n : Nat) : (allQ n).length = n ^ 3 := by
  simp [allQ, List.length_flatMap, List.map_const', List.sum_replicate_nat,
    Nat.pow_succ, Nat.mul_assoc]

end Heisenberg.Q
