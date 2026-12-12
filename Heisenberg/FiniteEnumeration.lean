import Init

namespace Heisenberg.FiniteEnumeration

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij heq
  have hv := congrArg Fin.val heq
  have hval : ∀ k (hk : k < (List.finRange n).length),
      ((List.finRange n)[k]).val = k := by
    intro k hk
    rw [List.getElem_finRange]
    rfl
  rw [hval i hi, hval j hj] at hv
  omega

theorem nodup_map_of_injective {α β : Type} (l : List α) (f : α → β)
    (hl : l.Nodup) (hf : ∀ a b, f a = f b → a = b) : (l.map f).Nodup :=
  hl.map f (fun a b hab heq => hab (hf a b heq))

theorem nodup_flatMap_of_key {α β : Type} (l : List α) (f : α → List β)
    (key : β → α) (hl : l.Nodup) (hf : ∀ a, (f a).Nodup)
    (hk : ∀ a b, b ∈ f a → key b = a) : (l.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => hf a, hl.imp ?_⟩
  intro a b hab x hx y hy heq
  apply hab
  have h := congrArg key heq
  rw [hk a x hx, hk b y hy] at h
  exact h

end Heisenberg.FiniteEnumeration
