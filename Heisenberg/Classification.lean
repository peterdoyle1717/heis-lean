import Heisenberg.SmallN
import Heisenberg.Three

/-!
# Exact transitivity classification of the order-`n³` family

This optional module includes the `n = 3` proof through `Three` and is not
imported by the default `Heisenberg` root.
-/

namespace Heisenberg.Q

/-- The black graph is half-transitive exactly when `n = 3` or `n ≥ 5`. -/
theorem halfTransitiveBlack_iff (n : Nat) [NeZero n] :
    halfTransitiveBlack n ↔ n = 3 ∨ 5 ≤ n := by
  have hn := NeZero.ne n
  constructor
  · intro h
    have h1 : n ≠ 1 := by
      intro heq; subst n
      exact not_halfTransitiveBlack_one h
    have h2 : n ≠ 2 := by
      intro heq; subst n
      exact not_halfTransitiveBlack_two h
    have h4 : n ≠ 4 := by
      intro heq; subst n
      exact not_halfTransitiveBlack_four h
    omega
  · rintro (rfl | h)
    · exact halfTransitiveBlack_three
    · exact halfTransitiveBlack_nge5 n h

/-- The black graph is arc-transitive exactly when `n = 1`, `2`, or `4`. -/
theorem arcTransitiveBlack_iff (n : Nat) [NeZero n] :
    arcTransitiveBlack n ↔ n = 1 ∨ n = 2 ∨ n = 4 := by
  have hn := NeZero.ne n
  constructor
  · intro h
    have h3 : n ≠ 3 := by
      intro heq; subst n
      exact not_arcTransitiveBlack_three h
    have h5 : ¬ 5 ≤ n := fun hge => not_arcTransitiveBlack n hge h
    omega
  · rintro (rfl | rfl | rfl)
    · exact arcTransitiveBlack_one
    · exact arcTransitiveBlack_two
    · exact arcTransitiveBlack_four

end Heisenberg.Q
