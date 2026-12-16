import Base8
import LeafInterface

namespace EMC.Sets
open General

/-- Two unconditional ranges. The lower construction works at every n. -/
theorem proved_ranges (n : Nat) (range : n ≤ 32 ∨ 38 ≤ n) : Result n := by
  rcases range with h|h
  · exact ⟨at_most_32 n h,fun hn => False.elim (by omega)⟩
  · exact from_38 n h

/-- The gap after the unconditional reductions is finite. -/
theorem reduce_to_five (gap : ∀ n, 33 ≤ n → n ≤ 37 → Result n) (n : Nat) : Result n := by
  by_cases range : n ≤ 32 ∨ 38 ≤ n
  · exact proved_ranges n range
  · exact gap n (by omega) (by omega)

/-- Input over the original EMC definitions, conclusion over arbitrary
predicates on subsets. This implication has one open mathematical premise. -/
theorem unrestricted_if_33 (base : Leaves.Exact33) (n : Nat) :
    (∀ F : System n, Uniform F → NoMatching F → cardinal F ≤ value n) ∧
    (∃ F : System n, Uniform F ∧ NoMatching F ∧ cardinal F = value n) ∧
    (33 ≤ n → ∀ F : System n, Uniform F → NoMatching F →
      (cardinal F = value n ↔ ∃ T : Subset n, count T = 3 ∧ F = tripleStar T)) := by
  obtain ⟨⟨upper,lower⟩,rigid⟩ := all_of_33 base n
  exact ⟨upper,lower,rigid⟩

/-- Same statement with exactly the six proposed integer inequalities
as the remaining input. -/
theorem unrestricted_if_six (six : Leaves.Integral) (n : Nat) :
    (∀ F : System n, Uniform F → NoMatching F → cardinal F ≤ value n) ∧
    (∃ F : System n, Uniform F ∧ NoMatching F ∧ cardinal F = value n) ∧
    (33 ≤ n → ∀ F : System n, Uniform F → NoMatching F →
      (cardinal F = value n ↔ ∃ T : Subset n, count T = 3 ∧ F = tripleStar T)) :=
  unrestricted_if_33 (Leaves.ofSix (Leaves.equivalent.mp six)) n

end EMC.Sets
