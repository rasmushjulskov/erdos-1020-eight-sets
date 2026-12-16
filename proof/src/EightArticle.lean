import RankReduction
import EightFinsets
import LopezTypes
import Proven

namespace EMC.U.Projection.Concrete.FromFinset

/-- Two specialized hypotheses give the complete answer for eight-sets. -/
theorem classified (six : SixAt25) (seven : SevenAt29) (n : Nat) : Sets.Classified n :=
  Blocks.all_sizes (lower six seven).1 (lower six seven).2 n

theorem eight_literal (six : SixAt25) (seven : SevenAt29) (n : Nat) :
    IsGreatest {m : Nat | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 8) ∧ overlaps F ∧ F.card = m}
      (if n ≤ 31 then n.choose 8 else if n = 32 then Nat.choose 31 8
       else n.choose 8 - (n-3).choose 8) :=
  optimum (classified six seven n)

theorem via_statements (six : Source.SixStatement) (seven : Source.SevenStatement)
    (n : Nat) : Sets.Classified n :=
  classified (Source.specialize six seven).1 (Source.specialize six seven).2 n

theorem eight_cases (six : SixAt25) (seven : SevenAt29)
    {n : Nat} (hn : 33 ≤ n) {F : Finset (Finset (Fin n))}
    (hu : ∀ a ∈ F, a.card = 8) (hf : overlaps F) :
    F.card = n.choose 8 - (n-3).choose 8 ↔
      ∃ C : Finset (Fin n), C.card = 3 ∧ ∀ a : Finset (Fin n),
        a ∈ F ↔ a.card = 8 ∧ ∃ p ∈ a, p ∈ C :=
  stars (classified six seven n) hn hu hf

/-- These ranges have a separate, unconditional Lean proof. -/
theorem verified_value (n : Nat) (hn : n ≤ 32 ∨ 37 ≤ n) :
    IsGreatest {m : Nat | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 8) ∧ overlaps F ∧ F.card = m} (target n) :=
  optimum (Sets.verified_ranges n hn)

theorem verified_stars {n : Nat} (hn : 37 ≤ n) {F : Finset (Finset (Fin n))}
    (hu : ∀ a ∈ F, a.card = 8) (hf : overlaps F) :
    F.card = n.choose 8 - (n-3).choose 8 ↔
      ∃ C : Finset (Fin n), C.card = 3 ∧ ∀ a : Finset (Fin n),
        a ∈ F ↔ a.card = 8 ∧ ∃ p ∈ a, p ∈ C :=
  stars (Sets.verified_ranges n (.inr hn)) (by omega) hu hf
end EMC.U.Projection.Concrete.FromFinset
open EMC.U.Projection.Concrete.FromFinset
#print SixAt25
#print SevenAt29
#print overlaps
#print escapes
#check eight_literal
#check eight_cases
#check via_statements
#check verified_value
#check verified_stars
#print axioms eight_literal
#print axioms eight_cases
#print axioms via_statements
#print axioms verified_value
#print axioms verified_stars
