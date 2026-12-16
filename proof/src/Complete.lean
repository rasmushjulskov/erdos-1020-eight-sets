import Main
import Boundary
import Forced

namespace EMC.Leaves

/-- An alternative, weaker input sufficient for the extremal theorem.
No particular numerical deficit is required. -/
def Strict33 : Prop :=
  ∀ F : Family, Shifted F → NoFour F → Exterior F → card F < 8031231

theorem exact_of_strict (strict : Strict33) : Exact33 := by
  intro F nf
  by_cases cov : Covered F
  · exact covered_case cov
  obtain ⟨G,sh,ng,le,_,ext⟩ := Move.transfer nf cov (first 5) (by decide +kernel)
  have := strict G sh ng ext
  exact ⟨by omega,fun _ => by omega,full_card⟩

theorem strict_of_six (h : Six) : Strict33 := by
  intro F sh nf ex
  have := shifted h F sh nf ex
  omega

end EMC.Leaves

namespace EMC.Sets
open General

/-- Description of all extremizers, with a different formula at 32. -/
def Extremizers (n : Nat) (F : System n) : Prop :=
  if n ≤ 31 then F = complete n
  else if h : n = 32 then ∃ j, (h ▸ F : System 32) = avoidsPoint j
  else IsTripleStar F

def Classified (n : Nat) : Prop := Largest n (value n) ∧
  ∀ F : System n, Uniform F → NoMatching F →
    (cardinal F = value n ↔ Extremizers n F)

theorem classified_of_result (n : Nat) (h : Result n) : Classified n := by
  refine ⟨h.1,?_⟩
  intro F hu nf
  by_cases below : n ≤ 31
  · simpa only [Extremizers,value,ite_eq_left below] using equality_complete F hu
  by_cases boundary : n = 32
  · subst n
    simpa [Extremizers,value] using equality32 F hu nf
  simpa only [Extremizers,ite_eq_right below,dite_eq_right boundary] using h.2 (by omega) F hu nf

theorem classified_ranges (n : Nat) (hn : n ≤ 32 ∨ 38 ≤ n) : Classified n :=
  classified_of_result n (proved_ranges n hn)

theorem classified_if_strict (h : Leaves.Strict33) (n : Nat) : Classified n :=
  classified_of_result n (all_of_33 (Leaves.exact_of_strict h) n)

theorem classified_if_six (h : Leaves.Integral) (n : Nat) : Classified n :=
  classified_of_result n (Leaves.all_from_integral h n)

end EMC.Sets
