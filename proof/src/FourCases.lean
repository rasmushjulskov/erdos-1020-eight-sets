import HigherCases
import SliceCases
import NineLayers
import CertifiedRanks

/-! Four forbidden disjoint members. The uniformity interval 3,...,8 is
settled here. Above it we give a necessary and sufficient condition, not
a proof of the remaining cases. -/
namespace Erdos1020
open Eight FourBounds

theorem four_through_eight (r n : ℕ) (lo : 3 ≤ r) (hi : r ≤ 8) (hn : r*4-1 ≤ n) :
    f n r 4 = max ((r*4-1).choose r) (n.choose r - (n-4+1).choose r) :=
  basic lo (by omega) (through_eight six_certified seven_certified lo hi n)

theorem four_all_sizes (r n : ℕ) (lo : 3 ≤ r) (hi : r ≤ 8) :
    f n r 4 = if n < 4*r then n.choose r else if n = 4*r then (n-1).choose r
      else n.choose r - (n-3).choose r := by
  by_cases small : n < 4*r
  · rw [ite_eq_left small]
    exact sharp_eq (Four.small small)
  rw [ite_eq_right small]
  split
  · next eq => exact sharp_eq (Four.kleitman (by omega) eq.symm)
  · have size : 4*r+1 ≤ n := by omega
    exact sharp_eq ⟨through_eight six_certified seven_certified lo hi n size,
      Four.lowerStar (by omega) r⟩

theorem four_reduction :
    (∀ (r : ℕ), 3 ≤ r → ∀ n : ℕ, r*4-1 ≤ n →
      f n r 4 = max ((r*4-1).choose r) (n.choose r - (n-4+1).choose r)) ↔
    (∀ r : ℕ, 9 ≤ r → Critical r) :=
  reduction six_certified seven_certified

theorem four_obstructions :
    (∀ (r : ℕ), 3 ≤ r → ∀ n : ℕ, r*4-1 ≤ n →
      f n r 4 = max ((r*4-1).choose r) (n.choose r - (n-4+1).choose r)) ↔
    (∀ r : ℕ, 9 ≤ r → ∀ F, ¬ Obstruction r F) :=
  full_reduction six_certified seven_certified

theorem nine_reduction :
    (∀ n : ℕ, 35 ≤ n → f n 9 4 = max (Nat.choose 35 9) (n.choose 9 - (n-4+1).choose 9)) ↔
    (∀ F : Four.Family 37, ¬ Critical37 F) :=
  critical37_iff six_certified seven_certified

theorem test_thirty_eight :
    f 38 9 4 = 92404180 ↔ ∀ F : Four.Family 38, ¬ Critical38 F :=
  critical38_iff six_certified seven_certified

/-- The two start tables list sufficient thresholds, with no assertion
about minimality. At rank nine the respective values are 39 and 42. -/
theorem higher_stars {r n : ℕ} (lo : 9 ≤ r) (hi : r ≤ 38)
    (hn : Exterior.ordinaryStart r ≤ n) : Exterior.StarResult n r :=
  Exterior.ordinaryRange six_certified seven_certified lo hi hn

theorem higher_mixed {r n : ℕ} (lo : 9 ≤ r) (hi : r ≤ 38)
    (hn : Exterior.restrictedStart r ≤ n) : Exterior.MixedResult n r :=
  Exterior.restrictedRange six_certified seven_certified lo hi hn

theorem higher_counts {r n m : ℕ} (lo : 9 ≤ r) (hi : r ≤ 38)
    (hn : Exterior.restrictedStart r ≤ n) (hm : Four.hmBound n r ≤ m) :
    (Enumeration.layer n r m).card = n.choose 3 * (Four.star n r).choose m +
      if m = Four.hmBound n r then n.choose 2 * ((n-2) * (n-3).choose r) else 0 := by
  have room : 2*r + 3 ≤ Exterior.restrictedStart r := by
    interval_cases r <;> decide +kernel
  exact Enumeration.counts (by omega) (room.trans hn)
    (Exterior.restrictedRange six_certified seven_certified lo hi hn) hm

theorem nine_classified {n : ℕ} (hn : 39 ≤ n) : Exterior.StarResult n 9 :=
  Exterior.ordinary9 six_certified seven_certified hn

theorem nine_known (n : ℕ) (known : n ≠ 37 ∧ n ≠ 38) :
    Four.Sharp n 9 (if n < 36 then n.choose 9 else if n = 36 then Nat.choose 35 9
      else n.choose 9 - (n-3).choose 9) := by
  by_cases small : n < 36
  · rw [ite_eq_left small]
    exact Four.small small
  rw [ite_eq_right small]
  split
  · next eq =>
    subst n
    exact Four.kleitman (by decide) rfl
  · exact (Exterior.ordinary9 six_certified seven_certified (by omega : 39 ≤ n)).1

theorem nine_intervals :
    (71952364 ≤ f 37 9 4 ∧ f 37 9 4 ≤ 73628232) ∧
    (92404180 ≤ f 38 9 4 ∧ f 38 9 4 ≤ 93302284) := by
  exact ⟨⟨(by decide +kernel : 71952364 ≤ Four.star 37 9).trans (star_le (by decide)),
    upper_iff.mpr (Exterior.upper37 six_certified seven_certified)⟩,
    ⟨(by decide +kernel : 92404180 ≤ Four.star 38 9).trans (star_le (by decide)),
    upper_iff.mpr (Exterior.upper38 six_certified seven_certified)⟩⟩

theorem nine_strict : Exterior.Margin 39 9 216149 ∧
    Exterior.Margin 40 9 1696160 ∧ Exterior.Margin 41 9 3633641 :=
  ⟨Exterior.loss9x39 six_certified seven_certified,
   Exterior.loss9x40 six_certified seven_certified,
   Exterior.loss9x41 six_certified seven_certified⟩

end Erdos1020
#print Erdos1020.FourBounds.Critical
#print Erdos1020.FourBounds.Obstruction
#print Erdos1020.FourBounds.Nine
#print Erdos1020.FourBounds.DenseNine
#check Erdos1020.four_through_eight
#check Erdos1020.four_all_sizes
#check Erdos1020.four_reduction
#check Erdos1020.four_obstructions
#check Erdos1020.nine_reduction
#print Erdos1020.FourBounds.Test38
#print Erdos1020.FourBounds.Critical37
#print Erdos1020.FourBounds.Critical38
#print axioms Erdos1020.test_thirty_eight
#print axioms Erdos1020.four_through_eight
#print axioms Erdos1020.four_all_sizes
#print axioms Erdos1020.four_reduction
#print axioms Erdos1020.four_obstructions
#print axioms Erdos1020.nine_reduction
#print axioms Erdos1020.higher_stars
#print axioms Erdos1020.higher_mixed
#print axioms Erdos1020.nine_classified
#print axioms Erdos1020.nine_known
#print axioms Erdos1020.nine_intervals
#print axioms Erdos1020.nine_strict
#print axioms Erdos1020.higher_counts
