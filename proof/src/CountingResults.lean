import BoundaryCounts

/-! Numerical specializations and counts of maximizing families. -/
namespace Erdos1020.Eight
open EMC EMC.General.Critical EMC.U.Projection.Concrete
open EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem size33 : starSize 33 = 8031231 := by decide +kernel
theorem gap33 : gap 33 = 474 := by decide +kernel
theorem choices33 : Nat.choose 33 3 = 5456 := by decide +kernel

theorem all_population (six : Bound6) (seven : Bound7) (n : ℕ) :
    Erdos1020.f n 8 4 = if n ≤ 31 then n.choose 8 else if n = 32 then Nat.choose 31 8
      else n.choose 8 - (n-3).choose 8 :=
  supremum_eq (optimum (Blocks.all_sizes six seven n))

theorem population_count (six : Bound6) (seven : Bound7) (n : ℕ) :
    (layer n (Erdos1020.f n 8 4)).card =
      if n ≤ 31 then 1 else if n = 32 then 32 else n.choose 3 := by
  rw [all_population six seven]
  by_cases small : n ≤ 31
  · rw [ite_eq_left small,ite_eq_left small]
    exact count_small small
  rw [ite_eq_right small,ite_eq_right small]
  by_cases at32 : n = 32
  · subst n
    exact count32
  rw [ite_eq_right at32,ite_eq_right at32]
  have hn : 33 ≤ n := by omega
  simpa only [starSize,Nat.sub_zero,Nat.choose_zero_right,Nat.mul_one] using
    (count_deletions six seven hn (gap_pos hn))

theorem critical_count (six : Bound6) (seven : Bound7) (j : ℕ) (hj : j ≤ 473) :
    (layer 33 (8031231-j)).card = 5456 * Nat.choose 8031231 j := by
  have t := count_deletions six seven (by decide : 33 ≤ 33)
    (show j < gap 33 by rw [gap33]; omega)
  rwa [size33,choices33] at t

theorem second_count (six : Bound6) (seven : Bound7) :
    (layer 33 8031230).card = 43818396336 := by
  have t := critical_count six seven 1 (by decide)
  rw [Nat.choose_one_right] at t
  exact t

theorem critical_no_cover (six : Bound6) (seven : Bound7) {F : Finset (Finset (Fin 33))}
    (hu : ∀ a ∈ F, a.card = 8) (hf : ¬ F.HasHypergraphMatching 4)
    (nc : ∀ T : Finset (Fin 33), T.card = 3 → ∃ a ∈ F, Disjoint a T) :
    F.card ≤ 8030757 := by
  have h : F.card + gap 33 ≤ starSize 33 := strong_deficit six seven (by decide) hu hf nc
  rw [gap33,size33] at h
  omega
end Erdos1020.Eight
#print axioms Erdos1020.Eight.population_count
#print axioms Erdos1020.Eight.critical_count
#print axioms Erdos1020.Eight.second_count
#print axioms Erdos1020.Eight.critical_no_cover
