import HybridCount
import FourCases

/-! The r = 8, k = 4 instance of Erdős #1020. All displayed statements
are closed except for the vertex count, family and their stated conditions. -/
namespace Erdos1020
open Eight EMC.U.Projection.Concrete

/-- The parameter range and expression of the Formal Conjectures statement. -/
theorem erdos_1020_8_4 (n : ℕ) (hn : 8 * 4 - 1 ≤ n) :
    f n 8 4 = max ((8 * 4 - 1 : ℕ).choose 8) (n.choose 8 - (n - 4 + 1).choose 8) :=
  FromFinset.erdos_1020_8_4 ranks.1 ranks.2 n hn

/-- The maximum for every population, even below the formal cutoff. -/
theorem eight_all (n : ℕ) :
    f n 8 4 = if n ≤ 31 then n.choose 8 else if n = 32 then Nat.choose 31 8
      else n.choose 8 - (n-3).choose 8 :=
  all_population ranks.1 ranks.2 n

/-- The full classification includes n ≤ 31 and the boundary n = 32. -/
theorem eight_equality {n : ℕ} {F : Finset (Finset (Fin n))}
    (hu : ∀ a ∈ F, a.card = 8) (hf : ¬ F.HasHypergraphMatching 4) :
    F.card = f n 8 4 ↔ OptimalFamily F :=
  equality_of_classification (Blocks.all_sizes ranks.1 ranks.2 n) hu hf

theorem eight_maximizers (n : ℕ) :
    (layer n (f n 8 4)).card = if n ≤ 31 then 1 else if n = 32 then 32 else n.choose 3 :=
  population_count ranks.1 ranks.2 n

/-- Quantitative loss in the absence of a cover by three vertices. -/
theorem eight_uncovered {n : ℕ} (hn : 33 ≤ n) {F : Finset (Finset (Fin n))}
    (hu : ∀ a ∈ F, a.card = 8) (hf : ¬ F.HasHypergraphMatching 4)
    (nc : ∀ T : Finset (Fin n), T.card = 3 → ∃ a ∈ F, Disjoint a T) :
    F.card + (if n = 33 then 474 else (n-18).choose 7) ≤ n.choose 8 - (n-3).choose 8 :=
  strong_deficit ranks.1 ranks.2 hn hu hf nc

/-- Every sufficiently large admissible family belongs to a unique triple star. -/
theorem eight_near {n : ℕ} (hn : 33 ≤ n) {F : Finset (Finset (Fin n))}
    (large : starSize n < F.card + gap n) :
    ((∀ a ∈ F, a.card = 8) ∧ ¬ F.HasHypergraphMatching 4) ↔
      ∃! T : Finset (Fin n), T.card = 3 ∧ F ⊆ star T :=
  near_of_bounds ranks.1 ranks.2 hn large

/-- Number of labelled families missing j edges from the largest size. -/
theorem eight_layers {n j : ℕ} (hn : 33 ≤ n) (hj : j < gap n) :
    (layer n (starSize n - j)).card = n.choose 3 * (starSize n).choose j :=
  count_deletions ranks.1 ranks.2 hn hj

theorem eight_at_33 : f 33 8 4 = 8031231 := (eight_all 33).trans size33

theorem eight_uncovered_33 {F : Finset (Finset (Fin 33))}
    (hu : ∀ a ∈ F, a.card = 8) (hf : ¬ F.HasHypergraphMatching 4)
    (nc : ∀ T : Finset (Fin 33), T.card = 3 → ∃ a ∈ F, Disjoint a T) :
    F.card ≤ 8030757 :=
  critical_no_cover ranks.1 ranks.2 hu hf nc

theorem eight_layers_33 (j : ℕ) (hj : j ≤ 473) :
    (layer 33 (8031231-j)).card = 5456 * Nat.choose 8031231 j :=
  critical_count ranks.1 ranks.2 j hj

theorem eight_second_33 : (layer 33 8031230).card = 43818396336 :=
  second_count ranks.1 ranks.2

/-- The first deficit at which an uncovered family occurs is trapped
between explicit binomial estimates. The upper endpoint is attained by
a concrete exceptional construction, and is the first for n ≥ 36. -/
theorem eight_first {n : ℕ} (hn : 33 ≤ n) :
    gap n ≤ firstLoss n ∧ firstLoss n ≤ (n-11).choose 7 - 1 :=
  first_bounds ranks.1 ranks.2 hn

theorem eight_first_33 : 474 ≤ firstLoss 33 ∧ firstLoss 33 ≤ 142506 :=
  first_33 ranks.1 ranks.2

/-- All deviations from the lower estimate have order at most six. -/
theorem eight_window {n : ℕ} (hn : 34 ≤ n) :
    firstLoss n - (n-18).choose 7 < 7 * (n-12).choose 6 ∧ (n-18).choose 7 ≤ firstLoss n :=
  error_bound ranks.1 ranks.2 hn


/-- The sharper induction gives exact coverage and the number of labelled
families throughout the stated range of deficits. -/
theorem eight_sharp_layers {n j : ℕ} (hn : 33 ≤ n) (hj : j < Exterior.bound n) :
    (layer n (starSize n - j)).card = n.choose 3 * (starSize n).choose j :=
  before_count hn (hj.trans_le (Exterior.starts six_certified seven_certified hn))

theorem eight_guarantee {n : ℕ} (hn : 33 ≤ n) :
    Exterior.bound n ≤ firstLoss n :=
  Exterior.starts six_certified seven_certified hn

theorem eight_exact_threshold {n : ℕ} (hn : 36 ≤ n) :
    firstLoss n = (n-11).choose 7 - 1 :=
  Exterior.first six_certified seven_certified hn

theorem eight_restricted {n : ℕ} (hn : 36 ≤ n) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin n)), Uncovered F ∧ F.card = m}
      (starSize n + 1 - (n-11).choose 7) :=
  Exterior.value six_certified seven_certified hn

theorem eight_restricted_iff {n : ℕ} (hn : 36 ≤ n) (F : Finset (Finset (Fin n))) :
    Uncovered F ∧ F.card = starSize n + 1 - (n-11).choose 7 ↔ Four.Mixed F 8 :=
  Exterior.equality six_certified seven_certified hn

theorem eight_boundary_count {n : ℕ} (hn : 36 ≤ n) :
    (layer n (Exterior.exceptionalSize n)).card =
      n.choose 3 * (starSize n).choose ((n-11).choose 7 - 1) +
        n.choose 2 * ((n-2) * (n-3).choose 8) :=
  Exterior.boundary_count six_certified seven_certified hn

end Erdos1020
#print Erdos1020.f
#print Finset.HasHypergraphMatching
#print Hypergraph.extremalNumber
#print Erdos1020.Eight.OptimalFamily
#print Erdos1020.Eight.layer
#print Erdos1020.Eight.star
#print Erdos1020.Eight.gap
#print Erdos1020.Eight.starSize
#check Erdos1020.erdos_1020_8_4
#check Erdos1020.eight_all
#check Erdos1020.eight_equality
#check Erdos1020.eight_maximizers
#check Erdos1020.eight_uncovered
#check Erdos1020.eight_near
#check Erdos1020.eight_layers
#check Erdos1020.eight_at_33
#check Erdos1020.eight_uncovered_33
#check Erdos1020.eight_layers_33
#check Erdos1020.eight_second_33
#print axioms Erdos1020.erdos_1020_8_4
#print axioms Erdos1020.eight_all
#print axioms Erdos1020.eight_equality
#print axioms Erdos1020.eight_maximizers
#print axioms Erdos1020.eight_uncovered
#print axioms Erdos1020.eight_near
#print axioms Erdos1020.eight_layers
#print axioms Erdos1020.eight_at_33
#print axioms Erdos1020.eight_uncovered_33
#print axioms Erdos1020.eight_layers_33
#print axioms Erdos1020.eight_second_33
#check Erdos1020.eight_first
#print axioms Erdos1020.eight_first
#check Erdos1020.eight_first_33
#print axioms Erdos1020.eight_first_33
#check Erdos1020.eight_window
#print axioms Erdos1020.eight_window
#check Erdos1020.Eight.first_achieved
#print axioms Erdos1020.Eight.first_achieved
#check Erdos1020.Eight.before_first
#print axioms Erdos1020.Eight.before_first
#check Erdos1020.Eight.exact_threshold
#print axioms Erdos1020.Eight.exact_threshold
#check Erdos1020.Eight.after_count
#print axioms Erdos1020.Eight.after_count
#check Erdos1020.Eight.Example.witness
#print axioms Erdos1020.Eight.Example.witness
#check Erdos1020.eight_sharp_layers
#print axioms Erdos1020.eight_sharp_layers
#check Erdos1020.eight_guarantee
#print axioms Erdos1020.eight_guarantee
#check Erdos1020.eight_exact_threshold
#print axioms Erdos1020.eight_exact_threshold
#check Erdos1020.eight_restricted
#print axioms Erdos1020.eight_restricted
#check Erdos1020.eight_restricted_iff
#print axioms Erdos1020.eight_restricted_iff
#check Erdos1020.eight_boundary_count
#print axioms Erdos1020.eight_boundary_count
