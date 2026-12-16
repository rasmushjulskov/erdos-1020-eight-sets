import CoverThreshold

/-! A dichotomy throughout the range of disjoint contributions.
Below the first loss, all families are covered and every choice is unique.
At and beyond it an uncovered example can be trimmed to the required size. -/
namespace Erdos1020.Eight
open Finset
variable {n j : ℕ} {F : Finset (Finset (Fin n))}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem before_first (hn : 33 ≤ n) (hj : j < firstLoss n)
    (u : ∀ a ∈ F, a.card = 8) (f : ¬ F.HasHypergraphMatching 4)
    (large : F.card + j = starSize n) : ∃! T : Finset (Fin n), T.card = 3 ∧ F ⊆ star T := by
  have ex : ∃ T : Finset (Fin n), T.card = 3 ∧ F ⊆ star T := by
    by_contra no
    apply Nat.not_le_of_lt hj
    refine first_le hn ⟨F,⟨u,f,?_⟩,large⟩
    intro T ht
    by_contra miss
    exact no ⟨T,ht,fun a ha => mem_star.mpr ⟨u a ha,fun d => miss ⟨a,ha,d⟩⟩⟩
  obtain ⟨T,ht,sub⟩ := ex
  have ub := first_le hn (achieved_example hn)
  have lh := separation_strict hn
  refine ⟨T,⟨ht,sub⟩,?_⟩
  rintro U ⟨hu,incl⟩
  by_contra ne
  have := separation hu ht ne incl sub
  omega

theorem before_count (hn : 33 ≤ n) (hj : j < firstLoss n) :
    (layer n (starSize n - j)).card = n.choose 3 * (starSize n).choose j := by
  have ub := first_le hn (achieved_example hn)
  have lh := separation_strict hn
  have cap := many_edges hn
  have eq : layer n (starSize n - j) = coveredLayer n (starSize n - j) := by
    ext G
    rw [mem_layer,coveredLayer,mem_biUnion]
    constructor
    · rintro ⟨u,f,sz⟩
      obtain ⟨T,⟨ht,sub⟩,_⟩ := before_first hn hj u f (by omega)
      exact ⟨T,mem_triples.mpr ht,mem_powersetCard.mpr ⟨sub,sz⟩⟩
    · rintro ⟨T,ht,hg⟩
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hg
      exact ⟨fun _ h => (mem_star.mp (sub h)).1,substar_free (mem_triples.mp ht) sub,sz⟩
  rw [eq,covered_card (by omega),Nat.choose_symm (by omega : j ≤ starSize n)]

theorem after_count (hn : 33 ≤ n) (lo : firstLoss n ≤ j) (hi : j < (n-4).choose 7) :
    n.choose 3 * (starSize n).choose j < (layer n (starSize n - j)).card := by
  obtain ⟨F,no,eq⟩ := first_achieved hn
  have cap := many_edges hn
  obtain ⟨G,⟨u,f,nc⟩,sz⟩ := trim (m:=starSize n-j) no (by omega) (by omega)
  exact beyond_covered u f nc (by omega) (by omega)

theorem exact_threshold (hn : 33 ≤ n) (hi : j < (n-4).choose 7) :
    (layer n (starSize n - j)).card = n.choose 3 * (starSize n).choose j ↔ j < firstLoss n := by
  exact ⟨fun eq => Nat.lt_of_not_ge (fun le => (after_count hn le hi).ne eq.symm),before_count hn⟩

theorem error_bound (six : EMC.General.Critical.Bound6) (seven : EMC.General.Critical.Bound7)
    (hn : 34 ≤ n) :
    firstLoss n - (n-18).choose 7 < 7 * (n-12).choose 6 ∧ (n-18).choose 7 ≤ firstLoss n := by
  obtain ⟨low,high⟩ := first_bounds six seven (by omega : 33 ≤ n)
  rw [gap,ite_eq_right (by omega : n ≠ 33)] at low
  have inc (k : ℕ) (hk : k ≤ 7) :
      (n-18+k).choose 7 ≤ (n-18).choose 7 + k * (n-12).choose 6 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have s := Nat.choose_le_choose 6 (by omega : n-18+k ≤ n-12)
      have t := ih (by omega)
      rw [← Nat.add_assoc,Nat.choose_succ_succ' (n-18+k) 6,Nat.succ_mul]
      simp only [Nat.reduceAdd]
      omega
  have h := inc 7 (by decide)
  rw [show n-18+7 = n-11 by omega] at h
  have pos := Nat.choose_pos (by omega : 7 ≤ n-11)
  exact ⟨by omega,low⟩

end Erdos1020.Eight
#print axioms Erdos1020.Eight.before_first
#print axioms Erdos1020.Eight.exact_threshold
#print axioms Erdos1020.Eight.after_count
#print axioms Erdos1020.Eight.error_bound
