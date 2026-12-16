import EightArticle
import FCDefinitions

/-! The matching condition, finite supremum and maximum of the two
constructions in Formal Conjectures, for eight-sets and four edges. -/
namespace EMC.U.Projection.Concrete.FromFinset
open Finset
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {F : Finset (Finset (Fin n))}

theorem matching_iff (hu : ∀ a ∈ F, a.card = 8) :
    overlaps F ↔ ¬ F.HasHypergraphMatching 4 := by
  constructor
  · rintro h ⟨M,sub,num,pair⟩
    let e := (Finset.equivFinOfCardEq num).symm
    obtain ⟨i,j,ne,p,u,v⟩ := h (fun i => (e i).val) (fun i => sub (e i).property)
    have diff : (e i).val ≠ (e j).val := fun eq => ne (e.injective (Subtype.ext eq))
    exact disjoint_left.mp (pair (e i).property (e j).property diff) u v
  · intro h g hg
    apply Classical.byContradiction
    intro no
    have inj : Function.Injective g := by
      intro i j eq
      apply Classical.byContradiction
      intro ne
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (g i).card by rw [hu _ (hg i)]; decide)
      exact no ⟨i,j,ne,p,hp,eq ▸ hp⟩
    apply h
    refine ⟨univ.image g,?_,?_,?_⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact hg i
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    · intro a ha b hb ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact disjoint_left.mpr fun {p} u v => no ⟨i,j,fun eq => ne (congrArg g eq),p,u,v⟩

theorem supremum_eq {m : ℕ}
    (h : IsGreatest {b : ℕ | ∃ G : Finset (Finset (Fin n)),
        (∀ a ∈ G, a.card = 8) ∧ overlaps G ∧ G.card = b} m) :
    Erdos1020.f n 8 4 = m := by
  classical
  unfold Erdos1020.f
  generalize hp : (fun H : Finset (Finset (Fin n)) => ¬ H.HasHypergraphMatching 4) = P
  unfold Hypergraph.extremalNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro G hg
    obtain ⟨sub,free⟩ := mem_filter.mp hg
    rw [← hp] at free
    have hu : ∀ a ∈ G, a.card = 8 :=
      fun a ha => (mem_powersetCard.mp (mem_powerset.mp sub ha)).2
    exact h.2 ⟨G,hu,(matching_iff hu).mpr free,rfl⟩
  · obtain ⟨G,hu,hf,rfl⟩ := h.1
    apply Finset.le_sup (f := Finset.card)
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun a ha =>
      mem_powersetCard.mpr ⟨subset_univ _,hu a ha⟩),?_⟩
    rw [← hp]
    exact (matching_iff hu).mp hf

theorem star_dominates (hn : 33 ≤ n) :
    Nat.choose 31 8 ≤ n.choose 8 - (n-3).choose 8 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [show k+1-3 = (k-3)+1 by omega, Nat.choose_succ_succ' k 7, Nat.choose_succ_succ' (k-3) 7]
    simp only [Nat.reduceAdd]
    have := Nat.choose_le_choose 7 (Nat.sub_le k 3)
    omega

theorem target_max (hn : 8 * 4 - 1 ≤ n) :
    target n = max ((8 * 4 - 1 : ℕ).choose 8) (n.choose 8 - (n - 4 + 1).choose 8) := by
  by_cases h : 33 ≤ n
  · rw [show n - 4 + 1 = n - 3 by omega, max_eq_right (star_dominates h)]
    simp only [target,ite_eq_right (show ¬ n ≤ 31 by omega),ite_eq_right (show n ≠ 32 by omega)]
  · have cases : n = 31 ∨ n = 32 := by omega
    rcases cases with rfl | rfl <;> decide +kernel

/-- The instance r = 8, k = 4 under precisely the two local rank bounds. -/
theorem erdos_1020_8_4 (six : General.Critical.Bound6) (seven : General.Critical.Bound7)
    (n : ℕ) (hn : 8 * 4 - 1 ≤ n) :
    Erdos1020.f n 8 4 = max ((8 * 4 - 1 : ℕ).choose 8)
      (n.choose 8 - (n - 4 + 1).choose 8) :=
  (supremum_eq (optimum (Blocks.all_sizes six seven n))).trans (target_max hn)

theorem from_statements (six : Source.SixStatement) (seven : Source.SevenStatement)
    (n : ℕ) (hn : 8 * 4 - 1 ≤ n) :
    Erdos1020.f n 8 4 = max ((8 * 4 - 1 : ℕ).choose 8)
      (n.choose 8 - (n - 4 + 1).choose 8) :=
  (supremum_eq (optimum (via_statements six seven n))).trans (target_max hn)

theorem verified_1020_8_4 (n : ℕ) (hn : 8 * 4 - 1 ≤ n) (hr : n ≤ 32 ∨ 37 ≤ n) :
    Erdos1020.f n 8 4 = max ((8 * 4 - 1 : ℕ).choose 8)
      (n.choose 8 - (n - 4 + 1).choose 8) :=
  (supremum_eq (verified_value n hr)).trans (target_max hn)
end EMC.U.Projection.Concrete.FromFinset
open EMC.U.Projection.Concrete.FromFinset
#print Finset.HasHypergraphMatching
#print Hypergraph.extremalNumber
#print Erdos1020.f
#check erdos_1020_8_4
#check from_statements
#check verified_1020_8_4
#print axioms matching_iff
#print axioms supremum_eq
#print axioms target_max
#print axioms erdos_1020_8_4
#print axioms from_statements
#print axioms verified_1020_8_4
