import TripleGeometry

/-! Exact enumeration of large labelled families. For a fixed number of
edges, the choices from different triple stars are disjoint above the
separation threshold. The deficit bound puts every admissible family at
these sizes in one of the stars. -/
namespace Erdos1020.Eight
open EMC.General.Critical Finset
variable {n m j : ℕ} {F : Finset (Finset (Fin n))}

noncomputable def layer (n m : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact (((univ : Finset (Fin n)).powersetCard 8).powersetCard m).filter
    (fun G => ¬ G.HasHypergraphMatching 4)

theorem mem_layer : F ∈ layer n m ↔
    (∀ a ∈ F, a.card = 8) ∧ ¬ F.HasHypergraphMatching 4 ∧ F.card = m := by
  classical
  unfold layer
  rw [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨sub,sz⟩,free⟩
    exact ⟨fun _ h => (mem_powersetCard.mp (sub h)).2,free,sz⟩
  · rintro ⟨u,free,sz⟩
    exact ⟨⟨fun a h => mem_powersetCard.mpr ⟨subset_univ _,u a h⟩,sz⟩,free⟩

theorem single_center (large : starSize n < F.card + gap n)
    {T U : Finset (Fin n)} (ht : T.card = 3) (hu : U.card = 3)
    (left : F ⊆ star T) (right : F ⊆ star U) : T = U := by
  by_contra ne
  have h := separation ht hu ne left right
  have b := gap_le_separation n
  omega

theorem near_of_bounds (six : Bound6) (seven : Bound7) (hn : 33 ≤ n)
    (large : starSize n < F.card + gap n) :
    ((∀ a ∈ F, a.card = 8) ∧ ¬ F.HasHypergraphMatching 4) ↔
    ∃! T : Finset (Fin n), T.card = 3 ∧ F ⊆ star T := by
  constructor
  · rintro ⟨hu,hf⟩
    have ex : ∃ T : Finset (Fin n), T.card = 3 ∧ F ⊆ star T := by
      by_contra no
      have nc (T : Finset (Fin n)) (ht : T.card = 3) : ∃ a ∈ F, Disjoint a T := by
        by_contra miss
        exact no ⟨T,ht,fun a ha => mem_star.mpr ⟨hu a ha,fun d => miss ⟨a,ha,d⟩⟩⟩
      exact Nat.not_le_of_lt large (strong_deficit six seven hn hu hf nc)
    obtain ⟨T,ht,left⟩ := ex
    exact ⟨T,⟨ht,left⟩,fun U h => single_center large h.1 ht h.2 left⟩
  · rintro ⟨T,⟨ht,sub⟩,_⟩
    exact ⟨fun _ h => (mem_star.mp (sub h)).1,substar_free ht sub⟩

def triples (n : ℕ) := (univ : Finset (Fin n)).powersetCard 3

theorem mem_triples {T : Finset (Fin n)} : T ∈ triples n ↔ T.card = 3 := by
  simp only [triples,mem_powersetCard,subset_univ,true_and]

theorem layer_union (six : Bound6) (seven : Bound7) (hn : 33 ≤ n)
    (large : starSize n < m + gap n) :
    layer n m = (triples n).biUnion (fun T => (star T).powersetCard m) := by
  ext G
  rw [mem_layer,mem_biUnion]
  constructor
  · rintro ⟨hu,hf,sz⟩
    have high : starSize n < G.card + gap n := by rwa [sz]
    obtain ⟨T,⟨ht,hc⟩,_⟩ := (near_of_bounds six seven hn high).mp ⟨hu,hf⟩
    exact ⟨T,mem_triples.mpr ht,mem_powersetCard.mpr ⟨hc,sz⟩⟩
  · rintro ⟨T,ht,hg⟩
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hg
    exact ⟨fun _ h => (mem_star.mp (sub h)).1,substar_free (mem_triples.mp ht) sub,sz⟩

theorem size_of_layer (six : Bound6) (seven : Bound7) (hn : 33 ≤ n)
    (large : starSize n < m + gap n) :
    (layer n m).card = n.choose 3 * (starSize n).choose m := by
  have pair : (triples n : Set (Finset (Fin n))).PairwiseDisjoint
      (fun T => (star T).powersetCard m) := by
    intro T ht U hu ne
    apply disjoint_left.mpr
    intro G left right
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp left
    have high : starSize n < G.card + gap n := by rwa [sz]
    exact ne (single_center high (mem_triples.mp ht) (mem_triples.mp hu)
      sub (mem_powersetCard.mp right).1)
  have size (T : Finset (Fin n)) (ht : T ∈ triples n) :
      ((star T).powersetCard m).card = (starSize n).choose m := by
    rw [card_powersetCard,size_star (mem_triples.mp ht)]
  rw [layer_union six seven hn large,card_biUnion pair,sum_const_nat size,
    triples,card_powersetCard,card_univ,Fintype.card_fin]

theorem count_deletions (six : Bound6) (seven : Bound7) (hn : 33 ≤ n)
    (hj : j < gap n) :
    (layer n (starSize n - j)).card = n.choose 3 * (starSize n).choose j := by
  have le : j ≤ starSize n := hj.le.trans (gap_le_size n)
  rw [size_of_layer six seven hn (by omega),Nat.choose_symm le]
end Erdos1020.Eight
#print axioms Erdos1020.Eight.near_of_bounds
#print axioms Erdos1020.Eight.size_of_layer
#print axioms Erdos1020.Eight.count_deletions
