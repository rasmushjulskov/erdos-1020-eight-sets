import TopLayers

/-! The two boundary cases have one and thirty-two maximizers,
respectively. These counts use only the unconditional boundary proof. -/
namespace Erdos1020.Eight
open EMC EMC.U.Projection.Concrete.FromFinset Finset
variable {n : ℕ} {a : Finset (Fin n)}
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem small_ground (V : Finset (Fin n)) (small : V.card < 32) :
    ¬ (V.powersetCard 8).HasHypergraphMatching 4 := by
  rintro ⟨M,sub,num,pair⟩
  have within : M.biUnion id ⊆ V := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (sub hb)).1 hx
  have sz (b) (h : b ∈ M) : (id b).card = 8 := (mem_powersetCard.mp (sub h)).2
  have free := card_le_card within
  rw [card_biUnion (show (M : Set (Finset (Fin n))).PairwiseDisjoint id from pair),
    sum_const_nat sz,num] at free
  omega

theorem layer_small (hn : n ≤ 31) :
    layer n (n.choose 8) = {(univ : Finset (Fin n)).powersetCard 8} := by
  ext G
  rw [mem_layer,mem_singleton]
  constructor
  · rintro ⟨hu,_,sz⟩
    exact eq_of_subset_of_card_le (fun a ha => mem_powersetCard.mpr ⟨subset_univ _,hu a ha⟩)
      (by rw [card_powersetCard,card_univ,Fintype.card_fin,sz])
  · rintro rfl
    refine ⟨fun _ h => (mem_powersetCard.mp h).2,small_ground _ ?_,?_⟩
    · rw [card_univ,Fintype.card_fin]; omega
    · rw [card_powersetCard,card_univ,Fintype.card_fin]

def avoiding (j : Fin n) : Finset (Finset (Fin n)) :=
  (univ.erase j).powersetCard 8

theorem mem_avoiding {j : Fin n} : a ∈ avoiding j ↔ a.card = 8 ∧ j ∉ a := by
  rw [avoiding,mem_powersetCard]
  constructor
  · rintro ⟨h,sz⟩
    exact ⟨sz,fun hj => notMem_erase j _ (h hj)⟩
  · rintro ⟨sz,h⟩
    exact ⟨fun x hx => mem_erase.mpr ⟨fun e => h (e ▸ hx),mem_univ _⟩,sz⟩

theorem avoiding_size (j : Fin 32) : (univ.erase j).card = 31 := by
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem avoiding_injective : Function.Injective (avoiding (n:=32)) := by
  intro i j eq
  by_contra ne
  have inside : ({i} : Finset (Fin 32)) ⊆ univ.erase j :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,mem_univ _⟩)
  obtain ⟨b,sub,inc,sz⟩ := exists_subsuperset_card_eq (n:=8) inside
    (by rw [card_singleton]; decide) (by rw [avoiding_size]; decide)
  have bj : b ∈ avoiding j := mem_powersetCard.mpr ⟨inc,sz⟩
  rw [← eq] at bj
  exact (mem_avoiding.mp bj).2 (sub (mem_singleton_self _))

theorem layer32 :
    layer 32 (Nat.choose 31 8) = (univ : Finset (Fin 32)).image avoiding := by
  ext G
  rw [mem_layer,mem_image]
  constructor
  · rintro ⟨hu,hf,sz⟩
    have hc := Sets.verified_ranges 32 (.inl (by decide))
    have win := (equality_of_classification hc hu hf).mp
      (sz.trans (supremum_eq (optimum hc)).symm)
    change ∃ j : Fin 32, ∀ b : Finset (Fin 32), b ∈ G ↔ b.card = 8 ∧ j ∉ b at win
    obtain ⟨j,h⟩ := win
    exact ⟨j,mem_univ _,Finset.ext fun b => mem_avoiding.trans (h b).symm⟩
  · rintro ⟨j,_,rfl⟩
    refine ⟨fun _ h => (mem_avoiding.mp h).1,?_,?_⟩
    · exact small_ground _ (by rw [avoiding_size]; decide)
    · rw [avoiding,card_powersetCard,avoiding_size]

theorem count32 : (layer 32 (Nat.choose 31 8)).card = 32 := by
  rw [layer32,card_image_of_injective _ avoiding_injective,card_univ,Fintype.card_fin]

theorem count_small (hn : n ≤ 31) : (layer n (n.choose 8)).card = 1 := by
  rw [layer_small hn,card_singleton]
end Erdos1020.Eight
#print axioms Erdos1020.Eight.count32
#print axioms Erdos1020.Eight.count_small
