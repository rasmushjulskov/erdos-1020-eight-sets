import GeneralHybrids

/-! The exact count at the first uncovered size for eight-sets. -/
namespace Erdos1020.Exterior
open Finset Four Eight
open EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n : ℕ} {L E : Edge n} {c : Fin n} {F : Family n}

theorem size_eight (s : Seeds L c E 8) : E.card = 8 :=
  Enumeration.size_seed (by decide) s

noncomputable abbrev hybrids (n : ℕ) := Enumeration.hybrids 8 n

theorem mem_hybrids : F ∈ hybrids n ↔ Mixed F 8 :=
  Enumeration.mem_hybrids (by decide)

theorem hybrid_count (hn : 19 ≤ n) :
    (hybrids n).card = n.choose 2 * ((n-2) * (n-3).choose 8) :=
  Enumeration.hybrid_count (by decide) hn

def exceptionalSize (n : ℕ) := starSize n + 1 - (n-11).choose 7

theorem split_layer (six : SixAt25) (seven : SevenAt29) (hn : 36 ≤ n) :
    layer n (exceptionalSize n) = coveredLayer n (exceptionalSize n) ∪ hybrids n ∧
    Disjoint (coveredLayer n (exceptionalSize n)) (hybrids n) := by
  have both (F : Family n) : F ∈ hybrids n ↔ Uncovered F ∧ F.card = exceptionalSize n :=
    mem_hybrids.trans (equality six seven hn).symm
  constructor
  · ext F
    rw [mem_union,both,mem_layer]
    constructor
    · rintro ⟨u,f,sz⟩
      by_cases cover : ∃ T : Edge n, T.card = 3 ∧ F ⊆ Eight.star T
      · obtain ⟨T,ht,h⟩ := cover
        exact Or.inl (mem_biUnion.mpr ⟨T,mem_triples.mpr ht,mem_powersetCard.mpr ⟨h,sz⟩⟩)
      right
      refine ⟨⟨u,f,?_⟩,sz⟩
      intro T ht
      by_contra no
      exact cover ⟨T,ht,fun a ha => mem_star.mpr ⟨u a ha,fun d => no ⟨a,ha,d⟩⟩⟩
    · rintro (h|⟨⟨u,f,_⟩,sz⟩)
      · obtain ⟨T,ht,h⟩ := mem_biUnion.mp h
        obtain ⟨inc,sz⟩ := mem_powersetCard.mp h
        exact ⟨fun _ h => (mem_star.mp (inc h)).1,substar_free (mem_triples.mp ht) inc,sz⟩
      · exact ⟨u,f,sz⟩
  · apply disjoint_left.mpr
    intro G a b
    obtain ⟨T,ht,h⟩ := mem_biUnion.mp a
    obtain ⟨e,he,d⟩ := ((both G).mp b).1.2.2 T (mem_triples.mp ht)
    exact (mem_star.mp ((mem_powersetCard.mp h).1 he)).2 d

theorem boundary_count (six : SixAt25) (seven : SevenAt29) (hn : 36 ≤ n) :
    (layer n (exceptionalSize n)).card =
      n.choose 3 * (starSize n).choose ((n-11).choose 7 - 1) +
        n.choose 2 * ((n-2) * (n-3).choose 8) := by
  obtain ⟨split,dis⟩ := split_layer six seven hn
  obtain ⟨F,_,h⟩ := achieved_example (by omega : 33 ≤ n)
  have p := Nat.choose_pos (by omega : 7 ≤ n-11)
  have sep := separation_strict (by omega : 33 ≤ n)
  have sz : exceptionalSize n = starSize n - ((n-11).choose 7 - 1) := by
    unfold exceptionalSize
    omega
  have high : starSize n < exceptionalSize n + (n-4).choose 7 := by omega
  rw [split,card_union_of_disjoint dis,covered_card high,hybrid_count (by omega),sz,
    Nat.choose_symm (by omega : (n-11).choose 7 - 1 ≤ starSize n)]

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.hybrid_count
#print axioms Erdos1020.Exterior.split_layer
#print axioms Erdos1020.Exterior.boundary_count
