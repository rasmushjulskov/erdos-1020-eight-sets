import HybridParameters

/-! Exact enumeration of the first layer with families escaping all triples. -/
namespace Erdos1020.Enumeration
open Finset Four
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n r : ℕ} {L E : Edge n} {c : Fin n} {F : Family n}

def choices (r : ℕ) (L : Edge n) (c : Fin n) := (univ \ insert c L).powersetCard r
noncomputable def fixed (r : ℕ) (L : Edge n) (c : Fin n) :=
  (choices r L c).image (fun E => hybrid L c E r)
noncomputable def atPair (r : ℕ) (L : Edge n) := (univ \ L).biUnion (fixed r L)
noncomputable def hybrids (r : ℕ) (n : ℕ) :=
  ((univ : Edge n).powersetCard 2).biUnion (atPair r)

theorem choice_iff : E ∈ choices r L c ↔ Disjoint E (insert c L) ∧ E.card = r := by
  simp only [choices,mem_powersetCard,subset_sdiff,subset_univ,true_and]

theorem seeds_of (hr : 4 ≤ r) (sz : L.card = 2) (hc : c ∈ univ \ L) (he : E ∈ choices r L c) :
    Seeds L c E r :=
  ⟨sz,(mem_sdiff.mp hc).2,(choice_iff.mp he).1,by omega,Or.inl (choice_iff.mp he).2⟩

theorem mem_at_pair (hr : 4 ≤ r) (sz : L.card = 2) :
    F ∈ atPair r L ↔ ∃ c E, Seeds L c E r ∧ hybrid L c E r = F := by
  rw [atPair,mem_biUnion]
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨E,he,eq⟩ := mem_image.mp h
    exact ⟨c,E,seeds_of hr sz hc he,eq⟩
  · rintro ⟨c,E,s,rfl⟩
    exact ⟨c,mem_sdiff.mpr ⟨mem_univ _,s.separate⟩,mem_image.mpr
      ⟨E,choice_iff.mpr ⟨s.away,size_seed hr s⟩,rfl⟩⟩

theorem mem_hybrids (hr : 4 ≤ r) : F ∈ hybrids r n ↔ Mixed F r := by
  rw [hybrids,mem_biUnion]
  constructor
  · rintro ⟨L,hL,h⟩
    obtain ⟨c,E,s,eq⟩ := (mem_at_pair hr (mem_powersetCard.mp hL).2).mp h
    exact ⟨L,c,E,s,eq.symm⟩
  · rintro ⟨L,c,E,s,rfl⟩
    exact ⟨L,mem_powersetCard.mpr ⟨subset_univ _,s.two⟩,
      (mem_at_pair hr s.two).mpr ⟨c,E,s,rfl⟩⟩

theorem fixed_size (hr : 4 ≤ r) (hn : 2*r+3 ≤ n) (sz : L.card = 2) (hc : c ∈ univ \ L) :
    (fixed r L c).card = (n-3).choose r := by
  have inj : Set.InjOn (fun E => hybrid L c E r) (choices r L c : Set (Edge n)) := by
    intro E hE E' hE' eq
    exact (parameters hr hn (seeds_of hr sz hc hE) (seeds_of hr sz hc hE') eq).2.2
  rw [fixed,card_image_of_injOn inj,choices,card_powersetCard,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_insert_of_notMem (mem_sdiff.mp hc).2,sz]

theorem pair_size (hr : 4 ≤ r) (hn : 2*r+3 ≤ n) (sz : L.card = 2) :
    (atPair r L).card = (n-2) * (n-3).choose r := by
  have pair : ((univ \ L : Edge n) : Set (Fin n)).PairwiseDisjoint (fixed r L) := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro G a b
    obtain ⟨E,hE,eq⟩ := mem_image.mp a
    obtain ⟨E',hE',eq'⟩ := mem_image.mp b
    exact ne (parameters hr hn (seeds_of hr sz hx hE) (seeds_of hr sz hy hE') (eq.trans eq'.symm)).2.1
  have size (x) (hx : x ∈ univ \ L) := fixed_size hr hn sz hx
  rw [atPair,card_biUnion pair,sum_const_nat size,card_sdiff_of_subset (subset_univ L),
    card_univ,Fintype.card_fin,sz]

theorem hybrid_count (hr : 4 ≤ r) (hn : 2*r+3 ≤ n) :
    (hybrids r n).card = n.choose 2 * ((n-2) * (n-3).choose r) := by
  let pairs := (univ : Edge n).powersetCard 2
  have pair : (pairs : Set (Edge n)).PairwiseDisjoint (atPair r) := by
    intro L hL M hM ne
    apply disjoint_left.mpr
    intro G a b
    obtain ⟨x,E,s,eq⟩ := (mem_at_pair hr (mem_powersetCard.mp hL).2).mp a
    obtain ⟨y,E',t,eq'⟩ := (mem_at_pair hr (mem_powersetCard.mp hM).2).mp b
    exact ne (parameters hr hn s t (eq.trans eq'.symm)).1
  have size (L) (hL : L ∈ pairs) := pair_size hr hn (mem_powersetCard.mp hL).2
  change (pairs.biUnion (atPair r)).card = _
  rw [card_biUnion pair,sum_const_nat size]
  simp only [pairs,card_powersetCard,card_univ,Fintype.card_fin]

end Erdos1020.Enumeration
#print axioms Erdos1020.Enumeration.hybrid_count
