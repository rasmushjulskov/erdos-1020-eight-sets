import GeneralHybrids
import OuterRanges

/-! A counting lemma in arbitrary rank. Once the first families with no
triple cover are classified, all counts down to and including that size
follow. The sets and the ground set are labelled. -/
namespace Erdos1020.Enumeration
open Finset Four Erdos1020Proof Exterior
open scoped Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n r m : ℕ} {T U : Edge n} {F : Family n}

noncomputable def layer (n r m : ℕ) :=
  (((univ : Edge n).powersetCard r).powersetCard m).filter (fun F => ¬HasMatching F 4)

theorem mem_layer : F ∈ layer n r m ↔ Legal F r ∧ F.card = m := by
  rw [layer,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨sub,sz⟩,free⟩
    exact ⟨⟨fun _ ha => (mem_powersetCard.mp (sub ha)).2,free⟩,sz⟩
  · rintro ⟨L,sz⟩
    exact ⟨⟨fun a ha => mem_powersetCard.mpr ⟨subset_univ _,L.unif _ ha⟩,sz⟩,L.free⟩

theorem substar {C : Edge n} (cn : C.card = 3) (inc : F ⊆ meetFamily C r) : Legal F r := by
  refine ⟨fun _ ha => (meet_mem.mp (inc ha)).1,?_⟩
  rintro ⟨M,sub,sz,dis⟩
  have meet (a : Edge n) (ha : a ∈ M) : (a ∩ C).Nonempty := by
    obtain ⟨x,hx,hc⟩ := not_disjoint_iff.mp (meet_mem.mp (inc (sub ha))).2
    exact ⟨x,mem_inter.mpr ⟨hx,hc⟩⟩
  have hdis : (↑M : Set (Edge n)).PairwiseDisjoint (fun a => a ∩ C) := by
    intro a ha b hb ne
    exact Disjoint.mono inter_subset_left inter_subset_left (dis ha hb ne)
  have b : M.biUnion (fun a => a ∩ C) ⊆ C := by
    intro x hx
    obtain ⟨a,_,he⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp he).2
  have large : 4 ≤ C.card := by
    calc
      4 = ∑ _ ∈ M, (1:ℕ) := by simp [sz]
      _ ≤ ∑ a ∈ M, (a ∩ C).card := sum_le_sum fun a ha => card_pos.mpr (meet a ha)
      _ = _ := (card_biUnion hdis).symm
      _ ≤ _ := card_le_card b
  omega

theorem separation (pos : 1 ≤ r) (ht : T.card = 3) (hu : U.card = 3) (ne : T ≠ U)
    (left : F ⊆ meetFamily T r) (right : F ⊆ meetFamily U r) :
    F.card + (n-4).choose (r-1) ≤ star n r := by
  obtain ⟨x,xt,xu⟩ := Finset.not_subset.mp
    (show ¬ T ⊆ U from fun sub => ne (eq_of_subset_of_card_le sub (by omega)))
  let V := (univ : Finset (Fin n)) \ insert x U
  have vs : V.card = n-4 := by
    rw [show V = univ \ insert x U from rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,card_insert_of_notMem xu,hu]
  have nox (b : Finset (Fin n)) (hb : b ∈ V.powersetCard (r-1)) : x ∉ b :=
    fun hx => (mem_sdiff.mp ((mem_powersetCard.mp hb).1 hx)).2 (mem_insert_self _ _)
  have sep : (V.powersetCard (r-1)).card ≤ (meetFamily T r \ F).card := by
    apply card_le_card_of_injOn (fun b => insert x b)
    · intro b hb
      refine mem_sdiff.mpr ⟨meet_mem.mpr ⟨?_,?_⟩,?_⟩
      · rw [card_insert_of_notMem (nox b hb),(mem_powersetCard.mp hb).2]
        omega
      · exact fun d => disjoint_left.mp d (mem_insert_self _ _) xt
      · intro hf
        apply (meet_mem.mp (right hf)).2
        apply disjoint_left.mpr
        intro y hy yy
        rcases mem_insert.mp hy with rfl | h
        · exact xu yy
        · exact (mem_sdiff.mp ((mem_powersetCard.mp hb).1 h)).2 (mem_insert_of_mem yy)
    · intro b hb c hc eq
      have e := congrArg (fun s : Finset (Fin n) => s.erase x) eq
      simpa only [erase_insert (nox b hb),erase_insert (nox c hc)] using e
  rw [card_powersetCard,vs] at sep
  have h := card_sdiff_add_card_eq_card left
  rw [meet_count ht] at h
  omega

def coveredLayer (n r m : ℕ) := (Eight.triples n).biUnion (fun T => (meetFamily T r).powersetCard m)

theorem covered_card (pos : 1 ≤ r) (large : star n r < m + (n-4).choose (r-1)) :
    (coveredLayer n r m).card = n.choose 3 * (star n r).choose m := by
  have pair : (Eight.triples n : Set (Finset (Fin n))).PairwiseDisjoint
      (fun T => (meetFamily T r).powersetCard m) := by
    intro T ht U hu ne
    apply disjoint_left.mpr
    intro G left right
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp left
    have h := separation pos (Eight.mem_triples.mp ht) (Eight.mem_triples.mp hu) ne sub
      (mem_powersetCard.mp right).1
    omega
  have size (T : Finset (Fin n)) (ht : T ∈ Eight.triples n) :
      ((meetFamily T r).powersetCard m).card = (star n r).choose m := by
    rw [card_powersetCard,meet_count (Eight.mem_triples.mp ht)]
  rw [coveredLayer,card_biUnion pair,sum_const_nat size,Eight.triples,card_powersetCard,card_univ,
    Fintype.card_fin]

theorem covered_iff (hn : 3 ≤ n) : F ∈ coveredLayer n r m ↔
    (Legal F r ∧ F.card = m) ∧ ¬LargeCover F := by
  rw [coveredLayer,mem_biUnion,Four.large_iff hn]
  constructor
  · rintro ⟨C,c,h⟩
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp h
    have t := Eight.mem_triples.mp c
    exact ⟨⟨substar t inc,sz⟩,C,t,fun _ ha => (meet_mem.mp (inc ha)).2⟩
  · rintro ⟨⟨L,sz⟩,C,c,h⟩
    exact ⟨C,Eight.mem_triples.mpr c,mem_powersetCard.mpr
      ⟨fun a ha => meet_mem.mpr ⟨L.unif a ha,h a ha⟩,sz⟩⟩

theorem covered_only (hn : 3 ≤ n) (pos : 1 ≤ r)
    (sep : star n r < m + (n-4).choose (r-1))
    (small : ∀ F : Family n, Legal F r → LargeCover F → F.card < m) :
    (layer n r m).card = n.choose 3 * (star n r).choose m := by
  have eq : layer n r m = coveredLayer n r m := by
    ext G
    rw [mem_layer,covered_iff hn]
    exact ⟨fun h => ⟨h,fun big => (small G h.1 big).ne h.2⟩,And.left⟩
  rw [eq,covered_card pos sep]

theorem counts (hr : 4 ≤ r) (hn : 2*r+3 ≤ n)
    (sharp : MixedResult n r) (size : hmBound n r ≤ m) :
    (layer n r m).card = n.choose 3 * (star n r).choose m +
      if m = hmBound n r then n.choose 2 * ((n-2) * (n-3).choose r) else 0 := by
  have sep : star n r < m + (n-4).choose (r-1) := by
    have h := Nat.choose_le_choose (r-1) (show n-(r+3) ≤ n-4 by omega)
    unfold hmBound at size
    omega
  by_cases eq : m = hmBound n r
  · subst m
    rw [ite_eq_left rfl]
    have h (G : Family n) : G ∈ hybrids r n ↔
        (Legal G r ∧ LargeCover G) ∧ G.card = hmBound n r :=
      (mem_hybrids hr).trans (sharp.2 G).symm
    have split : layer n r (hmBound n r) =
        coveredLayer n r (hmBound n r) ∪ hybrids r n := by
      ext G
      rw [mem_union,mem_layer,covered_iff (by omega),h]
      tauto
    have dis : Disjoint (coveredLayer n r (hmBound n r)) (hybrids r n) := by
      apply disjoint_left.mpr
      intro G cov hy
      exact ((covered_iff (by omega)).mp cov).2 ((h G).mp hy).1.2
    rw [split,card_union_of_disjoint dis,covered_card (by omega) sep,hybrid_count hr hn]
  · rw [ite_eq_right eq,add_zero]
    apply covered_only (by omega) (by omega) sep
    intro G L big
    exact (sharp.1.1 G L big).trans_lt (by omega)

end Erdos1020.Enumeration
#print axioms Erdos1020.Enumeration.covered_only
#print axioms Erdos1020.Enumeration.counts
