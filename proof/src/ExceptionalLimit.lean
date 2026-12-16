import ExceptionalFamily

/-! Until two triple stars overlap at the prescribed layer, the count
from the triple stars is exact precisely when there is no further family.
The construction gives a strict failure of that formula at a specified
layer for every n ≥ 33.  This does not identify the first failure. -/
namespace Erdos1020.Eight
open Finset
variable {n m j : ℕ} {x : Fin n} {T E : Finset (Fin n)} {F : Finset (Finset (Fin n))}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem separation_strict (hn : 33 ≤ n) : (n-11).choose 7 < (n-4).choose 7 := by
  have p := Nat.choose_pos (by omega : 6 ≤ n-11)
  have h := Nat.choose_le_choose 7 (by omega : n-11+1 ≤ n-4)
  rw [Nat.choose_succ_succ' (n-11) 6] at h
  simp only [Nat.reduceAdd] at h
  omega

namespace Example

theorem escape (hn : 33 ≤ n) (hx : x ∈ T) (ht : T.card = 3) (he : E.card = 8)
    (de : Disjoint T E) (U : Finset (Fin n)) (hu : U.card = 3) :
    ∃ a ∈ family x T E, Disjoint a U := by
  by_cases eq : T = U
  · subst U
    exact ⟨E,mem_insert_self _ _,de.symm⟩
  by_contra no
  have s : star T \ row x T E ⊆ star U := by
    intro a ha
    exact mem_star.mpr ⟨(mem_star.mp (mem_sdiff.mp ha).1).1,
      fun d => no ⟨a,mem_insert_of_mem ha,d⟩⟩
  have h := separation ht hu eq sdiff_subset s
  have z := card_sdiff_add_card_eq_card (row_in_star (E:=E) hx)
  rw [row_size hx ht he de,size_star ht] at z
  have := separation_strict hn
  omega

theorem witness (hn : 33 ≤ n) :
    ∃ F : Finset (Finset (Fin n)), (∀ a ∈ F, a.card = 8) ∧ ¬ F.HasHypergraphMatching 4 ∧
      (∀ U : Finset (Fin n), U.card = 3 → ∃ a ∈ F, Disjoint a U) ∧
      F.card + (n-11).choose 7 = starSize n + 1 := by
  obtain ⟨T,_,ht⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨E,hE,he⟩ := Finset.exists_subset_card_eq
    (show 8 ≤ (univ \ T).card by rw [card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,ht]; omega)
  have de : Disjoint T E := (subset_sdiff.mp hE).2.symm
  exact ⟨family x T E,uniform he,free hx ht he,escape hn hx ht he de,size hx ht he de⟩

end Example

def coveredLayer (n m : ℕ) := (triples n).biUnion (fun T => (star T).powersetCard m)

theorem covered_card (large : starSize n < m + (n-4).choose 7) :
    (coveredLayer n m).card = n.choose 3 * (starSize n).choose m := by
  have pair : (triples n : Set (Finset (Fin n))).PairwiseDisjoint
      (fun T => (star T).powersetCard m) := by
    intro T ht U hu ne
    apply disjoint_left.mpr
    intro G left right
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp left
    have h := separation (mem_triples.mp ht) (mem_triples.mp hu) ne sub
      (mem_powersetCard.mp right).1
    omega
  have size (T : Finset (Fin n)) (ht : T ∈ triples n) :
      ((star T).powersetCard m).card = (starSize n).choose m := by
    rw [card_powersetCard,size_star (mem_triples.mp ht)]
  rw [coveredLayer,card_biUnion pair,sum_const_nat size,triples,card_powersetCard,card_univ,
    Fintype.card_fin]

theorem beyond_covered (hu : ∀ a ∈ F, a.card = 8) (hf : ¬ F.HasHypergraphMatching 4)
    (nc : ∀ T : Finset (Fin n), T.card = 3 → ∃ a ∈ F, Disjoint a T)
    (large : starSize n < F.card + (n-4).choose 7) (hs : F.card + j = starSize n) :
    n.choose 3 * (starSize n).choose j < (layer n (starSize n - j)).card := by
  have sub : coveredLayer n F.card ⊂ layer n F.card := by
    constructor
    · intro G hg
      obtain ⟨T,ht,hg⟩ := mem_biUnion.mp hg
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hg
      exact mem_layer.mpr ⟨fun _ h => (mem_star.mp (sub h)).1,substar_free (mem_triples.mp ht) sub,sz⟩
    · intro incl
      obtain ⟨T,ht,t⟩ := mem_biUnion.mp (incl (mem_layer.mpr ⟨hu,hf,rfl⟩))
      obtain ⟨b,hb,d⟩ := nc T (mem_triples.mp ht)
      exact (mem_star.mp ((mem_powersetCard.mp t).1 hb)).2 d
  have lt := card_lt_card sub
  rw [covered_card large,show F.card = starSize n - j by omega,
    Nat.choose_symm (by omega : j ≤ starSize n)] at lt
  exact lt

theorem exceptional_count (hn : 33 ≤ n) :
    let j := (n-11).choose 7 - 1
    n.choose 3 * (starSize n).choose j < (layer n (starSize n - j)).card := by
  obtain ⟨F,u,f,nc,eq⟩ := Example.witness hn
  have p := Nat.choose_pos (by omega : 7 ≤ n-11)
  have l := separation_strict hn
  exact beyond_covered (j:=(n-11).choose 7 - 1) u f nc (by omega) (by omega)

end Erdos1020.Eight
#print axioms Erdos1020.Eight.Example.witness
#print axioms Erdos1020.Eight.exceptional_count
