import StrongLoss
import Mathlib.Data.Nat.Choose.Sum

/-! A family lying in two different triple stars misses at least
C(n-4,7) members of either. The proof inserts one vertex from the
first centre into arbitrary seven-sets avoiding that vertex and the
second centre. -/
namespace Erdos1020.Eight
open EMC.U.Projection.Concrete.FromFinset Finset
variable {n : ℕ} {F : Finset (Finset (Fin n))} {T U a : Finset (Fin n)}

def starSize (n : ℕ) := n.choose 8 - (n-3).choose 8
def star (T : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard 8 \ (univ \ T).powersetCard 8

theorem mem_star : a ∈ star T ↔ a.card = 8 ∧ ¬ Disjoint a T := by
  have away : a ⊆ univ \ T ↔ Disjoint a T := by simp [subset_iff,disjoint_left]
  simp only [star,mem_sdiff,mem_powersetCard,subset_univ,true_and,away]
  exact ⟨fun h => ⟨h.1,fun d => h.2 ⟨d,h.1⟩⟩,fun h => ⟨h.1,fun g => h.2 g.1⟩⟩

theorem size_star (ht : T.card = 3) : (star T).card = starSize n := by
  unfold star starSize
  rw [card_sdiff_of_subset (powersetCard_mono sdiff_subset),card_powersetCard,card_powersetCard,
    card_sdiff_of_subset (subset_univ T),card_univ,Fintype.card_fin,ht]

theorem substar_free (ht : T.card = 3) (inc : F ⊆ star T) :
    ¬ F.HasHypergraphMatching 4 := by
  apply (matching_iff (fun a ha => (mem_star.mp (inc ha)).1)).mp
  intro g hg
  have meets (i : Fin 4) := Finset.not_disjoint_iff.mp (mem_star.mp (inc (hg i))).2
  let p := fun i => Classical.choose (meets i)
  have spec (i : Fin 4) : p i ∈ g i ∧ p i ∈ T := Classical.choose_spec (meets i)
  by_contra no
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    exact no ⟨i,j,ne,p i,(spec i).1,eq.symm ▸ (spec j).1⟩
  have small : univ.image p ⊆ T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (spec i).2
  have impossible := card_le_card small
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,ht] at impossible
  omega

theorem separation (ht : T.card = 3) (hu : U.card = 3) (ne : T ≠ U)
    (left : F ⊆ star T) (right : F ⊆ star U) :
    F.card + (n-4).choose 7 ≤ starSize n := by
  obtain ⟨x,xt,xu⟩ := Finset.not_subset.mp
    (show ¬ T ⊆ U from fun sub => ne (eq_of_subset_of_card_le sub (by omega)))
  let V := (univ : Finset (Fin n)) \ insert x U
  have vs : V.card = n-4 := by
    rw [show V = univ \ insert x U from rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,card_insert_of_notMem xu,hu]
  have nox (b : Finset (Fin n)) (hb : b ∈ V.powersetCard 7) : x ∉ b :=
    fun hx => (mem_sdiff.mp ((mem_powersetCard.mp hb).1 hx)).2 (mem_insert_self _ _)
  have sep : (V.powersetCard 7).card ≤ (star T \ F).card := by
    apply card_le_card_of_injOn (fun b => insert x b)
    · intro b hb
      refine mem_sdiff.mpr ⟨mem_star.mpr ⟨?_,?_⟩,?_⟩
      · rw [card_insert_of_notMem (nox b hb),(mem_powersetCard.mp hb).2]
      · exact fun d => disjoint_left.mp d (mem_insert_self _ _) xt
      · intro hf
        apply (mem_star.mp (right hf)).2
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
  rw [size_star ht] at h
  omega

theorem gap_le_separation (n : ℕ) : gap n ≤ (n-4).choose 7 := by
  by_cases eq : n = 33
  · subst n
    exact Nat.le_trans (show gap 33 ≤ Nat.choose 15 7 by decide +kernel)
      (Nat.choose_le_choose 7 (by decide))
  rw [gap,ite_eq_right eq]
  exact Nat.choose_le_choose 7 (by omega)

theorem gap_pos (hn : 33 ≤ n) : 0 < gap n := by
  unfold gap
  split
  · decide
  exact Nat.choose_pos (by omega)

theorem gap_le_size (n : ℕ) : gap n ≤ starSize n := by
  by_cases hn : 4 ≤ n
  · have h := gap_le_separation n
    have b := Nat.choose_le_choose 8 (by omega : n-3+1 ≤ n)
    rw [Nat.choose_succ_succ' (n-3) 7] at b
    simp only [Nat.reduceAdd] at b
    have c := Nat.choose_le_choose 7 (by omega : n-4 ≤ n-3)
    unfold starSize
    omega
  · simp [gap,show n ≠ 33 by omega,show n-18 = 0 by omega]

end Erdos1020.Eight
#print axioms Erdos1020.Eight.separation
#print axioms Erdos1020.Eight.substar_free
#print axioms Erdos1020.Eight.gap_le_size
