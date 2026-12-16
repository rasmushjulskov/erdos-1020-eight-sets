import ExceptionalLimit

/-! The first additional family. Every family escaping all triples contains
a subfamily of at most C(n,3) edges with the same property. This is small
enough to trim it to any of the sizes at which the stars are disjoint.
Consequently the first failure of the counting formula is a threshold. -/
namespace Erdos1020.Eight
open Finset
variable {n m j : ℕ} {F : Finset (Finset (Fin n))}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def Uncovered (F : Finset (Finset (Fin n))) : Prop :=
  (∀ a ∈ F, a.card = 8) ∧ ¬ F.HasHypergraphMatching 4 ∧
  ∀ T : Finset (Fin n), T.card = 3 → ∃ a ∈ F, Disjoint a T

def Achieved (n j : ℕ) : Prop :=
  ∃ F : Finset (Finset (Fin n)), Uncovered F ∧ F.card + j = starSize n

theorem achieved_example (hn : 33 ≤ n) : Achieved n ((n-11).choose 7 - 1) := by
  obtain ⟨F,u,f,nc,eq⟩ := Example.witness hn
  have p := Nat.choose_pos (by omega : 7 ≤ n-11)
  exact ⟨F,⟨u,f,nc⟩,by omega⟩

theorem achieved_clique : Achieved 33 142506 := by
  obtain ⟨V,_,sz⟩ := Finset.exists_subset_card_eq
    (show 31 ≤ (univ : Finset (Fin 33)).card by rw [card_univ,Fintype.card_fin]; decide)
  refine ⟨V.powersetCard 8,⟨fun _ h => (mem_powersetCard.mp h).2,small_ground _ (by omega),?_⟩,?_⟩
  · intro T ht
    have low : 8 ≤ (V \ T).card := by
      have h := Finset.le_card_sdiff T V
      omega
    obtain ⟨b,sub,hb⟩ := exists_subset_card_eq low
    exact ⟨b,mem_powersetCard.mpr ⟨(subset_sdiff.mp sub).1,hb⟩,(subset_sdiff.mp sub).2⟩
  · rw [card_powersetCard,sz,size33]
    decide +kernel

theorem achieved_some (hn : 33 ≤ n) : ∃ j, Achieved n j :=
  ⟨_,achieved_example hn⟩

noncomputable def firstLoss (n : ℕ) : ℕ := by
  classical
  exact if hn : 33 ≤ n then Nat.find (achieved_some hn) else 0

theorem first_achieved (hn : 33 ≤ n) : Achieved n (firstLoss n) := by
  classical
  rw [firstLoss,dite_eq_left hn]
  exact Nat.find_spec (achieved_some hn)

theorem first_le (hn : 33 ≤ n) (ha : Achieved n j) : firstLoss n ≤ j := by
  classical
  rw [firstLoss,dite_eq_left hn]
  exact Nat.find_min' (achieved_some hn) ha

theorem first_bounds (six : EMC.General.Critical.Bound6) (seven : EMC.General.Critical.Bound7)
    (hn : 33 ≤ n) : gap n ≤ firstLoss n ∧ firstLoss n ≤ (n-11).choose 7 - 1 := by
  obtain ⟨F,⟨u,f,nc⟩,eq⟩ := first_achieved hn
  have h : F.card + gap n ≤ starSize n := strong_deficit six seven hn u f nc
  exact ⟨by omega,first_le hn (achieved_example hn)⟩

theorem first_33 (six : EMC.General.Critical.Bound6) (seven : EMC.General.Critical.Bound7) :
    474 ≤ firstLoss 33 ∧ firstLoss 33 ≤ 142506 := by
  have h := (first_bounds six seven (by decide : 33 ≤ 33)).1
  rw [gap33] at h
  exact ⟨h,first_le (by decide) achieved_clique⟩

theorem trim (unc : Uncovered F) (low : n.choose 3 ≤ m) (high : m ≤ F.card) :
    ∃ G : Finset (Finset (Fin n)), Uncovered G ∧ G.card = m := by
  classical
  obtain ⟨u,f,nc⟩ := unc
  let pick := fun t : Finset (Fin n) => if h : t.card = 3 then Classical.choose (nc t h) else ∅
  have spec (t : Finset (Fin n)) (ht : t.card = 3) : pick t ∈ F ∧ Disjoint (pick t) t := by
    rw [show pick t = Classical.choose (nc t ht) by simp [pick,ht]]
    exact Classical.choose_spec (nc t ht)
  let core := (triples n).image pick
  have sub : core ⊆ F := by
    intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    exact (spec t (mem_triples.mp ht)).1
  have small : core.card ≤ m := by
    apply card_image_le.trans
    rwa [triples,card_powersetCard,card_univ,Fintype.card_fin]
  obtain ⟨G,inc,subG,eq⟩ := exists_subsuperset_card_eq sub small high
  refine ⟨G,⟨fun a ha => u a (subG ha),?_,?_⟩,eq⟩
  · rintro ⟨M,subM,sz,pair⟩
    exact f ⟨M,subM.trans subG,sz,pair⟩
  · intro t ht
    exact ⟨pick t,inc (mem_image_of_mem pick (mem_triples.mpr ht)),(spec t ht).2⟩

theorem diagonal {a k : ℕ} (ha : 30 ≤ a) (hk : k ≤ 4) :
    (a+1).choose (k+1) ≤ a.choose (k+2) := by
  have p := Nat.choose_le_succ_of_lt_half_left (by omega : k < a / 2)
  have h := Nat.mul_le_mul_right (a.choose (k+1)) (by omega : (k+2)*3 ≤ a+1)
  rw [Nat.add_one_mul_choose_eq,Nat.choose_succ_succ' a (k+1),Nat.mul_comm _ (k+2),
    Nat.mul_assoc] at h
  have h' := Nat.le_of_mul_le_mul_left h (by omega : 0 < k+2)
  change 3 * a.choose (k+1) ≤ a.choose (k+1) + a.choose (k+2) at h'
  rw [Nat.choose_succ_succ']
  omega

theorem many_edges (hn : 33 ≤ n) : n.choose 3 + (n-4).choose 7 ≤ starSize n := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ n)
  have eq : n = a+1+1+1 := by omega
  have h : (a+1+1+1).choose 3 ≤ a.choose 7 :=
    (diagonal (a:=a+1+1) (k:=2) (by omega) (by decide)).trans
    ((diagonal (a:=a+1) (k:=3) (by omega) (by decide)).trans
    ((diagonal (a:=a) (k:=4) (by omega) (by decide)).trans
     (Nat.choose_le_succ_of_lt_half_left (by omega : 6 < a / 2))))
  have d := Nat.choose_le_choose 7 (by omega : n-4 ≤ a+1)
  unfold starSize
  rw [show n-3=a by omega,eq,Nat.choose_succ_succ' (a+1+1) 7,Nat.choose_succ_succ' (a+1) 7,
    Nat.choose_succ_succ' a 7]
  rw [eq] at d
  simp only [Nat.reduceAdd]
  omega

end Erdos1020.Eight
#print axioms Erdos1020.Eight.first_bounds
#print axioms Erdos1020.Eight.first_33
#print axioms Erdos1020.Eight.trim
#print axioms Erdos1020.Eight.many_edges
