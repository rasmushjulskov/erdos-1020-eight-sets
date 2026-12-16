import CriticalFour

/-! Three colours on k-sets. If every placement of three disjoint sets
of size k hits its corresponding bad family at least once, counting over
all permutations forces at least a full row of bad sets in total. -/
namespace Erdos1020.FourBounds
open Finset Four
variable {n k : ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem three_sets (room : 3*k ≤ n) : ∃ a b c : Edge n,
    a.card = k ∧ b.card = k ∧ c.card = k ∧ Disjoint a b ∧ Disjoint a c ∧ Disjoint b c := by
  obtain ⟨a,_,ha⟩ := Finset.exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simp; omega)
  obtain ⟨b,hb,kb⟩ := Finset.exists_subset_card_eq
    (show k ≤ (univ \ a).card by rw [card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,ha]; omega)
  have ab := (subset_sdiff.mp hb).2.symm
  obtain ⟨c,hc,kc⟩ := Finset.exists_subset_card_eq
    (show k ≤ (univ \ (a ∪ b)).card by rw [card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,card_union_of_disjoint ab,ha,kb]; omega)
  obtain ⟨ac,bc⟩ := disjoint_union_left.mp (subset_sdiff.mp hc).2.symm
  exact ⟨a,b,c,ha,kb,kc,ab,ac,bc⟩

theorem three_colours (room : 3*k ≤ n) (A B C : Family n)
    (ua : ∀ a ∈ A, a.card = k) (ub : ∀ b ∈ B, b.card = k) (uc : ∀ c ∈ C, c.card = k)
    (hit : ∀ a b c : Edge n, a.card = k → b.card = k → c.card = k →
      Disjoint a b → Disjoint a c → Disjoint b c → a ∈ A ∨ b ∈ B ∨ c ∈ C) :
    n.choose k ≤ A.card + B.card + C.card := by
  obtain ⟨a,b,c,ka,kb,kc,ab,ac,bc⟩ := three_sets room
  let G := Equiv.Perm (Fin n)
  have count : Fintype.card G ≤ visits A a + visits B b + visits C c := by
    unfold visits
    rw [← sum_add_distrib,← sum_add_distrib]
    apply le_trans (b:=∑ _ : G, (1:ℕ)) (by simp)
    apply sum_le_sum
    intro σ _
    have h := hit (a.map σ.toEmbedding) (b.map σ.toEmbedding) (c.map σ.toEmbedding)
      (by rwa [card_map]) (by rwa [card_map]) (by rwa [card_map])
      ((disjoint_map _).mpr ab) ((disjoint_map _).mpr ac) ((disjoint_map _).mpr bc)
    simp only [bit]
    rcases h with ha|hb|hc
    · rw [ite_eq_left ha]; omega
    · rw [ite_eq_left hb]; omega
    · rw [ite_eq_left hc]; omega
  have bound := Nat.mul_le_mul_left (n.choose k) count
  rw [Nat.mul_add,Nat.mul_add,total_visits A ua ka,total_visits B ub kb,
    total_visits C uc kc,← Nat.mul_add,← Nat.mul_add,Nat.mul_comm (n.choose k)] at bound
  exact Nat.le_of_mul_le_mul_left bound (show 0 < Fintype.card G from Fintype.card_pos)

end Erdos1020.FourBounds
#print axioms Erdos1020.FourBounds.three_colours
