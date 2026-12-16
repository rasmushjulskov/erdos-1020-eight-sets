import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sums over two intersection sizes on a uniform slice. All counts
are reduced to at most three nested binomial sums. -/
namespace Erdos1020.Slice
open Finset
set_option maxHeartbeats 3200000
variable {α : Type} [DecidableEq α] {X A B Y : Finset α} {l k m : ℕ}

theorem split_sum (sub : A ⊆ X) (l : ℕ) (f : Finset α → ℤ) :
    ∑ y ∈ X.powersetCard l, f y =
      ∑ i ∈ range (l+1), ∑ z ∈ A.powersetCard i,
        ∑ v ∈ (X \ A).powersetCard (l-i), f (z ∪ v) := by
  have good : ∀ y ∈ X.powersetCard l, (y ∩ A).card ∈ range (l+1) := by
    intro y hy
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans
      (mem_powersetCard.mp hy).2.le))
  rw [← sum_fiberwise_of_maps_to (g:=fun y => (y ∩ A).card) good f]
  refine sum_congr rfl ?_
  intro i hi
  rw [← sum_product' _ _ (fun z v => f (z ∪ v))]
  symm
  have cut {p : Finset α × Finset α}
      (hp : p ∈ A.powersetCard i ×ˢ (X \ A).powersetCard (l-i)) :
      (p.1 ∪ p.2) ∩ A = p.1 ∧ (p.1 ∪ p.2) \ A = p.2 := by
    have a := (mem_powersetCard.mp (mem_product.mp hp).1).1
    have b := (mem_powersetCard.mp (mem_product.mp hp).2).1
    constructor <;> ext x <;> simp only [mem_sdiff,mem_inter,mem_union] <;>
      have h := fun u : x ∈ p.1 => a u
      <;> have t := fun u : x ∈ p.2 => (mem_sdiff.mp (b u)).2
      <;> grind
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun u _ => (u ∩ A, u \ A)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨a,sa⟩ := mem_powersetCard.mp (mem_product.mp hp).1
    obtain ⟨b,sb⟩ := mem_powersetCard.mp (mem_product.mp hp).2
    have d := (subset_sdiff.mp b).2.symm.mono_left a
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (a.trans sub)
      (b.trans sdiff_subset),?_⟩,by rw [(cut hp).1,sa]⟩
    rw [card_union_of_disjoint d,sa,sb,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  · intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    obtain ⟨a,r⟩ := mem_powersetCard.mp hy
    have q := card_inter_add_card_sdiff y A
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,e⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff a (Subset.refl _),by change (y \ A).card = l-i; omega⟩⟩
  · intro p hp
    exact Prod.ext (cut hp).1 (cut hp).2
  · intro y _
    ext u
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto

def kernel (X A B : Finset α) (l : ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  ∑ y ∈ X.powersetCard l, f (y ∩ A).card (y ∩ B).card

theorem kernel_step (sub : Y ⊆ X) (a b : ℕ → ℕ)
    (ha : ∀ z ⊆ Y, (z ∩ A).card = a z.card)
    (hb : ∀ z ⊆ Y, (z ∩ B).card = b z.card)
    (l : ℕ) (f : ℕ → ℕ → ℤ) :
    kernel X A B l f =
      ∑ i ∈ range (l+1), (Y.card.choose i : ℤ) *
        kernel (X \ Y) A B (l-i) (fun x y => f (a i + x) (b i + y)) := by
  unfold kernel
  rw [split_sum sub]
  refine sum_congr rfl ?_
  intro i _
  rw [← card_powersetCard i Y, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro z hz
  obtain ⟨s,e⟩ := mem_powersetCard.mp hz
  refine sum_congr rfl ?_
  intro v hv
  have d := (subset_sdiff.mp (mem_powersetCard.mp hv).1).2.symm.mono_left s
  rw [union_inter_distrib_right,union_inter_distrib_right,
      card_union_of_disjoint (d.mono inter_subset_left inter_subset_left),
      card_union_of_disjoint (d.mono inter_subset_left inter_subset_left),ha z s,hb z s,e]

end Erdos1020.Slice
