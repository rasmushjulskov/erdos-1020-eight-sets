import WideStrip
import ProfileOrbit

/-! A shifted family with many members outside its first three labels
contains a whole collection of witnesses. The first bound counts the
complementary class exactly by its occupations in three blocks. -/
namespace Erdos1020.Block
open Finset Four Four.Next Erdos1020Proof Exterior
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n r a u : ℕ} {F : Family n} {A B : Edge n}

def zone (n t : ℕ) (x : Fin n) : Fin 3 :=
  if x.val < 3 then 0 else if x.val < t then 1 else 2

def densePrefix (n r a u : ℕ) : ℕ :=
  ∑ p ∈ plans 3 r, volume (prof (zone n (3+a+u)) univ) p *
    if p 0 = 0 ∧ a < p 1 then 1 else 0

theorem few_early (G : Game F r) (large : densePrefix n r a u < (outs F).card) :
    ∃ A ∈ outs F, (A ∩ strip n (3+a+u)).card ≤ a := by
  by_contra! h
  let C := zone n (3+a+u)
  let f (p : Profile 3) : ℕ := if p 0 = 0 ∧ a < p 1 then 1 else 0
  have sub : outs F ⊆ (univ : Edge n).powersetCard r := fun A m =>
    mem_powersetCard.mpr ⟨subset_univ A,G.uniform _ (mem_filter.mp m).1⟩
  have eq (A) (m : A ∈ outs F) : f (prof C A) = 1 := by
    have e : part C A 0 = cut A 3 := by
      ext x
      simp only [part_mem,cut,mem_filter,C,zone]
      split_ifs <;> simp <;> omega
    have g : part C A 1 = A ∩ strip n (3+a+u) := by
      ext x
      simp only [part_mem,mem_inter,strip_mem,C,zone]
      split_ifs <;> simp <;> omega
    apply ite_eq_left
    unfold prof
    rw [e,g]
    exact ⟨(mem_filter.mp m).2,h A m⟩
  apply large.not_ge
  calc
    (outs F).card = ∑ A ∈ outs F, f (prof C A) := (sum_const_nat eq).trans (Nat.mul_one _) |>.symm
    _ ≤ ∑ A ∈ (univ : Edge n).powersetCard r, f (prof C A) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = densePrefix n r a u := by_profile C _ f

def Filled (F : Family n) (r a u : ℕ) : Prop :=
  ∀ B : Edge n, strip n (3+a) ⊆ B → B ⊆ strip n (3+r+u) → B.card = r → B ∈ F

theorem fills (G : Game F r) (le : a ≤ r) (room : 3+r+u ≤ n)
    (large : densePrefix n r a u < (outs F).card) : Filled F r a u := by
  obtain ⟨A,m,few⟩ := few_early G large
  obtain ⟨ma,ext⟩ := mem_filter.mp m
  have sa := G.uniform A ma
  have lo := (empty_prefix A 3).mp ext
  intro B inc sub sz
  apply move_earlier G.sh A B ma (sa.trans sz.symm)
  intro t ht
  by_cases small : t ≤ 3+a
  · apply card_le_card
    intro x h
    obtain ⟨m,l⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨inc (strip_mem.mpr ⟨lo _ m,l.trans_le small⟩),l⟩
  by_cases early : t ≤ 3+a+u
  · have v : cut A t ⊆ A ∩ strip n (3+a+u) := by
      intro x h
      obtain ⟨m,l⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨m,strip_mem.mpr ⟨lo _ m,l.trans_le early⟩⟩
    have w : strip n (3+a) ⊆ cut B t := fun x h =>
      mem_filter.mpr ⟨inc h,lt_trans (strip_mem.mp h).2 (Nat.lt_of_not_ge small)⟩
    have z := card_le_card w
    rw [strip_count (by omega) (by omega)] at z
    have := card_le_card v
    unfold occ
    omega
  by_cases late : 3+r+u ≤ t
  · have v : B ⊆ segment n t := fun _ h =>
      segment_mem.mpr ((strip_mem.mp (sub h)).2.trans_le late)
    rw [(occ_subset _).mpr v,sz]
    exact (occ_cap A t).trans sa.le
  have v : cut A t ⊆ (A ∩ strip n (3+a+u)) ∪ (segment n t \ segment n (3+a+u)) := by
    intro x h
    obtain ⟨m,l⟩ := mem_filter.mp h
    by_cases q : x.val < 3+a+u
    · exact mem_union_left _ (mem_inter.mpr ⟨m,strip_mem.mpr ⟨lo _ m,q⟩⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨segment_mem.mpr l,mt segment_mem.mp q⟩)
  have c := (card_le_card v).trans (card_union_le _ _)
  have first : segment n (3+a+u) ⊆ segment n t := fun _ h =>
    segment_mem.mpr ((segment_mem.mp h).trans (by omega))
  rw [card_sdiff_of_subset first,segment_count ht,segment_count (by omega : 3+a+u ≤ n)] at c
  have all : B ∪ segment n t ⊆ segment n (3+r+u) := union_subset
    (sub.trans sdiff_subset) (fun _ h => segment_mem.mpr ((segment_mem.mp h).trans (by omega)))
  have d := card_le_card all
  rw [segment_count room] at d
  have e := card_union_add_card_inter B (segment n t)
  rw [sz,segment_count ht] at e
  unfold occ
  rw [show cut B t = B ∩ segment n t by ext x; simp [cut,segment_mem]]
  omega

end Erdos1020.Block
#print axioms Erdos1020.Block.fills
