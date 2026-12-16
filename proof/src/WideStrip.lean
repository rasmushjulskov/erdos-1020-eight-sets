import ExteriorStep

/-!
A wide family of exteriors fills a small complete layer after shifting.
The counting argument is a union bound over the possible common pieces.
-/
namespace Erdos1020.Exterior
open Finset Four Four.Next Erdos1020Proof
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n k : ℕ} {F : Family n} {a b : Edge n}

def sparseLimit (n k : ℕ) := (k+1) * (n-3-k).choose 3

theorem narrow (g : Game F (k+3)) (room : k+4 ≤ n)
    (all : ∀ a ∈ outs F, k ≤ (a ∩ strip n (k+4)).card) :
    (outs F).card ≤ sparseLimit n k := by
  let X := strip n (k+4)
  let V := (univ : Edge n) \ segment n 3
  have xs : X.card = k+1 := (strip_count (by omega) room).trans (by omega)
  have vs : V.card = n-3 := by
    rw [show V = univ \ segment n 3 from rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,segment_count (by omega : 3 ≤ n)]
  let ext (p : Edge n) := ((V \ p).powersetCard 3).image (fun q => p ∪ q)
  let pieces := X.powersetCard k
  have sub : outs F ⊆ pieces.biUnion ext := by
    intro A h
    obtain ⟨p,hp,sp⟩ := exists_subset_card_eq (all A h)
    have pa := hp.trans inter_subset_left
    have hm := mem_filter.mp h
    have av : A ⊆ V := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (outside_avoids _ hm.2) hx⟩
    refine mem_biUnion.mpr ⟨p,mem_powersetCard.mpr ⟨hp.trans inter_subset_right,sp⟩,
      mem_image.mpr ⟨A \ p,mem_powersetCard.mpr ⟨sdiff_subset_sdiff av Subset.rfl,?_⟩,?_⟩⟩
    · rw [card_sdiff_of_subset pa,g.uniform _ hm.1,sp]
      omega
    · rw [union_comm,sdiff_union_of_subset pa]
  have count (p : Edge n) (hp : p ∈ pieces) : (ext p).card ≤ (n-3-k).choose 3 := by
    obtain ⟨pX,sz⟩ := mem_powersetCard.mp hp
    have pv : p ⊆ V := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (pX hx)).2⟩
    refine card_image_le.trans ?_
    rw [card_powersetCard,card_sdiff_of_subset pv,vs,sz]
  have h := (card_le_card sub).trans (card_biUnion_le_card_mul pieces ext _ count)
  rw [show pieces.card = k+1 by rw [show pieces = X.powersetCard k from rfl,
    card_powersetCard,xs,Nat.choose_succ_self_right]] at h
  exact h

theorem force_strip (g : Game F (k+3)) (room : k+8 ≤ n) (ha : a ∈ outs F)
    (few : (a ∩ strip n (k+4)).card < k)
    (inc : strip n (k+2) ⊆ b) (sub : b ⊆ strip n (k+8)) (sz : b.card = k+3) :
    b ∈ F := by
  obtain ⟨ma,ext⟩ := mem_filter.mp ha
  have sa := g.uniform a ma
  have lo := (empty_prefix a 3).mp ext
  apply move_earlier g.sh a b ma (sa.trans sz.symm)
  intro t ht
  by_cases small : t ≤ k+2
  · apply card_le_card
    intro x h
    obtain ⟨m,l⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨inc (strip_mem.mpr ⟨lo _ m,l.trans_le small⟩),l⟩
  by_cases early : t ≤ k+4
  · have u : cut a t ⊆ a ∩ strip n (k+4) := by
      intro x h
      obtain ⟨m,l⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨m,strip_mem.mpr ⟨lo _ m,l.trans_le early⟩⟩
    have v : strip n (k+2) ⊆ cut b t := fun x h =>
      mem_filter.mpr ⟨inc h,lt_trans (strip_mem.mp h).2 (Nat.lt_of_not_ge small)⟩
    have w := card_le_card v
    rw [strip_count (by omega) (by omega)] at w
    have := card_le_card u
    unfold occ
    omega
  by_cases late : k+8 ≤ t
  · have u : b ⊆ segment n t := fun _ h =>
      segment_mem.mpr ((strip_mem.mp (sub h)).2.trans_le late)
    rw [(occ_subset _).mpr u,sz]
    exact (occ_cap a t).trans sa.le
  have u : cut a t ⊆ (a ∩ strip n (k+4)) ∪ (segment n t \ segment n (k+4)) := by
    intro x h
    obtain ⟨m,l⟩ := mem_filter.mp h
    by_cases v : x.val < k+4
    · exact mem_union_left _ (mem_inter.mpr ⟨m,strip_mem.mpr ⟨lo _ m,v⟩⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨segment_mem.mpr l,mt segment_mem.mp v⟩)
  have c := (card_le_card u).trans (card_union_le _ _)
  have first : segment n (k+4) ⊆ segment n t := fun _ h =>
    segment_mem.mpr ((segment_mem.mp h).trans (by omega))
  rw [card_sdiff_of_subset first,segment_count ht,segment_count (by omega : k+4 ≤ n)] at c
  have all : b ∪ segment n t ⊆ segment n (k+8) := union_subset
    (sub.trans sdiff_subset) (fun _ h => segment_mem.mpr ((segment_mem.mp h).trans (by omega)))
  have d := card_le_card all
  rw [segment_count room] at d
  have e := card_union_add_card_inter b (segment n t)
  rw [sz,segment_count ht] at e
  unfold occ
  rw [show cut b t = b ∩ segment n t by ext x; simp [cut,segment_mem]]
  omega

/-- All deletions of two of the final six points occur. -/
theorem six_witnesses (g : Game F (k+3)) (pos : 1 ≤ k) (room : k+8 ≤ n)
    (wide : sparseLimit n k < (outs F).card) :
    ∃ J ⊆ strip n (k+8), J.card = 6 ∧
      ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ((strip n (k+8)).erase x).erase y ∈ F := by
  have aux : ¬ (∀ a ∈ outs F, k ≤ (a ∩ strip n (k+4)).card) :=
    fun h => (Nat.not_le_of_lt wide) (narrow g (by omega) h)
  push Not at aux
  obtain ⟨a,ma,few⟩ := aux
  let K := strip n (k+8)
  let Z := strip n (k+2)
  have sub : Z ⊆ K := fun _ h =>
    strip_mem.mpr ⟨(strip_mem.mp h).1,(strip_mem.mp h).2.trans (by omega)⟩
  have ks : K.card = k+5 := (strip_count (by omega) room).trans (by omega)
  have zs : Z.card = k-1 := (strip_count (by omega) (by omega)).trans (by omega)
  refine ⟨K \ Z,sdiff_subset,by rw [card_sdiff_of_subset sub,ks,zs]; omega,?_⟩
  intro x hx y hy ne
  obtain ⟨xk,xz⟩ := mem_sdiff.mp hx
  obtain ⟨yk,yz⟩ := mem_sdiff.mp hy
  apply force_strip g room ma few _ ((erase_subset y _).trans (erase_subset x K))
  · rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,yk⟩),card_erase_of_mem xk,ks]
    omega
  · intro z hz
    exact mem_erase.mpr ⟨fun h => yz (h ▸ hz),mem_erase.mpr ⟨fun h => xz (h ▸ hz),sub hz⟩⟩

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.six_witnesses
