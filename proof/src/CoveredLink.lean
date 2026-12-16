import LinkTriple
import ThreeColors

/-! If the link has a three-point cover, fix a deletion edge e missing
the cover. The link must miss a full row of the triple star. This estimate
is uniform in the rank and does not assume the matching conjecture. -/
namespace Erdos1020.FourBounds
open Finset Four
variable {n k v : ℕ} {H : Family n} {T e : Edge n}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def blanks (H : Family n) (p : Fin v ↪ Fin n) (k : ℕ) (i : Fin n) : Family v :=
  ((univ : Edge v).powersetCard k).filter (fun a => insert i (a.map p) ∉ H)

theorem covered_row (ht : T.card = 3) (inc : H ⊆ meetFamily T (k+1))
    (de : Disjoint T e) (avoid : AvoidsThree H e)
    (room : 3*k ≤ n - (3+e.card)) :
    H.card + (n-(3+e.card)).choose k ≤ star n (k+1) := by
  let V := (univ : Edge n) \ (T ∪ e)
  let m := n - (3+e.card)
  have vs : V.card = m := by
    rw [show V = univ \ (T ∪ e) by rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,card_union_of_disjoint de,ht]
  let p : Fin m ↪ Fin n := (equivFinOfCardEq vs).symm.toEmbedding.trans
    (Function.Embedding.subtype (fun x => x ∈ V))
  have outside {a : Edge m} : Disjoint (a.map p) (T ∪ e) := by
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    have h : p i ∈ V := ((equivFinOfCardEq vs).symm i).property
    exact (mem_sdiff.mp h).2
  have notin {a : Edge m} {i : Fin n} (hi : i ∈ T) : i ∉ a.map p :=
    fun h => disjoint_left.mp outside h (mem_union_left _ hi)
  let ext (i : Fin n) (a : Edge m) := insert i (a.map p)
  have ext_de {a : Edge m} {i : Fin n} (hi : i ∈ T) : Disjoint (ext i a) e :=
    disjoint_insert_left.mpr ⟨disjoint_left.mp de hi,(disjoint_union_right.mp outside).2⟩
  have ext_sep {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T) (ne : i ≠ j) {a b : Edge m}
      (dis : Disjoint a b) : Disjoint (ext i a) (ext j b) :=
    disjoint_insert_left.mpr ⟨fun h => (mem_insert.mp h).elim ne (notin hi),
      disjoint_insert_right.mpr ⟨notin hj,(disjoint_map _).mpr dis⟩⟩
  let bad := blanks H p k
  have sz (i : Fin n) : ∀ a ∈ bad i, a.card = k :=
    fun _ ha => (mem_powersetCard.mp (mem_filter.mp ha).1).2
  have classify {i : Fin n} {a : Edge m} (ha : a.card = k) (miss : a ∉ bad i) : ext i a ∈ H :=
    Classical.byContradiction fun h => miss
      (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ha⟩,h⟩)
  let rows (i : Fin n) := (bad i).image (ext i)
  have row_count {i} (hi : i ∈ T) : (rows i).card = (bad i).card := by
    apply card_image_of_injective
    intro a b eq
    have h := congrArg (fun s : Edge n => s.erase i) eq
    simp only [ext,erase_insert (notin hi)] at h
    exact map_injective p h
  have rows_dis {i j} (hi : i ∈ T) (ne : i ≠ j) : Disjoint (rows i) (rows j) := by
    apply disjoint_left.mpr
    intro f h g
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,eq⟩ := mem_image.mp g
    have w : i ∈ ext j b := eq.symm ▸ (show i ∈ ext i a from mem_insert_self _ _)
    exact (mem_insert.mp w).elim ne (notin hi)
  have lies {i} (hi : i ∈ T) : rows i ⊆ meetFamily T (k+1) \ H := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    refine mem_sdiff.mpr ⟨meet_mem.mpr ⟨?_,fun d => disjoint_left.mp d (mem_insert_self _ _) hi⟩,
      (mem_filter.mp ha).2⟩
    change (insert i (a.map p)).card = k+1
    rw [card_insert_of_notMem (notin hi),card_map,sz i a ha]
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp ht
  have tx : x ∈ T := by simp [eq]
  have ty : y ∈ T := by simp [eq]
  have tz : z ∈ T := by simp [eq]
  have d1 := rows_dis tx xy
  have d2 : Disjoint (rows x ∪ rows y) (rows z) :=
    disjoint_union_left.mpr ⟨rows_dis tx xz,rows_dis ty yz⟩
  have lower : m.choose k ≤ (bad x).card + (bad y).card + (bad z).card := by
    apply three_colours room _ _ _ (sz x) (sz y) (sz z)
    intro a b c ka kb kc ab ac bc
    by_contra fail
    simp only [not_or] at fail
    exact avoid _ (classify ka fail.1) _ (classify kb fail.2.1) _ (classify kc fail.2.2)
      (ext_sep tx ty xy ab) (ext_sep tx tz xz ac) (ext_sep ty tz yz bc)
      (ext_de tx) (ext_de ty) (ext_de tz)
  have le := card_le_card (union_subset (union_subset (lies tx) (lies ty)) (lies tz))
  rw [card_union_of_disjoint d2,card_union_of_disjoint d1,
    row_count tx,row_count ty,row_count tz] at le
  have zc := card_sdiff_add_card_eq_card inc
  rw [meet_count ht] at zc
  change H.card + m.choose k ≤ star n (k+1)
  omega

end Erdos1020.FourBounds
#print axioms Erdos1020.FourBounds.covered_row
