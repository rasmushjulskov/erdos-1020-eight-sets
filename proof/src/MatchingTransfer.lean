import Eight1020
import Reduccion

/-! Compare the two matching definitions. The positivity assumption is needed
because a function from four labels could repeat an empty edge. -/
namespace Erdos1020.Eight
open EMC.U.Projection.Concrete.FromFinset Finset
variable {n r : ℕ} {F : Finset (Finset (Fin n))}

theorem matching_defs (k : ℕ) : HasMatching F k ↔ F.HasHypergraphMatching k := Iff.rfl

theorem overlap_iff (hr : 0 < r) (hu : ∀ a ∈ F, a.card = r) :
    overlaps F ↔ ¬ HasMatching F 4 := by
  constructor
  · rintro h ⟨M,sub,num,pair⟩
    let e := (Finset.equivFinOfCardEq num).symm
    obtain ⟨i,j,ne,p,u,v⟩ := h (fun i => (e i).val) (fun i => sub (e i).property)
    have diff : (e i).val ≠ (e j).val := fun eq => ne (e.injective (Subtype.ext eq))
    exact disjoint_left.mp (pair (e i).property (e j).property diff) u v
  · intro h g hg
    apply Classical.byContradiction
    intro no
    have inj : Function.Injective g := by
      intro i j eq
      apply Classical.byContradiction
      intro ne
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (g i).card by rw [hu _ (hg i)]; exact hr)
      exact no ⟨i,j,ne,p,hp,eq ▸ hp⟩
    apply h
    refine ⟨univ.image g,?_,?_,?_⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact hg i
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    · intro a ha b hb ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact disjoint_left.mpr fun {p} u v => no ⟨i,j,fun eq => ne (congrArg g eq),p,u,v⟩
end Erdos1020.Eight
#print axioms Erdos1020.Eight.matching_defs
#print axioms Erdos1020.Eight.overlap_iff
