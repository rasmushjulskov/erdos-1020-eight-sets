import Eight1020

/-! Express every equality case and the quantitative bound using
finite sets of vertices and the reference matching predicate. -/
namespace Erdos1020.Eight
open EMC EMC.U.Projection.Concrete EMC.U.Projection.Concrete.FromFinset Finset
variable {n : ℕ} {F : Finset (Finset (Fin n))}

def OptimalFamily (F : Finset (Finset (Fin n))) : Prop :=
  if n ≤ 31 then ∀ a, a ∈ F ↔ a.card = 8
  else if n = 32 then ∃ j : Fin n, ∀ a, a ∈ F ↔ a.card = 8 ∧ j ∉ a
  else ∃ T : Finset (Fin n), T.card = 3 ∧ ∀ a, a ∈ F ↔ a.card = 8 ∧ ¬ Disjoint a T

theorem mem_system (a : Finset (Fin n)) : system F (predicate a) ↔ a ∈ F := by
  rw [system,forth]

theorem translated : Sets.Extremizers n (system F) ↔ OptimalFamily F := by
  by_cases hn : n ≤ 31
  · simp only [Sets.Extremizers,OptimalFamily,ite_eq_left hn]
    constructor
    · intro h a
      rw [← mem_system,h,Sets.complete,count_pred]
    · intro h
      funext a
      apply propext
      rw [system,h,count_group,Sets.complete]
  by_cases eq : n = 32
  · subst n
    simp only [Sets.Extremizers,OptimalFamily,ite_eq_right hn]
    constructor
    · rintro ⟨j,h⟩
      refine ⟨j,fun a => ?_⟩
      rw [← mem_system,h,Sets.avoidsPoint,count_pred]
      rfl
    · rintro ⟨j,h⟩
      refine ⟨j,?_⟩
      funext a
      apply propext
      simp only [system,h,count_group,point,Sets.avoidsPoint]
  simp only [Sets.Extremizers,OptimalFamily,ite_eq_right hn,dite_eq_right eq,ite_eq_right eq]
  constructor
  · rintro ⟨T,sz,h⟩
    refine ⟨group T,(count_group T).trans sz,fun a => ?_⟩
    rw [← mem_system,h,Sets.tripleStar,count_pred]
    simp only [Finset.not_disjoint_iff,point,predicate]
  · rintro ⟨T,sz,h⟩
    refine ⟨predicate T,(count_pred T).trans sz,?_⟩
    funext a
    apply propext
    simp only [system,h,count_group,Finset.not_disjoint_iff,point,Sets.tripleStar,predicate]

theorem equality_of_classification (hc : Sets.Classified n)
    (hu : ∀ a ∈ F, a.card = 8) (hf : ¬ F.HasHypergraphMatching 4) :
    F.card = Erdos1020.f n 8 4 ↔ OptimalFamily F := by
  have he := hc.2 _ (uniform hu) (no_four ((matching_iff hu).mpr hf))
  rw [number hu,value_eq] at he
  rw [supremum_eq (optimum hc)]
  exact he.trans translated

theorem no_cover_transfer
    (nc : ∀ T : Finset (Fin n), T.card = 3 → ∃ a ∈ F, Disjoint a T) :
    ¬ Sets.ThreeCover (system F) := by
  rintro ⟨t,c,h⟩
  obtain ⟨a,ha,dis⟩ := nc (group t) ((count_group t).trans c)
  obtain ⟨x,hx,ht⟩ := h (predicate a) ((mem_system a).mpr ha)
  exact Finset.disjoint_left.mp dis hx (point.mpr ht)

theorem deficit_of_bounds (six : General.Critical.Bound6) (seven : General.Critical.Bound7)
    (hn : 33 ≤ n) (hu : ∀ a ∈ F, a.card = 8) (hf : ¬ F.HasHypergraphMatching 4)
    (nc : ∀ T : Finset (Fin n), T.card = 3 → ∃ a ∈ F, Disjoint a T) :
    F.card + min ((n-18).choose 7) (474 + (n-33)*71510) ≤ n.choose 8 - (n-3).choose 8 := by
  have h := Blocks.uncovered six seven hn (uniform hu)
    (no_four ((matching_iff hu).mpr hf)) (no_cover_transfer nc)
  simpa only [number hu,General.B,binom_eq] using h

end Erdos1020.Eight
#print axioms Erdos1020.Eight.translated
#print axioms Erdos1020.Eight.equality_of_classification
#print axioms Erdos1020.Eight.deficit_of_bounds
