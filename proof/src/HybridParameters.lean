import RestrictedEight

/-!
Recover all three parameters of a mixed family from its sets. For example,
the two special points are exactly the points whose entire star is present.
A two-point test then recovers the marked point. This avoids quotienting the
parameter space by permutations in the count of labelled families.
-/
namespace Erdos1020.Enumeration
open Finset Four
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n r : ℕ} {L E A B L' E' : Edge n} {c x y : Fin n}

theorem size_seed (hr : 4 ≤ r) (s : Seeds L c E r) : E.card = r :=
  s.size.resolve_right (by omega)

/-- A set of one or two points which fails both intersection tests has
a rank-r completion outside the family. -/
theorem avoiding_extension (hr : 4 ≤ r) (hn : 2*r+3 ≤ n) (s : Seeds L c E r)
    (small : A.card ≤ 2) (miss : Disjoint A L) (fail : c ∉ A ∨ Disjoint A E) :
    ∃ B : Edge n, A ⊆ B ∧ B.card = r ∧ B ∉ hybrid L c E r := by
  let U := (E ∪ insert c L) \ A
  have room : U.card ≤ r+3 := by
    refine le_trans (card_le_card sdiff_subset) ?_
    have h := card_union_le E (insert c L)
    rw [size_seed hr s,s.three] at h
    exact h
  obtain ⟨B,inc,dis,sz⟩ := grow (r:=r) (A:=A) (U:=U)
    (by omega) disjoint_sdiff (by omega)
  have old {z : Fin n} (hz : z ∈ B) (p : z ∈ E ∪ insert c L) : z ∈ A := by
    by_contra no
    exact disjoint_left.mp dis hz (mem_sdiff.mpr ⟨p,no⟩)
  refine ⟨B,inc,sz,?_⟩
  intro b
  rcases (hybrid_mem.mp b).2 with h|⟨hc,he⟩|sub
  · obtain ⟨z,hz,hl⟩ := not_disjoint_iff.mp h
    exact disjoint_left.mp miss (old hz (mem_union_right _ (mem_insert_of_mem hl))) hl
  · obtain ⟨z,hz,ze⟩ := not_disjoint_iff.mp he
    rcases fail with no|d
    · exact no (old hc (mem_union_right _ (mem_insert_self _ _)))
    · exact disjoint_left.mp d (old hz (mem_union_left _ ze)) ze
  · have m : E ⊆ A := fun _ h => old (sub h) (mem_union_left _ h)
    have z := card_le_card m
    rw [size_seed hr s] at z
    omega

theorem all_through (hr : 4 ≤ r) (hn : 2*r+3 ≤ n) (s : Seeds L c E r) :
    (∀ B : Edge n, B.card = r → x ∈ B → B ∈ hybrid L c E r) ↔ x ∈ L := by
  constructor
  · intro h
    by_contra no
    have fail : c ∉ ({x} : Edge n) ∨ Disjoint ({x} : Edge n) E := by
      by_cases eq : c = x
      · subst x
        exact Or.inr (by simpa using s.ce)
      · exact Or.inl (by simpa using eq)
    obtain ⟨B,inc,sz,abs⟩ := avoiding_extension hr hn s (by simp : ({x} : Edge n).card ≤ 2)
      (by simpa using no) fail
    exact abs (h B sz (inc (mem_singleton_self _)))
  · intro hx B sz h
    exact hybrid_mem.mpr ⟨sz,Or.inl (fun d => disjoint_left.mp d h hx)⟩

theorem parameters (hr : 4 ≤ r) (hn : 2*r+3 ≤ n) (s : Seeds L x E r) (t : Seeds L' y E' r)
    (eq : hybrid L x E r = hybrid L' y E' r) : L = L' ∧ x = y ∧ E = E' := by
  have l : L = L' := by
    ext z
    rw [← all_through hr hn s,← all_through hr hn t,eq]
  subst L'
  have marked : x = y := by
    by_contra diff
    have pos : 0 < (E.erase y).card := by
      by_cases hy : y ∈ E
      · rw [card_erase_of_mem hy,size_seed hr s]
        omega
      · rw [erase_eq_of_notMem hy,size_seed hr s]
        omega
    obtain ⟨z,hz⟩ := card_pos.mp pos
    obtain ⟨ne,ze⟩ := mem_erase.mp hz
    have miss : Disjoint ({x,z} : Edge n) L := by
      simp [s.separate,disjoint_left.mp s.el ze]
    have no : y ∉ ({x,z} : Edge n) := by simp [Ne.symm diff,ne.symm]
    have sm : ({x,z} : Edge n).card ≤ 2 := by
      simpa using card_insert_le x ({z} : Edge n)
    obtain ⟨B,sub,sz,abs⟩ := avoiding_extension hr hn t sm miss (Or.inl no)
    apply abs
    rw [← eq]
    exact hybrid_mem.mpr ⟨sz,Or.inr (Or.inl ⟨sub (by simp),
      fun d => disjoint_left.mp d (sub (by simp : z ∈ ({x,z} : Edge n))) ze⟩)⟩
  subst y
  have he : E ∈ hybrid L x E' r := by
    rw [← eq]
    exact hybrid_mem.mpr ⟨size_seed hr s,Or.inr (Or.inr (Subset.refl _))⟩
  have sub : E' ⊆ E := by
    rcases (hybrid_mem.mp he).2 with h|⟨h,_⟩|u
    · exact (h s.el).elim
    · exact (s.ce h).elim
    · exact u
  exact ⟨rfl,rfl,(eq_of_subset_of_card_le sub (by rw [size_seed hr s,size_seed hr t])).symm⟩

end Erdos1020.Enumeration
#print axioms Erdos1020.Enumeration.parameters
