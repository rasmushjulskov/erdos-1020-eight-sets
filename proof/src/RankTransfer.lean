import MatchingTransfer
import Ultimo

/-! No result outside the three finite certificates is assumed.
The first statement uses all legal families on 25 vertices. The other
two statements use only shifted families on 29 vertices. -/
namespace Erdos1020.Eight
open EMC.U.Projection.Concrete.FromFinset Finset Four Erdos1020Proof
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem cover_iff {n : ℕ} {F : Family n} : escapes F ↔ LargeCover F := by
  constructor
  · intro esc C h hits
    obtain ⟨a,ha,miss⟩ := esc C h
    exact hits a ha (disjoint_left.mpr fun {_} hx => miss _ hx)
  · intro large C h
    apply Classical.byContradiction
    intro no
    apply large C h
    intro a ha dis
    exact no ⟨a,ha,fun _ hx => disjoint_left.mp dis hx⟩

theorem six_of_value (bound : NontrivialValue 25 6 100947) : SixAt25 := by
  change IsGreatest {m : ℕ | ∃ F : Family 25,
      (∀ a ∈ F, a.card = 6) ∧ overlaps F ∧ escapes F ∧ F.card = m} 100947
  constructor
  · obtain ⟨F,L,c,eq⟩ := bound.2
    exact ⟨F,L.unif,(overlap_iff (by decide) L.unif).mpr L.free,cover_iff.mpr c,eq⟩
  · rintro b ⟨F,h,o,c,rfl⟩
    exact bound.1 F ⟨h,(overlap_iff (by decide) h).mp o⟩ (cover_iff.mp c)

/-- The pivot used in both grid certificates. The split is exhaustive
for any edge, so no numerical decoding assumption is required here. -/
def pivot : Edge 29 := face 29 2660582513570776187729954631707601103525993898835968

theorem seven_of_split
    (yes : ∀ {F : Family 29}, Game F 7 → pivot ∈ F → F.card ≤ 900928)
    (no : ∀ {F : Family 29}, Game F 7 → pivot ∉ F → (outs F).Nonempty → F.card ≤ 902979) :
    SevenAt29 := by
  have hn : 3 ≤ 29 := by decide
  have sz : star 29 7 = 902980 := by decide +kernel
  unfold SevenAt29
  rw [ceiling]
  constructor
  · obtain ⟨F,u,f,e⟩ := lowerStar hn 7
    exact ⟨F,u,(overlap_iff (by decide) u).mpr f,e.trans sz⟩
  · rintro b ⟨F,u,o,rfl⟩
    obtain ⟨G,eq,v,w,s⟩ :=
      exists_leftShifted_matchingFree F u ((overlap_iff (by decide) u).mp o)
    rw [← eq]
    have game : Game G 7 := ⟨by decide,s,v,w⟩
    by_cases h : pivot ∈ G
    · exact (yes game h).trans (by decide)
    by_cases ext : (outs G).Nonempty
    · exact (no game h ext).trans (by decide)
    have empty := Finset.not_nonempty_iff_eq_empty.mp ext
    rw [outs_eq v] at empty
    have le := card_le_card (sdiff_eq_empty_iff_subset.mp empty)
    rw [meet_count (segment_count hn),sz] at le
    exact le

end Erdos1020.Eight
#print axioms Erdos1020.Eight.six_of_value
#print axioms Erdos1020.Eight.seven_of_split
