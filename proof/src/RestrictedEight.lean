import ExteriorTable
import ThresholdLayers

/-!
Sharp size and rigidity for families with no three-point transversal.
The inputs at ranks six and seven are discharged in CertifiedRanks.
-/
namespace Erdos1020.Exterior
open Finset Four Four.Next Erdos1020Proof
open EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {F : Family n}

theorem exact_range (six : SixAt25) (seven : SevenAt29) (hn : 36 ≤ n) :
    ∃ d, ManyGap n 8 d ∧ d ≤ (n-12).choose 6 := by
  by_cases t : n = 36
  · subst n
    exact ⟨_,pair8_36 six seven,by decide +kernel⟩
  by_cases a : n = 37
  · subst n
    exact ⟨_,pair8_37 six seven,by decide +kernel⟩
  by_cases b : n = 38
  · subst n
    exact ⟨_,pair8_38 six seven,by decide +kernel⟩
  exact ⟨_,eight_later six seven n (by omega),
    Nat.le_trans (by decide +kernel : 39 ≤ Nat.choose 27 6)
      (Nat.choose_le_choose 6 (by omega : 27 ≤ n-12))⟩

theorem sharp (six : SixAt25) (seven : SevenAt29) (hn : 36 ≤ n) :
    NontrivialValue n 8 (hmBound n 8) ∧ Classification n 8 := by
  obtain ⟨d,h,c⟩ := exact_range six seven hn
  have p := exact_hm (k:=7) (by decide) (by omega)
    (ceiling_of_many (k:=7) (by omega) le_rfl h c)
  exact ⟨p,mixed_types (by decide) (by omega) (by omega) p
    (form_of_many (k:=7) (by decide) (by omega) le_rfl h c)⟩

theorem uncovered_iff (hn : 3 ≤ n) :
    Eight.Uncovered F ↔ Legal F 8 ∧ LargeCover F := by
  rw [large_iff_no_cover hn]
  exact ⟨fun ⟨u,f,h⟩ => ⟨⟨u,f⟩,h⟩,fun ⟨L,h⟩ => ⟨L.unif,L.free,h⟩⟩

theorem value (six : SixAt25) (seven : SevenAt29) (hn : 36 ≤ n) :
    IsGreatest {m : ℕ | ∃ F : Family n, Eight.Uncovered F ∧ F.card = m}
      (Eight.starSize n + 1 - (n-11).choose 7) := by
  have v := (sharp six seven hn).1
  constructor
  · obtain ⟨F,L,C,q⟩ := v.2
    exact ⟨F,(uncovered_iff (by omega)).mpr ⟨L,C⟩,q⟩
  · rintro b ⟨F,u,rfl⟩
    obtain ⟨L,C⟩ := (uncovered_iff (by omega)).mp u
    exact v.1 F L C

theorem equality (six : SixAt25) (seven : SevenAt29) (hn : 36 ≤ n) :
    Eight.Uncovered F ∧ F.card = Eight.starSize n + 1 - (n-11).choose 7 ↔ Mixed F 8 := by
  have models : Models F 8 = Mixed F 8 := by
    unfold Models
    split_ifs <;> first | rfl | omega
  have exp : expected n 8 = hmBound n 8 := by
    unfold expected
    split_ifs <;> first | rfl | omega
  rw [uncovered_iff (by omega),← models]
  change (Legal F 8 ∧ LargeCover F) ∧ F.card = hmBound n 8 ↔ Models F 8
  rw [← exp]
  constructor
  · rintro ⟨⟨L,C⟩,h⟩
    exact ((sharp six seven hn).2 F L C).mp h
  · intro hm
    obtain ⟨L,C,q⟩ := admissible_model (by decide : 3 ≤ 8) (by omega) hm
    exact ⟨⟨L,C⟩,q⟩

/-- Guaranteed number of layers accounted for by triple stars. -/
def bound (n : ℕ) :=
  if n = 33 then 474 else if n = 34 then 112101 else if n = 35 then 274870
  else (n-11).choose 7 - 1

theorem omit_eight (six : SixAt25) (seven : SevenAt29) (hn : 33 ≤ n) :
    ∃ e, Omit n 8 11 e ∧ bound n + e = (n-11).choose 7 := by
  by_cases a : n = 33
  · subst n
    exact ⟨170070,single_or_many (k:=7) (by decide) (eight_start six seven)
      (by decide +kernel) (by decide),by decide +kernel⟩
  by_cases b : n = 34
  · subst n
    exact ⟨133056,single_or_many (k:=7) (by decide) (pair8_34 six seven)
      (by decide +kernel) (by decide),by decide +kernel⟩
  by_cases c : n = 35
  · subst n
    exact ⟨71234,single_or_many (k:=7) (by decide) (pair8_35 six seven)
      (by decide +kernel) (by decide),by decide +kernel⟩
  obtain ⟨d,h,l⟩ := exact_range six seven (by omega : 36 ≤ n)
  refine ⟨1,ceiling_of_many (k:=7) (by omega) le_rfl h l,?_⟩
  simp only [bound,ite_eq_right a,ite_eq_right b,ite_eq_right c]
  have := Nat.choose_pos (by omega : 7 ≤ n-11)
  omega

theorem deficit (six : SixAt25) (seven : SevenAt29) (hn : 33 ≤ n)
    (u : Eight.Uncovered F) : F.card + bound n ≤ Eight.starSize n := by
  obtain ⟨L,C⟩ := (uncovered_iff (by omega)).mp u
  obtain ⟨G,sz,g,o⟩ := shifted_nontrivial (by omega) (by decide) L C
  obtain ⟨e,om,h⟩ := omit_eight six seven hn
  have cap : G.card + (n-11).choose 7 ≤ Eight.starSize n + e := om G g o
  omega

theorem starts (six : SixAt25) (seven : SevenAt29) (hn : 33 ≤ n) :
    bound n ≤ Eight.firstLoss n := by
  obtain ⟨F,u,h⟩ := Eight.first_achieved hn
  have v := deficit six seven hn u
  omega

theorem first (six : SixAt25) (seven : SevenAt29) (hn : 36 ≤ n) :
    Eight.firstLoss n = (n-11).choose 7 - 1 := by
  have a := starts six seven (by omega : 33 ≤ n)
  refine le_antisymm (Eight.first_le (by omega) (Eight.achieved_example (by omega))) ?_
  unfold bound at a
  split_ifs at a <;> omega

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.value
#print axioms Erdos1020.Exterior.equality
#print axioms Erdos1020.Exterior.deficit
#print axioms Erdos1020.Exterior.first
