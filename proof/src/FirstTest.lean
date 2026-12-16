import FirstCounts
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
def quick (i : Nat) :=
  if i < 769 then
    validFirst 6 (sixAt i) && byFirst 6 (sixAt i) == histogram i
  else
    validFirst 7 (sevenAt i) && byFirst 7 (sevenAt i) == histogram i

theorem quick_sound (order : codes layout 8 = keys) {i : Nat} (h : quick i = true) :
    matchesMap i = true := by
  apply beq_iff_eq.mpr
  unfold quick at h
  split at h
  · rename_i hi
    obtain ⟨v,e⟩ := Bool.and_eq_true_iff.mp h
    rw [ite_eq_left hi,byFirst_ok order (six_valid _) v,eq_of_beq e]
  · rename_i hi
    obtain ⟨v,e⟩ := Bool.and_eq_true_iff.mp h
    rw [ite_eq_right hi,byFirst_ok order (seven_valid _) v,eq_of_beq e]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.quick_sound
