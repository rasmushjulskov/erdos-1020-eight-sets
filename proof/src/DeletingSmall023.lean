import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c244 : multi 244 = true := by decide +kernel
theorem c245 : multi 245 = true := by decide +kernel
theorem c246 : multi 246 = true := by decide +kernel
theorem c247 : multi 247 = true := by decide +kernel
theorem c248 : multi 248 = true := by decide +kernel
def batchDeletingSmall023 : List Nat := [244, 245, 246, 247, 248]
theorem proofDeletingSmall023 : batchDeletingSmall023.all multi = true := by
  simp only [batchDeletingSmall023,List.all_cons,List.all_nil,Bool.and_self,c244,c245,c246,c247,c248]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall023
