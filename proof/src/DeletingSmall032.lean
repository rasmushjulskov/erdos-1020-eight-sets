import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c305 : multi 305 = true := by decide +kernel
theorem c306 : multi 306 = true := by decide +kernel
theorem c307 : multi 307 = true := by decide +kernel
theorem c316 : multi 316 = true := by decide +kernel
theorem c318 : multi 318 = true := by decide +kernel
def batchDeletingSmall032 : List Nat := [305, 306, 307, 316, 318]
theorem proofDeletingSmall032 : batchDeletingSmall032.all multi = true := by
  simp only [batchDeletingSmall032,List.all_cons,List.all_nil,Bool.and_self,c305,c306,c307,c316,c318]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall032
