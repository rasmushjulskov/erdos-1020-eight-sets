import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c53 : multi 53 = true := by decide +kernel
theorem c54 : multi 54 = true := by decide +kernel
theorem c55 : multi 55 = true := by decide +kernel
theorem c56 : multi 56 = true := by decide +kernel
theorem c61 : multi 61 = true := by decide +kernel
def batchDeletingSmall012 : List Nat := [53, 54, 55, 56, 61]
theorem proofDeletingSmall012 : batchDeletingSmall012.all multi = true := by
  simp only [batchDeletingSmall012,List.all_cons,List.all_nil,Bool.and_self,c53,c54,c55,c56,c61]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall012
