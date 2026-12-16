import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c333 : multi 333 = true := by decide +kernel
theorem c334 : multi 334 = true := by decide +kernel
theorem c338 : multi 338 = true := by decide +kernel
theorem c339 : multi 339 = true := by decide +kernel
theorem c340 : multi 340 = true := by decide +kernel
def batchDeletingSmall035 : List Nat := [333, 334, 338, 339, 340]
theorem proofDeletingSmall035 : batchDeletingSmall035.all multi = true := by
  simp only [batchDeletingSmall035,List.all_cons,List.all_nil,Bool.and_self,c333,c334,c338,c339,c340]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall035
