import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c355 : multi 355 = true := by decide +kernel
theorem c356 : multi 356 = true := by decide +kernel
theorem c357 : multi 357 = true := by decide +kernel
theorem c358 : multi 358 = true := by decide +kernel
theorem c359 : multi 359 = true := by decide +kernel
def batchDeletingSmall038 : List Nat := [355, 356, 357, 358, 359]
theorem proofDeletingSmall038 : batchDeletingSmall038.all multi = true := by
  simp only [batchDeletingSmall038,List.all_cons,List.all_nil,Bool.and_self,c355,c356,c357,c358,c359]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall038
