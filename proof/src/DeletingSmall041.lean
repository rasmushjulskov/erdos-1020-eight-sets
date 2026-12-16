import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c371 : multi 371 = true := by decide +kernel
theorem c372 : multi 372 = true := by decide +kernel
theorem c373 : multi 373 = true := by decide +kernel
theorem c374 : multi 374 = true := by decide +kernel
theorem c375 : multi 375 = true := by decide +kernel
def batchDeletingSmall041 : List Nat := [371, 372, 373, 374, 375]
theorem proofDeletingSmall041 : batchDeletingSmall041.all multi = true := by
  simp only [batchDeletingSmall041,List.all_cons,List.all_nil,Bool.and_self,c371,c372,c373,c374,c375]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall041
