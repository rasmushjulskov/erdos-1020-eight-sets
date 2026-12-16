import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c365 : multi 365 = true := by decide +kernel
theorem c366 : multi 366 = true := by decide +kernel
theorem c368 : multi 368 = true := by decide +kernel
theorem c369 : multi 369 = true := by decide +kernel
theorem c370 : multi 370 = true := by decide +kernel
def batchDeletingSmall040 : List Nat := [365, 366, 368, 369, 370]
theorem proofDeletingSmall040 : batchDeletingSmall040.all multi = true := by
  simp only [batchDeletingSmall040,List.all_cons,List.all_nil,Bool.and_self,c365,c366,c368,c369,c370]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall040
