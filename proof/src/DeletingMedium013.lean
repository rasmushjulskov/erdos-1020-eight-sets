import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c387 : multi 387 = true := by decide +kernel
theorem c389 : multi 389 = true := by decide +kernel
theorem c392 : multi 392 = true := by decide +kernel
def batchDeletingMedium013 : List Nat := [387, 389, 392]
theorem proofDeletingMedium013 : batchDeletingMedium013.all multi = true := by
  simp only [batchDeletingMedium013,List.all_cons,List.all_nil,Bool.and_self,c387,c389,c392]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium013
