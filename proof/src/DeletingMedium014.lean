import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c393 : multi 393 = true := by decide +kernel
theorem c394 : multi 394 = true := by decide +kernel
theorem c395 : multi 395 = true := by decide +kernel
def batchDeletingMedium014 : List Nat := [393, 394, 395]
theorem proofDeletingMedium014 : batchDeletingMedium014.all multi = true := by
  simp only [batchDeletingMedium014,List.all_cons,List.all_nil,Bool.and_self,c393,c394,c395]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium014
