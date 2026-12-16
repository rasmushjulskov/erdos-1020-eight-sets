import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c396 : multi 396 = true := by decide +kernel
theorem c397 : multi 397 = true := by decide +kernel
theorem c407 : multi 407 = true := by decide +kernel
def batchDeletingMedium015 : List Nat := [396, 397, 407]
theorem proofDeletingMedium015 : batchDeletingMedium015.all multi = true := by
  simp only [batchDeletingMedium015,List.all_cons,List.all_nil,Bool.and_self,c396,c397,c407]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium015
