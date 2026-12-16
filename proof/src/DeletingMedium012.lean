import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c344 : multi 344 = true := by decide +kernel
theorem c383 : multi 383 = true := by decide +kernel
theorem c385 : multi 385 = true := by decide +kernel
def batchDeletingMedium012 : List Nat := [344, 383, 385]
theorem proofDeletingMedium012 : batchDeletingMedium012.all multi = true := by
  simp only [batchDeletingMedium012,List.all_cons,List.all_nil,Bool.and_self,c344,c383,c385]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium012
