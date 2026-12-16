import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c92 : multi 92 = true := by decide +kernel
theorem c95 : multi 95 = true := by decide +kernel
def batchDeletingLarge025 : List Nat := [92, 95]
theorem proofDeletingLarge025 : batchDeletingLarge025.all multi = true := by
  simp only [batchDeletingLarge025,List.all_cons,List.all_nil,Bool.and_self,c92,c95]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge025
