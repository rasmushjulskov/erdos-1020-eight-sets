import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c783 : multi 783 = true := by decide +kernel
theorem c784 : multi 784 = true := by decide +kernel
def batchDeletingLarge012 : List Nat := [783, 784]
theorem proofDeletingLarge012 : batchDeletingLarge012.all multi = true := by
  simp only [batchDeletingLarge012,List.all_cons,List.all_nil,Bool.and_self,c783,c784]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge012
