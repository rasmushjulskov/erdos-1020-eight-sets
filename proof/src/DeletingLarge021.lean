import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c83 : multi 83 = true := by decide +kernel
theorem c84 : multi 84 = true := by decide +kernel
def batchDeletingLarge021 : List Nat := [83, 84]
theorem proofDeletingLarge021 : batchDeletingLarge021.all multi = true := by
  simp only [batchDeletingLarge021,List.all_cons,List.all_nil,Bool.and_self,c83,c84]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge021
