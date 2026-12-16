import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c166 : multi 166 = true := by decide +kernel
theorem c218 : multi 218 = true := by decide +kernel
def batchDeletingLarge038 : List Nat := [166, 218]
theorem proofDeletingLarge038 : batchDeletingLarge038.all multi = true := by
  simp only [batchDeletingLarge038,List.all_cons,List.all_nil,Bool.and_self,c166,c218]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge038
