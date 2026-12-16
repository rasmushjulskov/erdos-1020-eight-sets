import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c143 : multi 143 = true := by decide +kernel
theorem c141 : multi 141 = true := by decide +kernel
def batchDeletingLarge006 : List Nat := [143, 141]
theorem proofDeletingLarge006 : batchDeletingLarge006.all multi = true := by
  simp only [batchDeletingLarge006,List.all_cons,List.all_nil,Bool.and_self,c143,c141]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge006
