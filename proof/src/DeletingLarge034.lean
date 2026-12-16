import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c388 : multi 388 = true := by decide +kernel
theorem c390 : multi 390 = true := by decide +kernel
def batchDeletingLarge034 : List Nat := [388, 390]
theorem proofDeletingLarge034 : batchDeletingLarge034.all multi = true := by
  simp only [batchDeletingLarge034,List.all_cons,List.all_nil,Bool.and_self,c388,c390]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge034
