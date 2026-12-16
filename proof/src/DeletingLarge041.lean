import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c231 : multi 231 = true := by decide +kernel
theorem c410 : multi 410 = true := by decide +kernel
def batchDeletingLarge041 : List Nat := [231, 410]
theorem proofDeletingLarge041 : batchDeletingLarge041.all multi = true := by
  simp only [batchDeletingLarge041,List.all_cons,List.all_nil,Bool.and_self,c231,c410]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge041
