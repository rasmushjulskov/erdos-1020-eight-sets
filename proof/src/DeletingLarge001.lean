import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c198 : multi 198 = true := by decide +kernel
theorem c199 : multi 199 = true := by decide +kernel
def batchDeletingLarge001 : List Nat := [198, 199]
theorem proofDeletingLarge001 : batchDeletingLarge001.all multi = true := by
  simp only [batchDeletingLarge001,List.all_cons,List.all_nil,Bool.and_self,c198,c199]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge001
