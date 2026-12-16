import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c283 : multi 283 = true := by decide +kernel
theorem c285 : multi 285 = true := by decide +kernel
theorem c286 : multi 286 = true := by decide +kernel
theorem c287 : multi 287 = true := by decide +kernel
theorem c288 : multi 288 = true := by decide +kernel
def batchDeletingSmall029 : List Nat := [283, 285, 286, 287, 288]
theorem proofDeletingSmall029 : batchDeletingSmall029.all multi = true := by
  simp only [batchDeletingSmall029,List.all_cons,List.all_nil,Bool.and_self,c283,c285,c286,c287,c288]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall029
