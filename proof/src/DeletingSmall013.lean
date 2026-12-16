import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c82 : multi 82 = true := by decide +kernel
theorem c91 : multi 91 = true := by decide +kernel
theorem c94 : multi 94 = true := by decide +kernel
theorem c101 : multi 101 = true := by decide +kernel
theorem c102 : multi 102 = true := by decide +kernel
def batchDeletingSmall013 : List Nat := [82, 91, 94, 101, 102]
theorem proofDeletingSmall013 : batchDeletingSmall013.all multi = true := by
  simp only [batchDeletingSmall013,List.all_cons,List.all_nil,Bool.and_self,c82,c91,c94,c101,c102]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall013
