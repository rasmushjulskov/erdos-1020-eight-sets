import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c47 : multi 47 = true := by decide +kernel
theorem c48 : multi 48 = true := by decide +kernel
theorem c49 : multi 49 = true := by decide +kernel
theorem c51 : multi 51 = true := by decide +kernel
theorem c52 : multi 52 = true := by decide +kernel
def batchDeletingSmall011 : List Nat := [47, 48, 49, 51, 52]
theorem proofDeletingSmall011 : batchDeletingSmall011.all multi = true := by
  simp only [batchDeletingSmall011,List.all_cons,List.all_nil,Bool.and_self,c47,c48,c49,c51,c52]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall011
