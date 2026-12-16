import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c21 : multi 21 = true := by decide +kernel
theorem c23 : multi 23 = true := by decide +kernel
theorem c24 : multi 24 = true := by decide +kernel
theorem c25 : multi 25 = true := by decide +kernel
theorem c26 : multi 26 = true := by decide +kernel
def batchDeletingSmall006 : List Nat := [21, 23, 24, 25, 26]
theorem proofDeletingSmall006 : batchDeletingSmall006.all multi = true := by
  simp only [batchDeletingSmall006,List.all_cons,List.all_nil,Bool.and_self,c21,c23,c24,c25,c26]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall006
