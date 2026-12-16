import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c27 : multi 27 = true := by decide +kernel
theorem c28 : multi 28 = true := by decide +kernel
theorem c29 : multi 29 = true := by decide +kernel
theorem c30 : multi 30 = true := by decide +kernel
theorem c31 : multi 31 = true := by decide +kernel
def batchDeletingSmall007 : List Nat := [27, 28, 29, 30, 31]
theorem proofDeletingSmall007 : batchDeletingSmall007.all multi = true := by
  simp only [batchDeletingSmall007,List.all_cons,List.all_nil,Bool.and_self,c27,c28,c29,c30,c31]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall007
