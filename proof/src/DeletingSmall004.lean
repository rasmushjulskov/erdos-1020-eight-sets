import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c11 : multi 11 = true := by decide +kernel
theorem c12 : multi 12 = true := by decide +kernel
theorem c13 : multi 13 = true := by decide +kernel
theorem c14 : multi 14 = true := by decide +kernel
theorem c15 : multi 15 = true := by decide +kernel
def batchDeletingSmall004 : List Nat := [11, 12, 13, 14, 15]
theorem proofDeletingSmall004 : batchDeletingSmall004.all multi = true := by
  simp only [batchDeletingSmall004,List.all_cons,List.all_nil,Bool.and_self,c11,c12,c13,c14,c15]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall004
