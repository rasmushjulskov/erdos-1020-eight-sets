import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c418 : multi 418 = true := by decide +kernel
theorem c196 : multi 196 = true := by decide +kernel
theorem c408 : multi 408 = true := by decide +kernel
theorem c778 : multi 778 = true := by decide +kernel
theorem c779 : multi 779 = true := by decide +kernel
def batchDeletingSmall045 : List Nat := [418, 196, 408, 778, 779]
theorem proofDeletingSmall045 : batchDeletingSmall045.all multi = true := by
  simp only [batchDeletingSmall045,List.all_cons,List.all_nil,Bool.and_self,c418,c196,c408,c778,c779]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall045
