import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c265 : multi 265 = true := by decide +kernel
theorem c267 : multi 267 = true := by decide +kernel
theorem c268 : multi 268 = true := by decide +kernel
theorem c269 : multi 269 = true := by decide +kernel
theorem c270 : multi 270 = true := by decide +kernel
def batchDeletingSmall026 : List Nat := [265, 267, 268, 269, 270]
theorem proofDeletingSmall026 : batchDeletingSmall026.all multi = true := by
  simp only [batchDeletingSmall026,List.all_cons,List.all_nil,Bool.and_self,c265,c267,c268,c269,c270]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall026
