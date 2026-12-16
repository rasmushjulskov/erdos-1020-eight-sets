import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c381 : multi 381 = true := by decide +kernel
theorem c382 : multi 382 = true := by decide +kernel
theorem c391 : multi 391 = true := by decide +kernel
theorem c398 : multi 398 = true := by decide +kernel
theorem c399 : multi 399 = true := by decide +kernel
def batchDeletingSmall043 : List Nat := [381, 382, 391, 398, 399]
theorem proofDeletingSmall043 : batchDeletingSmall043.all multi = true := by
  simp only [batchDeletingSmall043,List.all_cons,List.all_nil,Bool.and_self,c381,c382,c391,c398,c399]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall043
