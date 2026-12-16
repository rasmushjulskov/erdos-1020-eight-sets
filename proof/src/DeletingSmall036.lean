import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c345 : multi 345 = true := by decide +kernel
theorem c346 : multi 346 = true := by decide +kernel
theorem c347 : multi 347 = true := by decide +kernel
theorem c348 : multi 348 = true := by decide +kernel
theorem c349 : multi 349 = true := by decide +kernel
def batchDeletingSmall036 : List Nat := [345, 346, 347, 348, 349]
theorem proofDeletingSmall036 : batchDeletingSmall036.all multi = true := by
  simp only [batchDeletingSmall036,List.all_cons,List.all_nil,Bool.and_self,c345,c346,c347,c348,c349]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall036
