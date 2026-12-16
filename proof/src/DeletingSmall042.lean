import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c376 : multi 376 = true := by decide +kernel
theorem c377 : multi 377 = true := by decide +kernel
theorem c378 : multi 378 = true := by decide +kernel
theorem c379 : multi 379 = true := by decide +kernel
theorem c380 : multi 380 = true := by decide +kernel
def batchDeletingSmall042 : List Nat := [376, 377, 378, 379, 380]
theorem proofDeletingSmall042 : batchDeletingSmall042.all multi = true := by
  simp only [batchDeletingSmall042,List.all_cons,List.all_nil,Bool.and_self,c376,c377,c378,c379,c380]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall042
