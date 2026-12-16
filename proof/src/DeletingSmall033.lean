import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c322 : multi 322 = true := by decide +kernel
theorem c323 : multi 323 = true := by decide +kernel
theorem c324 : multi 324 = true := by decide +kernel
theorem c325 : multi 325 = true := by decide +kernel
theorem c326 : multi 326 = true := by decide +kernel
def batchDeletingSmall033 : List Nat := [322, 323, 324, 325, 326]
theorem proofDeletingSmall033 : batchDeletingSmall033.all multi = true := by
  simp only [batchDeletingSmall033,List.all_cons,List.all_nil,Bool.and_self,c322,c323,c324,c325,c326]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall033
