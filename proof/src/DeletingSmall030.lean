import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c289 : multi 289 = true := by decide +kernel
theorem c290 : multi 290 = true := by decide +kernel
theorem c291 : multi 291 = true := by decide +kernel
theorem c292 : multi 292 = true := by decide +kernel
theorem c294 : multi 294 = true := by decide +kernel
def batchDeletingSmall030 : List Nat := [289, 290, 291, 292, 294]
theorem proofDeletingSmall030 : batchDeletingSmall030.all multi = true := by
  simp only [batchDeletingSmall030,List.all_cons,List.all_nil,Bool.and_self,c289,c290,c291,c292,c294]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall030
