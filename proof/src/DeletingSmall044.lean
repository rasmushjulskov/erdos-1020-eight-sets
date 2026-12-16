import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c400 : multi 400 = true := by decide +kernel
theorem c402 : multi 402 = true := by decide +kernel
theorem c403 : multi 403 = true := by decide +kernel
theorem c404 : multi 404 = true := by decide +kernel
theorem c405 : multi 405 = true := by decide +kernel
def batchDeletingSmall044 : List Nat := [400, 402, 403, 404, 405]
theorem proofDeletingSmall044 : batchDeletingSmall044.all multi = true := by
  simp only [batchDeletingSmall044,List.all_cons,List.all_nil,Bool.and_self,c400,c402,c403,c404,c405]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall044
