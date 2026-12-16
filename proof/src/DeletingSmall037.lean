import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c350 : multi 350 = true := by decide +kernel
theorem c351 : multi 351 = true := by decide +kernel
theorem c352 : multi 352 = true := by decide +kernel
theorem c353 : multi 353 = true := by decide +kernel
theorem c354 : multi 354 = true := by decide +kernel
def batchDeletingSmall037 : List Nat := [350, 351, 352, 353, 354]
theorem proofDeletingSmall037 : batchDeletingSmall037.all multi = true := by
  simp only [batchDeletingSmall037,List.all_cons,List.all_nil,Bool.and_self,c350,c351,c352,c353,c354]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall037
