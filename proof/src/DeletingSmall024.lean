import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c249 : multi 249 = true := by decide +kernel
theorem c250 : multi 250 = true := by decide +kernel
theorem c251 : multi 251 = true := by decide +kernel
theorem c258 : multi 258 = true := by decide +kernel
theorem c259 : multi 259 = true := by decide +kernel
def batchDeletingSmall024 : List Nat := [249, 250, 251, 258, 259]
theorem proofDeletingSmall024 : batchDeletingSmall024.all multi = true := by
  simp only [batchDeletingSmall024,List.all_cons,List.all_nil,Bool.and_self,c249,c250,c251,c258,c259]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall024
