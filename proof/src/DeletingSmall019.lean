import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c186 : multi 186 = true := by decide +kernel
theorem c187 : multi 187 = true := by decide +kernel
theorem c188 : multi 188 = true := by decide +kernel
theorem c189 : multi 189 = true := by decide +kernel
theorem c190 : multi 190 = true := by decide +kernel
def batchDeletingSmall019 : List Nat := [186, 187, 188, 189, 190]
theorem proofDeletingSmall019 : batchDeletingSmall019.all multi = true := by
  simp only [batchDeletingSmall019,List.all_cons,List.all_nil,Bool.and_self,c186,c187,c188,c189,c190]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall019
