import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c239 : multi 239 = true := by decide +kernel
theorem c240 : multi 240 = true := by decide +kernel
theorem c241 : multi 241 = true := by decide +kernel
theorem c242 : multi 242 = true := by decide +kernel
theorem c243 : multi 243 = true := by decide +kernel
def batchDeletingSmall022 : List Nat := [239, 240, 241, 242, 243]
theorem proofDeletingSmall022 : batchDeletingSmall022.all multi = true := by
  simp only [batchDeletingSmall022,List.all_cons,List.all_nil,Bool.and_self,c239,c240,c241,c242,c243]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall022
