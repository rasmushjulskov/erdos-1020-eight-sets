import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c276 : multi 276 = true := by decide +kernel
theorem c277 : multi 277 = true := by decide +kernel
theorem c297 : multi 297 = true := by decide +kernel
def batchDeletingMedium019 : List Nat := [276, 277, 297]
theorem proofDeletingMedium019 : batchDeletingMedium019.all multi = true := by
  simp only [batchDeletingMedium019,List.all_cons,List.all_nil,Bool.and_self,c276,c277,c297]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium019
