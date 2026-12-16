import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c125 : multi 125 = true := by decide +kernel
theorem c126 : multi 126 = true := by decide +kernel
theorem c192 : multi 192 = true := by decide +kernel
def batchDeletingMedium005 : List Nat := [125, 126, 192]
theorem proofDeletingMedium005 : batchDeletingMedium005.all multi = true := by
  simp only [batchDeletingMedium005,List.all_cons,List.all_nil,Bool.and_self,c125,c126,c192]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium005
