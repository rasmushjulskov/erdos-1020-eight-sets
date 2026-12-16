import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c32 : multi 32 = true := by decide +kernel
theorem c33 : multi 33 = true := by decide +kernel
theorem c34 : multi 34 = true := by decide +kernel
theorem c35 : multi 35 = true := by decide +kernel
theorem c36 : multi 36 = true := by decide +kernel
def batchDeletingSmall008 : List Nat := [32, 33, 34, 35, 36]
theorem proofDeletingSmall008 : batchDeletingSmall008.all multi = true := by
  simp only [batchDeletingSmall008,List.all_cons,List.all_nil,Bool.and_self,c32,c33,c34,c35,c36]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall008
