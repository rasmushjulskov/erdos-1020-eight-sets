import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c220 : multi 220 = true := by decide +kernel
theorem c222 : multi 222 = true := by decide +kernel
theorem c415 : multi 415 = true := by decide +kernel
def batchDeletingSmall048 : List Nat := [220, 222, 415]
theorem proofDeletingSmall048 : batchDeletingSmall048.all multi = true := by
  simp only [batchDeletingSmall048,List.all_cons,List.all_nil,Bool.and_self,c220,c222,c415]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall048
