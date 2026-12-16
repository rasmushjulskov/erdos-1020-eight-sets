import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c788 : multi 788 = true := by decide +kernel
theorem c775 : multi 775 = true := by decide +kernel
theorem c776 : multi 776 = true := by decide +kernel
theorem c777 : multi 777 = true := by decide +kernel
theorem c0 : multi 0 = true := by decide +kernel
def batchDeletingSmall001 : List Nat := [788, 775, 776, 777, 0]
theorem proofDeletingSmall001 : batchDeletingSmall001.all multi = true := by
  simp only [batchDeletingSmall001,List.all_cons,List.all_nil,Bool.and_self,c788,c775,c776,c777,c0]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall001
