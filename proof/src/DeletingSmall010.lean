import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c42 : multi 42 = true := by decide +kernel
theorem c43 : multi 43 = true := by decide +kernel
theorem c44 : multi 44 = true := by decide +kernel
theorem c45 : multi 45 = true := by decide +kernel
theorem c46 : multi 46 = true := by decide +kernel
def batchDeletingSmall010 : List Nat := [42, 43, 44, 45, 46]
theorem proofDeletingSmall010 : batchDeletingSmall010.all multi = true := by
  simp only [batchDeletingSmall010,List.all_cons,List.all_nil,Bool.and_self,c42,c43,c44,c45,c46]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall010
