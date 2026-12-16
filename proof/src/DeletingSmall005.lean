import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c16 : multi 16 = true := by decide +kernel
theorem c17 : multi 17 = true := by decide +kernel
theorem c18 : multi 18 = true := by decide +kernel
theorem c19 : multi 19 = true := by decide +kernel
theorem c20 : multi 20 = true := by decide +kernel
def batchDeletingSmall005 : List Nat := [16, 17, 18, 19, 20]
theorem proofDeletingSmall005 : batchDeletingSmall005.all multi = true := by
  simp only [batchDeletingSmall005,List.all_cons,List.all_nil,Bool.and_self,c16,c17,c18,c19,c20]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall005
