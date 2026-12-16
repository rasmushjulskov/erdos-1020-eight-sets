import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c105 : multi 105 = true := by decide +kernel
theorem c111 : multi 111 = true := by decide +kernel
theorem c112 : multi 112 = true := by decide +kernel
theorem c113 : multi 113 = true := by decide +kernel
theorem c115 : multi 115 = true := by decide +kernel
def batchDeletingSmall014 : List Nat := [105, 111, 112, 113, 115]
theorem proofDeletingSmall014 : batchDeletingSmall014.all multi = true := by
  simp only [batchDeletingSmall014,List.all_cons,List.all_nil,Bool.and_self,c105,c111,c112,c113,c115]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall014
