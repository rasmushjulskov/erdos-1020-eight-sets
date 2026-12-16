import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c191 : multi 191 = true := by decide +kernel
theorem c193 : multi 193 = true := by decide +kernel
theorem c194 : multi 194 = true := by decide +kernel
theorem c195 : multi 195 = true := by decide +kernel
theorem c232 : multi 232 = true := by decide +kernel
def batchDeletingSmall020 : List Nat := [191, 193, 194, 195, 232]
theorem proofDeletingSmall020 : batchDeletingSmall020.all multi = true := by
  simp only [batchDeletingSmall020,List.all_cons,List.all_nil,Bool.and_self,c191,c193,c194,c195,c232]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall020
