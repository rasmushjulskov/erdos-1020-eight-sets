import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c169 : multi 169 = true := by decide +kernel
theorem c170 : multi 170 = true := by decide +kernel
theorem c171 : multi 171 = true := by decide +kernel
theorem c172 : multi 172 = true := by decide +kernel
theorem c173 : multi 173 = true := by decide +kernel
def batchDeletingSmall016 : List Nat := [169, 170, 171, 172, 173]
theorem proofDeletingSmall016 : batchDeletingSmall016.all multi = true := by
  simp only [batchDeletingSmall016,List.all_cons,List.all_nil,Bool.and_self,c169,c170,c171,c172,c173]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall016
