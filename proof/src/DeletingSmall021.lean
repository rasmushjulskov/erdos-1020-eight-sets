import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c233 : multi 233 = true := by decide +kernel
theorem c234 : multi 234 = true := by decide +kernel
theorem c235 : multi 235 = true := by decide +kernel
theorem c236 : multi 236 = true := by decide +kernel
theorem c238 : multi 238 = true := by decide +kernel
def batchDeletingSmall021 : List Nat := [233, 234, 235, 236, 238]
theorem proofDeletingSmall021 : batchDeletingSmall021.all multi = true := by
  simp only [batchDeletingSmall021,List.all_cons,List.all_nil,Bool.and_self,c233,c234,c235,c236,c238]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall021
