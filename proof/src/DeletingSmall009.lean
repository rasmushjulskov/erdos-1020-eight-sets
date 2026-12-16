import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c37 : multi 37 = true := by decide +kernel
theorem c38 : multi 38 = true := by decide +kernel
theorem c39 : multi 39 = true := by decide +kernel
theorem c40 : multi 40 = true := by decide +kernel
theorem c41 : multi 41 = true := by decide +kernel
def batchDeletingSmall009 : List Nat := [37, 38, 39, 40, 41]
theorem proofDeletingSmall009 : batchDeletingSmall009.all multi = true := by
  simp only [batchDeletingSmall009,List.all_cons,List.all_nil,Bool.and_self,c37,c38,c39,c40,c41]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall009
