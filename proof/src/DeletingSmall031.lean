import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c295 : multi 295 = true := by decide +kernel
theorem c296 : multi 296 = true := by decide +kernel
theorem c301 : multi 301 = true := by decide +kernel
theorem c302 : multi 302 = true := by decide +kernel
theorem c303 : multi 303 = true := by decide +kernel
def batchDeletingSmall031 : List Nat := [295, 296, 301, 302, 303]
theorem proofDeletingSmall031 : batchDeletingSmall031.all multi = true := by
  simp only [batchDeletingSmall031,List.all_cons,List.all_nil,Bool.and_self,c295,c296,c301,c302,c303]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall031
