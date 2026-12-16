import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c319 : multi 319 = true := by decide +kernel
theorem c413 : multi 413 = true := by decide +kernel
theorem c229 : multi 229 = true := by decide +kernel
theorem c230 : multi 230 = true := by decide +kernel
theorem c256 : multi 256 = true := by decide +kernel
def batchDeletingSmall047 : List Nat := [319, 413, 229, 230, 256]
theorem proofDeletingSmall047 : batchDeletingSmall047.all multi = true := by
  simp only [batchDeletingSmall047,List.all_cons,List.all_nil,Bool.and_self,c319,c413,c229,c230,c256]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall047
