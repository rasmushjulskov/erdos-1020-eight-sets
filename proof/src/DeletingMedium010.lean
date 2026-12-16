import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c253 : multi 253 = true := by decide +kernel
theorem c308 : multi 308 = true := by decide +kernel
theorem c309 : multi 309 = true := by decide +kernel
def batchDeletingMedium010 : List Nat := [253, 308, 309]
theorem proofDeletingMedium010 : batchDeletingMedium010.all multi = true := by
  simp only [batchDeletingMedium010,List.all_cons,List.all_nil,Bool.and_self,c253,c308,c309]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium010
