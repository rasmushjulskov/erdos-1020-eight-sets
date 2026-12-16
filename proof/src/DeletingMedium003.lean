import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c257 : multi 257 = true := by decide +kernel
theorem c72 : multi 72 = true := by decide +kernel
theorem c77 : multi 77 = true := by decide +kernel
def batchDeletingMedium003 : List Nat := [257, 72, 77]
theorem proofDeletingMedium003 : batchDeletingMedium003.all multi = true := by
  simp only [batchDeletingMedium003,List.all_cons,List.all_nil,Bool.and_self,c257,c72,c77]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium003
