import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c341 : multi 341 = true := by decide +kernel
theorem c342 : multi 342 = true := by decide +kernel
theorem c343 : multi 343 = true := by decide +kernel
def batchDeletingMedium001 : List Nat := [341, 342, 343]
theorem proofDeletingMedium001 : batchDeletingMedium001.all multi = true := by
  simp only [batchDeletingMedium001,List.all_cons,List.all_nil,Bool.and_self,c341,c342,c343]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium001
