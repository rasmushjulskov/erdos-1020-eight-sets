import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c311 : multi 311 = true := by decide +kernel
theorem c64 : multi 64 = true := by decide +kernel
theorem c336 : multi 336 = true := by decide +kernel
def batchDeletingMedium000 : List Nat := [311, 64, 336]
theorem proofDeletingMedium000 : batchDeletingMedium000.all multi = true := by
  simp only [batchDeletingMedium000,List.all_cons,List.all_nil,Bool.and_self,c311,c64,c336]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium000
