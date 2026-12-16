import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c314 : multi 314 = true := by decide +kernel
theorem c315 : multi 315 = true := by decide +kernel
def batchDeletingLarge039 : List Nat := [314, 315]
theorem proofDeletingLarge039 : batchDeletingLarge039.all multi = true := by
  simp only [batchDeletingLarge039,List.all_cons,List.all_nil,Bool.and_self,c314,c315]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge039
