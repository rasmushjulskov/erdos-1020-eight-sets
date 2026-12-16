import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c412 : multi 412 = true := by decide +kernel
theorem c128 : multi 128 = true := by decide +kernel
def batchDeletingLarge042 : List Nat := [412, 128]
theorem proofDeletingLarge042 : batchDeletingLarge042.all multi = true := by
  simp only [batchDeletingLarge042,List.all_cons,List.all_nil,Bool.and_self,c412,c128]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge042
