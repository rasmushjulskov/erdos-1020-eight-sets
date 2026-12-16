import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c114 : multi 114 = true := by decide +kernel
theorem c118 : multi 118 = true := by decide +kernel
def batchDeletingLarge031 : List Nat := [114, 118]
theorem proofDeletingLarge031 : batchDeletingLarge031.all multi = true := by
  simp only [batchDeletingLarge031,List.all_cons,List.all_nil,Bool.and_self,c114,c118]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge031
