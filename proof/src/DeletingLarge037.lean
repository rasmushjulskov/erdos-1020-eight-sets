import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c228 : multi 228 = true := by decide +kernel
theorem c337 : multi 337 = true := by decide +kernel
def batchDeletingLarge037 : List Nat := [228, 337]
theorem proofDeletingLarge037 : batchDeletingLarge037.all multi = true := by
  simp only [batchDeletingLarge037,List.all_cons,List.all_nil,Bool.and_self,c228,c337]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge037
