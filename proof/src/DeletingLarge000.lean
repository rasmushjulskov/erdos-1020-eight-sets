import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c151 : multi 151 = true := by decide +kernel
theorem c197 : multi 197 = true := by decide +kernel
def batchDeletingLarge000 : List Nat := [151, 197]
theorem proofDeletingLarge000 : batchDeletingLarge000.all multi = true := by
  simp only [batchDeletingLarge000,List.all_cons,List.all_nil,Bool.and_self,c151,c197]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge000
