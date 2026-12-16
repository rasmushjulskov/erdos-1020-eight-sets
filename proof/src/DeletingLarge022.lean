import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c85 : multi 85 = true := by decide +kernel
theorem c86 : multi 86 = true := by decide +kernel
def batchDeletingLarge022 : List Nat := [85, 86]
theorem proofDeletingLarge022 : batchDeletingLarge022.all multi = true := by
  simp only [batchDeletingLarge022,List.all_cons,List.all_nil,Bool.and_self,c85,c86]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge022
