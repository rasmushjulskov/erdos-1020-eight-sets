import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c89 : multi 89 = true := by decide +kernel
theorem c90 : multi 90 = true := by decide +kernel
def batchDeletingLarge024 : List Nat := [89, 90]
theorem proofDeletingLarge024 : batchDeletingLarge024.all multi = true := by
  simp only [batchDeletingLarge024,List.all_cons,List.all_nil,Bool.and_self,c89,c90]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge024
