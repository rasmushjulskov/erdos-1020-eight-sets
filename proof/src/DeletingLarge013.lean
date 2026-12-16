import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c207 : multi 207 = true := by decide +kernel
theorem c65 : multi 65 = true := by decide +kernel
def batchDeletingLarge013 : List Nat := [207, 65]
theorem proofDeletingLarge013 : batchDeletingLarge013.all multi = true := by
  simp only [batchDeletingLarge013,List.all_cons,List.all_nil,Bool.and_self,c207,c65]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge013
