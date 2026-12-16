import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c204 : multi 204 = true := by decide +kernel
theorem c205 : multi 205 = true := by decide +kernel
def batchDeletingLarge003 : List Nat := [204, 205]
theorem proofDeletingLarge003 : batchDeletingLarge003.all multi = true := by
  simp only [batchDeletingLarge003,List.all_cons,List.all_nil,Bool.and_self,c204,c205]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge003
