import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c98 : multi 98 = true := by decide +kernel
theorem c99 : multi 99 = true := by decide +kernel
def batchDeletingLarge027 : List Nat := [98, 99]
theorem proofDeletingLarge027 : batchDeletingLarge027.all multi = true := by
  simp only [batchDeletingLarge027,List.all_cons,List.all_nil,Bool.and_self,c98,c99]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge027
