import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c66 : multi 66 = true := by decide +kernel
theorem c67 : multi 67 = true := by decide +kernel
def batchDeletingLarge014 : List Nat := [66, 67]
theorem proofDeletingLarge014 : batchDeletingLarge014.all multi = true := by
  simp only [batchDeletingLarge014,List.all_cons,List.all_nil,Bool.and_self,c66,c67]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge014
