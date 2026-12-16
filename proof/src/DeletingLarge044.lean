import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c785 : multi 785 = true := by decide +kernel
def batchDeletingLarge044 : List Nat := [785]
theorem proofDeletingLarge044 : batchDeletingLarge044.all multi = true := by
  simp only [batchDeletingLarge044,List.all_cons,List.all_nil,Bool.and_self,c785]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge044
