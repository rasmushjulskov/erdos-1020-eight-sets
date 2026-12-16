import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c133 : multi 133 = true := by decide +kernel
def batchDeletingHuge005 : List Nat := [133]
theorem proofDeletingHuge005 : batchDeletingHuge005.all multi = true := by
  simp only [batchDeletingHuge005,List.all_cons,List.all_nil,Bool.and_self,c133]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge005
