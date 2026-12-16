import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c135 : multi 135 = true := by decide +kernel
def batchDeletingHuge007 : List Nat := [135]
theorem proofDeletingHuge007 : batchDeletingHuge007.all multi = true := by
  simp only [batchDeletingHuge007,List.all_cons,List.all_nil,Bool.and_self,c135]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge007
