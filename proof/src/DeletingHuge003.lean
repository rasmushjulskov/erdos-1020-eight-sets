import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c129 : multi 129 = true := by decide +kernel
def batchDeletingHuge003 : List Nat := [129]
theorem proofDeletingHuge003 : batchDeletingHuge003.all multi = true := by
  simp only [batchDeletingHuge003,List.all_cons,List.all_nil,Bool.and_self,c129]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge003
