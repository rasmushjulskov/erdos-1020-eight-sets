import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c152 : multi 152 = true := by decide +kernel
def batchDeletingHuge023 : List Nat := [152]
theorem proofDeletingHuge023 : batchDeletingHuge023.all multi = true := by
  simp only [batchDeletingHuge023,List.all_cons,List.all_nil,Bool.and_self,c152]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge023
