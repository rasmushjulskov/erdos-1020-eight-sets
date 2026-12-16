import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c786 : multi 786 = true := by decide +kernel
def batchDeletingHuge002 : List Nat := [786]
theorem proofDeletingHuge002 : batchDeletingHuge002.all multi = true := by
  simp only [batchDeletingHuge002,List.all_cons,List.all_nil,Bool.and_self,c786]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge002
