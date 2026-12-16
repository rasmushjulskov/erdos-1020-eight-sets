import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c156 : multi 156 = true := by decide +kernel
def batchDeletingHuge020 : List Nat := [156]
theorem proofDeletingHuge020 : batchDeletingHuge020.all multi = true := by
  simp only [batchDeletingHuge020,List.all_cons,List.all_nil,Bool.and_self,c156]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge020
