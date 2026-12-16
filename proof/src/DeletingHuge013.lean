import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c149 : multi 149 = true := by decide +kernel
def batchDeletingHuge013 : List Nat := [149]
theorem proofDeletingHuge013 : batchDeletingHuge013.all multi = true := by
  simp only [batchDeletingHuge013,List.all_cons,List.all_nil,Bool.and_self,c149]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge013
