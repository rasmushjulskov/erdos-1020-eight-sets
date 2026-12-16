import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c157 : multi 157 = true := by decide +kernel
def batchDeletingHuge001 : List Nat := [157]
theorem proofDeletingHuge001 : batchDeletingHuge001.all multi = true := by
  simp only [batchDeletingHuge001,List.all_cons,List.all_nil,Bool.and_self,c157]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge001
