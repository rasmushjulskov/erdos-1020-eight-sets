import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c165 : multi 165 = true := by decide +kernel
def batchDeletingHuge000 : List Nat := [165]
theorem proofDeletingHuge000 : batchDeletingHuge000.all multi = true := by
  simp only [batchDeletingHuge000,List.all_cons,List.all_nil,Bool.and_self,c165]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge000
