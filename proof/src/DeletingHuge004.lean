import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c130 : multi 130 = true := by decide +kernel
def batchDeletingHuge004 : List Nat := [130]
theorem proofDeletingHuge004 : batchDeletingHuge004.all multi = true := by
  simp only [batchDeletingHuge004,List.all_cons,List.all_nil,Bool.and_self,c130]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge004
