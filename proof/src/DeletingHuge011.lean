import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c142 : multi 142 = true := by decide +kernel
def batchDeletingHuge011 : List Nat := [142]
theorem proofDeletingHuge011 : batchDeletingHuge011.all multi = true := by
  simp only [batchDeletingHuge011,List.all_cons,List.all_nil,Bool.and_self,c142]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge011
