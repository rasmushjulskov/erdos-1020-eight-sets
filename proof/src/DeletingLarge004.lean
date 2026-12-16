import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c254 : multi 254 = true := by decide +kernel
theorem c127 : multi 127 = true := by decide +kernel
def batchDeletingLarge004 : List Nat := [254, 127]
theorem proofDeletingLarge004 : batchDeletingLarge004.all multi = true := by
  simp only [batchDeletingLarge004,List.all_cons,List.all_nil,Bool.and_self,c254,c127]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge004
