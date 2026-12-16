import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c202 : multi 202 = true := by decide +kernel
theorem c203 : multi 203 = true := by decide +kernel
def batchDeletingLarge002 : List Nat := [202, 203]
theorem proofDeletingLarge002 : batchDeletingLarge002.all multi = true := by
  simp only [batchDeletingLarge002,List.all_cons,List.all_nil,Bool.and_self,c202,c203]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge002
