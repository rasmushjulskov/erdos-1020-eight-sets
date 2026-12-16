import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c225 : multi 225 = true := by decide +kernel
theorem c226 : multi 226 = true := by decide +kernel
def batchDeletingLarge040 : List Nat := [225, 226]
theorem proofDeletingLarge040 : batchDeletingLarge040.all multi = true := by
  simp only [batchDeletingLarge040,List.all_cons,List.all_nil,Bool.and_self,c225,c226]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge040
