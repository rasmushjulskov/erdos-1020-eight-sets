import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c96 : multi 96 = true := by decide +kernel
theorem c97 : multi 97 = true := by decide +kernel
def batchDeletingLarge026 : List Nat := [96, 97]
theorem proofDeletingLarge026 : batchDeletingLarge026.all multi = true := by
  simp only [batchDeletingLarge026,List.all_cons,List.all_nil,Bool.and_self,c96,c97]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge026
