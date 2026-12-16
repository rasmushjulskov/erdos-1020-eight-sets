import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c73 : multi 73 = true := by decide +kernel
theorem c74 : multi 74 = true := by decide +kernel
def batchDeletingLarge017 : List Nat := [73, 74]
theorem proofDeletingLarge017 : batchDeletingLarge017.all multi = true := by
  simp only [batchDeletingLarge017,List.all_cons,List.all_nil,Bool.and_self,c73,c74]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge017
