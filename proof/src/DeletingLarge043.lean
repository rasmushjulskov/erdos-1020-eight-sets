import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c132 : multi 132 = true := by decide +kernel
theorem c137 : multi 137 = true := by decide +kernel
def batchDeletingLarge043 : List Nat := [132, 137]
theorem proofDeletingLarge043 : batchDeletingLarge043.all multi = true := by
  simp only [batchDeletingLarge043,List.all_cons,List.all_nil,Bool.and_self,c132,c137]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge043
