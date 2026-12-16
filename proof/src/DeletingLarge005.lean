import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c131 : multi 131 = true := by decide +kernel
theorem c136 : multi 136 = true := by decide +kernel
def batchDeletingLarge005 : List Nat := [131, 136]
theorem proofDeletingLarge005 : batchDeletingLarge005.all multi = true := by
  simp only [batchDeletingLarge005,List.all_cons,List.all_nil,Bool.and_self,c131,c136]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge005
