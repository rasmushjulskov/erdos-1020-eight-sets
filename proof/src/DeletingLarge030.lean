import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c108 : multi 108 = true := by decide +kernel
theorem c110 : multi 110 = true := by decide +kernel
def batchDeletingLarge030 : List Nat := [108, 110]
theorem proofDeletingLarge030 : batchDeletingLarge030.all multi = true := by
  simp only [batchDeletingLarge030,List.all_cons,List.all_nil,Bool.and_self,c108,c110]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge030
