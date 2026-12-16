import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c384 : multi 384 = true := by decide +kernel
theorem c386 : multi 386 = true := by decide +kernel
def batchDeletingLarge033 : List Nat := [384, 386]
theorem proofDeletingLarge033 : batchDeletingLarge033.all multi = true := by
  simp only [batchDeletingLarge033,List.all_cons,List.all_nil,Bool.and_self,c384,c386]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge033
