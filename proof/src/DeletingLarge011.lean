import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c313 : multi 313 = true := by decide +kernel
theorem c321 : multi 321 = true := by decide +kernel
def batchDeletingLarge011 : List Nat := [313, 321]
theorem proofDeletingLarge011 : batchDeletingLarge011.all multi = true := by
  simp only [batchDeletingLarge011,List.all_cons,List.all_nil,Bool.and_self,c313,c321]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge011
