import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c68 : multi 68 = true := by decide +kernel
theorem c69 : multi 69 = true := by decide +kernel
def batchDeletingLarge015 : List Nat := [68, 69]
theorem proofDeletingLarge015 : batchDeletingLarge015.all multi = true := by
  simp only [batchDeletingLarge015,List.all_cons,List.all_nil,Bool.and_self,c68,c69]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge015
