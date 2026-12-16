import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c75 : multi 75 = true := by decide +kernel
theorem c76 : multi 76 = true := by decide +kernel
def batchDeletingLarge018 : List Nat := [75, 76]
theorem proofDeletingLarge018 : batchDeletingLarge018.all multi = true := by
  simp only [batchDeletingLarge018,List.all_cons,List.all_nil,Bool.and_self,c75,c76]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge018
