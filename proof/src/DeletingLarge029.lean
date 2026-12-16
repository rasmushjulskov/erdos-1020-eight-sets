import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c104 : multi 104 = true := by decide +kernel
theorem c107 : multi 107 = true := by decide +kernel
def batchDeletingLarge029 : List Nat := [104, 107]
theorem proofDeletingLarge029 : batchDeletingLarge029.all multi = true := by
  simp only [batchDeletingLarge029,List.all_cons,List.all_nil,Bool.and_self,c104,c107]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge029
