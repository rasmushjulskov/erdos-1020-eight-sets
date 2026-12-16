import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c120 : multi 120 = true := by decide +kernel
theorem c227 : multi 227 = true := by decide +kernel
def batchDeletingLarge036 : List Nat := [120, 227]
theorem proofDeletingLarge036 : batchDeletingLarge036.all multi = true := by
  simp only [batchDeletingLarge036,List.all_cons,List.all_nil,Bool.and_self,c120,c227]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge036
