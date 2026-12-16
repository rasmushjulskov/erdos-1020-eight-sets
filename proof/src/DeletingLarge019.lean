import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c78 : multi 78 = true := by decide +kernel
theorem c79 : multi 79 = true := by decide +kernel
def batchDeletingLarge019 : List Nat := [78, 79]
theorem proofDeletingLarge019 : batchDeletingLarge019.all multi = true := by
  simp only [batchDeletingLarge019,List.all_cons,List.all_nil,Bool.and_self,c78,c79]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge019
