import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c80 : multi 80 = true := by decide +kernel
theorem c81 : multi 81 = true := by decide +kernel
def batchDeletingLarge020 : List Nat := [80, 81]
theorem proofDeletingLarge020 : batchDeletingLarge020.all multi = true := by
  simp only [batchDeletingLarge020,List.all_cons,List.all_nil,Bool.and_self,c80,c81]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge020
