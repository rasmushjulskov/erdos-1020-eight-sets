import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c87 : multi 87 = true := by decide +kernel
theorem c88 : multi 88 = true := by decide +kernel
def batchDeletingLarge023 : List Nat := [87, 88]
theorem proofDeletingLarge023 : batchDeletingLarge023.all multi = true := by
  simp only [batchDeletingLarge023,List.all_cons,List.all_nil,Bool.and_self,c87,c88]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge023
