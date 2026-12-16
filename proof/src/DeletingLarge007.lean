import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c145 : multi 145 = true := by decide +kernel
theorem c147 : multi 147 = true := by decide +kernel
def batchDeletingLarge007 : List Nat := [145, 147]
theorem proofDeletingLarge007 : batchDeletingLarge007.all multi = true := by
  simp only [batchDeletingLarge007,List.all_cons,List.all_nil,Bool.and_self,c145,c147]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge007
