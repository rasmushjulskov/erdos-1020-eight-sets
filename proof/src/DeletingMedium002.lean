import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c417 : multi 417 = true := by decide +kernel
theorem c200 : multi 200 = true := by decide +kernel
theorem c201 : multi 201 = true := by decide +kernel
def batchDeletingMedium002 : List Nat := [417, 200, 201]
theorem proofDeletingMedium002 : batchDeletingMedium002.all multi = true := by
  simp only [batchDeletingMedium002,List.all_cons,List.all_nil,Bool.and_self,c417,c200,c201]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium002
