import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c780 : multi 780 = true := by decide +kernel
theorem c57 : multi 57 = true := by decide +kernel
theorem c58 : multi 58 = true := by decide +kernel
theorem c59 : multi 59 = true := by decide +kernel
theorem c60 : multi 60 = true := by decide +kernel
def batchDeletingSmall046 : List Nat := [780, 57, 58, 59, 60]
theorem proofDeletingSmall046 : batchDeletingSmall046.all multi = true := by
  simp only [batchDeletingSmall046,List.all_cons,List.all_nil,Bool.and_self,c780,c57,c58,c59,c60]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall046
