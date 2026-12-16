import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c116 : multi 116 = true := by decide +kernel
theorem c117 : multi 117 = true := by decide +kernel
theorem c146 : multi 146 = true := by decide +kernel
theorem c167 : multi 167 = true := by decide +kernel
theorem c168 : multi 168 = true := by decide +kernel
def batchDeletingSmall015 : List Nat := [116, 117, 146, 167, 168]
theorem proofDeletingSmall015 : batchDeletingSmall015.all multi = true := by
  simp only [batchDeletingSmall015,List.all_cons,List.all_nil,Bool.and_self,c116,c117,c146,c167,c168]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall015
