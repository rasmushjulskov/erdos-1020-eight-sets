import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c237 : multi 237 = true := by decide +kernel
theorem c284 : multi 284 = true := by decide +kernel
def batchDeletingLarge032 : List Nat := [237, 284]
theorem proofDeletingLarge032 : batchDeletingLarge032.all multi = true := by
  simp only [batchDeletingLarge032,List.all_cons,List.all_nil,Bool.and_self,c237,c284]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge032
