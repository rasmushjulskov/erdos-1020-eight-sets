import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c174 : multi 174 = true := by decide +kernel
theorem c175 : multi 175 = true := by decide +kernel
theorem c176 : multi 176 = true := by decide +kernel
theorem c177 : multi 177 = true := by decide +kernel
theorem c178 : multi 178 = true := by decide +kernel
def batchDeletingSmall017 : List Nat := [174, 175, 176, 177, 178]
theorem proofDeletingSmall017 : batchDeletingSmall017.all multi = true := by
  simp only [batchDeletingSmall017,List.all_cons,List.all_nil,Bool.and_self,c174,c175,c176,c177,c178]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall017
