import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c409 : multi 409 = true := by decide +kernel
theorem c411 : multi 411 = true := by decide +kernel
theorem c123 : multi 123 = true := by decide +kernel
def batchDeletingMedium016 : List Nat := [409, 411, 123]
theorem proofDeletingMedium016 : batchDeletingMedium016.all multi = true := by
  simp only [batchDeletingMedium016,List.all_cons,List.all_nil,Bool.and_self,c409,c411,c123]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium016
