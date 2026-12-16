import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c217 : multi 217 = true := by decide +kernel
theorem c219 : multi 219 = true := by decide +kernel
theorem c221 : multi 221 = true := by decide +kernel
def batchDeletingMedium008 : List Nat := [217, 219, 221]
theorem proofDeletingMedium008 : batchDeletingMedium008.all multi = true := by
  simp only [batchDeletingMedium008,List.all_cons,List.all_nil,Bool.and_self,c217,c219,c221]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium008
