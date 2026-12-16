import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c310 : multi 310 = true := by decide +kernel
theorem c320 : multi 320 = true := by decide +kernel
theorem c332 : multi 332 = true := by decide +kernel
def batchDeletingMedium011 : List Nat := [310, 320, 332]
theorem proofDeletingMedium011 : batchDeletingMedium011.all multi = true := by
  simp only [batchDeletingMedium011,List.all_cons,List.all_nil,Bool.and_self,c310,c320,c332]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium011
