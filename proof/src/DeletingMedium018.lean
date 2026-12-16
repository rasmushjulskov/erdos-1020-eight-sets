import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c787 : multi 787 = true := by decide +kernel
theorem c63 : multi 63 = true := by decide +kernel
theorem c266 : multi 266 = true := by decide +kernel
def batchDeletingMedium018 : List Nat := [787, 63, 266]
theorem proofDeletingMedium018 : batchDeletingMedium018.all multi = true := by
  simp only [batchDeletingMedium018,List.all_cons,List.all_nil,Bool.and_self,c787,c63,c266]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium018
