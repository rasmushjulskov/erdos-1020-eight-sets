import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c401 : multi 401 = true := by decide +kernel
theorem c119 : multi 119 = true := by decide +kernel
def batchDeletingLarge035 : List Nat := [401, 119]
theorem proofDeletingLarge035 : batchDeletingLarge035.all multi = true := by
  simp only [batchDeletingLarge035,List.all_cons,List.all_nil,Bool.and_self,c401,c119]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge035
