import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c93 : multi 93 = true := by decide +kernel
theorem c106 : multi 106 = true := by decide +kernel
theorem c124 : multi 124 = true := by decide +kernel
def batchDeletingMedium004 : List Nat := [93, 106, 124]
theorem proofDeletingMedium004 : batchDeletingMedium004.all multi = true := by
  simp only [batchDeletingMedium004,List.all_cons,List.all_nil,Bool.and_self,c93,c106,c124]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium004
