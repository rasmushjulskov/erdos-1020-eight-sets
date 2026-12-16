import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c223 : multi 223 = true := by decide +kernel
theorem c224 : multi 224 = true := by decide +kernel
theorem c252 : multi 252 = true := by decide +kernel
def batchDeletingMedium009 : List Nat := [223, 224, 252]
theorem proofDeletingMedium009 : batchDeletingMedium009.all multi = true := by
  simp only [batchDeletingMedium009,List.all_cons,List.all_nil,Bool.and_self,c223,c224,c252]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium009
