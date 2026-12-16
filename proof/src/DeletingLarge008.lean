import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c148 : multi 148 = true := by decide +kernel
theorem c255 : multi 255 = true := by decide +kernel
def batchDeletingLarge008 : List Nat := [148, 255]
theorem proofDeletingLarge008 : batchDeletingLarge008.all multi = true := by
  simp only [batchDeletingLarge008,List.all_cons,List.all_nil,Bool.and_self,c148,c255]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge008
