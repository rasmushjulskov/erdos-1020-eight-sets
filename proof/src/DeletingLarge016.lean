import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c70 : multi 70 = true := by decide +kernel
theorem c71 : multi 71 = true := by decide +kernel
def batchDeletingLarge016 : List Nat := [70, 71]
theorem proofDeletingLarge016 : batchDeletingLarge016.all multi = true := by
  simp only [batchDeletingLarge016,List.all_cons,List.all_nil,Bool.and_self,c70,c71]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge016
