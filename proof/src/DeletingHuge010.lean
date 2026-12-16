import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c140 : multi 140 = true := by decide +kernel
def batchDeletingHuge010 : List Nat := [140]
theorem proofDeletingHuge010 : batchDeletingHuge010.all multi = true := by
  simp only [batchDeletingHuge010,List.all_cons,List.all_nil,Bool.and_self,c140]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge010
