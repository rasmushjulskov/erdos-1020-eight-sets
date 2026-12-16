import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c180 : multi 180 = true := by decide +kernel
def batchDeletingHuge015 : List Nat := [180]
theorem proofDeletingHuge015 : batchDeletingHuge015.all multi = true := by
  simp only [batchDeletingHuge015,List.all_cons,List.all_nil,Bool.and_self,c180]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge015
