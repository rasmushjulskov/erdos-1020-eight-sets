import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c293 : multi 293 = true := by decide +kernel
def batchDeletingHuge017 : List Nat := [293]
theorem proofDeletingHuge017 : batchDeletingHuge017.all multi = true := by
  simp only [batchDeletingHuge017,List.all_cons,List.all_nil,Bool.and_self,c293]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge017
