import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c304 : multi 304 = true := by decide +kernel
theorem c317 : multi 317 = true := by decide +kernel
def batchDeletingMedium020 : List Nat := [304, 317]
theorem proofDeletingMedium020 : batchDeletingMedium020.all multi = true := by
  simp only [batchDeletingMedium020,List.all_cons,List.all_nil,Bool.and_self,c304,c317]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium020
