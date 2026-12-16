import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c406 : multi 406 = true := by decide +kernel
def batchDeletingHuge018 : List Nat := [406]
theorem proofDeletingHuge018 : batchDeletingHuge018.all multi = true := by
  simp only [batchDeletingHuge018,List.all_cons,List.all_nil,Bool.and_self,c406]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge018
