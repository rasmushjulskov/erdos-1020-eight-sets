import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c134 : multi 134 = true := by decide +kernel
def batchDeletingHuge006 : List Nat := [134]
theorem proofDeletingHuge006 : batchDeletingHuge006.all multi = true := by
  simp only [batchDeletingHuge006,List.all_cons,List.all_nil,Bool.and_self,c134]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge006
