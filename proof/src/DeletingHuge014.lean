import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c150 : multi 150 = true := by decide +kernel
def batchDeletingHuge014 : List Nat := [150]
theorem proofDeletingHuge014 : batchDeletingHuge014.all multi = true := by
  simp only [batchDeletingHuge014,List.all_cons,List.all_nil,Bool.and_self,c150]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge014
