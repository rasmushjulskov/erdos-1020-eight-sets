import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c414 : multi 414 = true := by decide +kernel
def batchDeletingHuge022 : List Nat := [414]
theorem proofDeletingHuge022 : batchDeletingHuge022.all multi = true := by
  simp only [batchDeletingHuge022,List.all_cons,List.all_nil,Bool.and_self,c414]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge022
