import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c158 : multi 158 = true := by decide +kernel
def batchDeletingHuge021 : List Nat := [158]
theorem proofDeletingHuge021 : batchDeletingHuge021.all multi = true := by
  simp only [batchDeletingHuge021,List.all_cons,List.all_nil,Bool.and_self,c158]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge021
