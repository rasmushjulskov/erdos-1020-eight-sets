import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c100 : multi 100 = true := by decide +kernel
theorem c103 : multi 103 = true := by decide +kernel
def batchDeletingLarge028 : List Nat := [100, 103]
theorem proofDeletingLarge028 : batchDeletingLarge028.all multi = true := by
  simp only [batchDeletingLarge028,List.all_cons,List.all_nil,Bool.and_self,c100,c103]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge028
