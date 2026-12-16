import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c155 : multi 155 = true := by decide +kernel
def batchDeletingHuge024 : List Nat := [155]
theorem proofDeletingHuge024 : batchDeletingHuge024.all multi = true := by
  simp only [batchDeletingHuge024,List.all_cons,List.all_nil,Bool.and_self,c155]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge024
