import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c138 : multi 138 = true := by decide +kernel
def batchDeletingHuge008 : List Nat := [138]
theorem proofDeletingHuge008 : batchDeletingHuge008.all multi = true := by
  simp only [batchDeletingHuge008,List.all_cons,List.all_nil,Bool.and_self,c138]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge008
