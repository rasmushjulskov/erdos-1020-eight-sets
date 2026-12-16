import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c139 : multi 139 = true := by decide +kernel
def batchDeletingHuge009 : List Nat := [139]
theorem proofDeletingHuge009 : batchDeletingHuge009.all multi = true := by
  simp only [batchDeletingHuge009,List.all_cons,List.all_nil,Bool.and_self,c139]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge009
