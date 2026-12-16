import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c153 : multi 153 = true := by decide +kernel
def batchDeletingHuge019 : List Nat := [153]
theorem proofDeletingHuge019 : batchDeletingHuge019.all multi = true := by
  simp only [batchDeletingHuge019,List.all_cons,List.all_nil,Bool.and_self,c153]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge019
