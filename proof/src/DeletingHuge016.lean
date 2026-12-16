import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c206 : multi 206 = true := by decide +kernel
def batchDeletingHuge016 : List Nat := [206]
theorem proofDeletingHuge016 : batchDeletingHuge016.all multi = true := by
  simp only [batchDeletingHuge016,List.all_cons,List.all_nil,Bool.and_self,c206]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge016
