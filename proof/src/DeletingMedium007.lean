import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c214 : multi 214 = true := by decide +kernel
theorem c215 : multi 215 = true := by decide +kernel
theorem c216 : multi 216 = true := by decide +kernel
def batchDeletingMedium007 : List Nat := [214, 215, 216]
theorem proofDeletingMedium007 : batchDeletingMedium007.all multi = true := by
  simp only [batchDeletingMedium007,List.all_cons,List.all_nil,Bool.and_self,c214,c215,c216]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium007
