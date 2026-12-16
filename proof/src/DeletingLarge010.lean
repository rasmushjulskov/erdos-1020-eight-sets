import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c300 : multi 300 = true := by decide +kernel
theorem c312 : multi 312 = true := by decide +kernel
def batchDeletingLarge010 : List Nat := [300, 312]
theorem proofDeletingLarge010 : batchDeletingLarge010.all multi = true := by
  simp only [batchDeletingLarge010,List.all_cons,List.all_nil,Bool.and_self,c300,c312]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge010
