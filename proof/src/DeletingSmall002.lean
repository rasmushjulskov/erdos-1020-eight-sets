import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c1 : multi 1 = true := by decide +kernel
theorem c2 : multi 2 = true := by decide +kernel
theorem c3 : multi 3 = true := by decide +kernel
theorem c4 : multi 4 = true := by decide +kernel
theorem c5 : multi 5 = true := by decide +kernel
def batchDeletingSmall002 : List Nat := [1, 2, 3, 4, 5]
theorem proofDeletingSmall002 : batchDeletingSmall002.all multi = true := by
  simp only [batchDeletingSmall002,List.all_cons,List.all_nil,Bool.and_self,c1,c2,c3,c4,c5]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall002
