import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c6 : multi 6 = true := by decide +kernel
theorem c7 : multi 7 = true := by decide +kernel
theorem c8 : multi 8 = true := by decide +kernel
theorem c9 : multi 9 = true := by decide +kernel
theorem c10 : multi 10 = true := by decide +kernel
def batchDeletingSmall003 : List Nat := [6, 7, 8, 9, 10]
theorem proofDeletingSmall003 : batchDeletingSmall003.all multi = true := by
  simp only [batchDeletingSmall003,List.all_cons,List.all_nil,Bool.and_self,c6,c7,c8,c9,c10]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall003
