import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c260 : multi 260 = true := by decide +kernel
theorem c261 : multi 261 = true := by decide +kernel
theorem c262 : multi 262 = true := by decide +kernel
theorem c263 : multi 263 = true := by decide +kernel
theorem c264 : multi 264 = true := by decide +kernel
def batchDeletingSmall025 : List Nat := [260, 261, 262, 263, 264]
theorem proofDeletingSmall025 : batchDeletingSmall025.all multi = true := by
  simp only [batchDeletingSmall025,List.all_cons,List.all_nil,Bool.and_self,c260,c261,c262,c263,c264]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall025
