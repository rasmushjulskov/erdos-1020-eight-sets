import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c271 : multi 271 = true := by decide +kernel
theorem c272 : multi 272 = true := by decide +kernel
theorem c273 : multi 273 = true := by decide +kernel
theorem c274 : multi 274 = true := by decide +kernel
theorem c275 : multi 275 = true := by decide +kernel
def batchDeletingSmall027 : List Nat := [271, 272, 273, 274, 275]
theorem proofDeletingSmall027 : batchDeletingSmall027.all multi = true := by
  simp only [batchDeletingSmall027,List.all_cons,List.all_nil,Bool.and_self,c271,c272,c273,c274,c275]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall027
