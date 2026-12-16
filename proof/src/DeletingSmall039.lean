import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c360 : multi 360 = true := by decide +kernel
theorem c361 : multi 361 = true := by decide +kernel
theorem c362 : multi 362 = true := by decide +kernel
theorem c363 : multi 363 = true := by decide +kernel
theorem c364 : multi 364 = true := by decide +kernel
def batchDeletingSmall039 : List Nat := [360, 361, 362, 363, 364]
theorem proofDeletingSmall039 : batchDeletingSmall039.all multi = true := by
  simp only [batchDeletingSmall039,List.all_cons,List.all_nil,Bool.and_self,c360,c361,c362,c363,c364]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall039
