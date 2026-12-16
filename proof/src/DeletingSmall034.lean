import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c327 : multi 327 = true := by decide +kernel
theorem c328 : multi 328 = true := by decide +kernel
theorem c329 : multi 329 = true := by decide +kernel
theorem c330 : multi 330 = true := by decide +kernel
theorem c331 : multi 331 = true := by decide +kernel
def batchDeletingSmall034 : List Nat := [327, 328, 329, 330, 331]
theorem proofDeletingSmall034 : batchDeletingSmall034.all multi = true := by
  simp only [batchDeletingSmall034,List.all_cons,List.all_nil,Bool.and_self,c327,c328,c329,c330,c331]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall034
