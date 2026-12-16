import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c516 : quick 516 = true := by decide +kernel
theorem c517 : quick 517 = true := by decide +kernel
theorem c518 : quick 518 = true := by decide +kernel
theorem c519 : quick 519 = true := by decide +kernel
theorem c520 : quick 520 = true := by decide +kernel
theorem c521 : quick 521 = true := by decide +kernel
theorem c522 : quick 522 = true := by decide +kernel
theorem c523 : quick 523 = true := by decide +kernel
theorem c524 : quick 524 = true := by decide +kernel
theorem c525 : quick 525 = true := by decide +kernel
theorem c526 : quick 526 = true := by decide +kernel
theorem c527 : quick 527 = true := by decide +kernel
def batchShortMap008 : List Nat := [516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527]
theorem proofShortMap008 : batchShortMap008.all quick = true := by
  simp only [batchShortMap008,List.all_cons,List.all_nil,Bool.and_self,c516,c517,c518,c519,c520,c521,c522,c523,c524,c525,c526,c527]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap008
