import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c468 : quick 468 = true := by decide +kernel
theorem c469 : quick 469 = true := by decide +kernel
theorem c470 : quick 470 = true := by decide +kernel
theorem c471 : quick 471 = true := by decide +kernel
theorem c472 : quick 472 = true := by decide +kernel
theorem c473 : quick 473 = true := by decide +kernel
theorem c474 : quick 474 = true := by decide +kernel
theorem c475 : quick 475 = true := by decide +kernel
theorem c476 : quick 476 = true := by decide +kernel
theorem c477 : quick 477 = true := by decide +kernel
theorem c478 : quick 478 = true := by decide +kernel
theorem c479 : quick 479 = true := by decide +kernel
def batchShortMap004 : List Nat := [468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479]
theorem proofShortMap004 : batchShortMap004.all quick = true := by
  simp only [batchShortMap004,List.all_cons,List.all_nil,Bool.and_self,c468,c469,c470,c471,c472,c473,c474,c475,c476,c477,c478,c479]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap004
