import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c480 : quick 480 = true := by decide +kernel
theorem c481 : quick 481 = true := by decide +kernel
theorem c482 : quick 482 = true := by decide +kernel
theorem c483 : quick 483 = true := by decide +kernel
theorem c484 : quick 484 = true := by decide +kernel
theorem c485 : quick 485 = true := by decide +kernel
theorem c486 : quick 486 = true := by decide +kernel
theorem c487 : quick 487 = true := by decide +kernel
theorem c488 : quick 488 = true := by decide +kernel
theorem c489 : quick 489 = true := by decide +kernel
theorem c490 : quick 490 = true := by decide +kernel
theorem c491 : quick 491 = true := by decide +kernel
def batchShortMap005 : List Nat := [480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491]
theorem proofShortMap005 : batchShortMap005.all quick = true := by
  simp only [batchShortMap005,List.all_cons,List.all_nil,Bool.and_self,c480,c481,c482,c483,c484,c485,c486,c487,c488,c489,c490,c491]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap005
