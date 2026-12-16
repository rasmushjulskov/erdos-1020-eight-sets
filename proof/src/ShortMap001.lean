import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c431 : quick 431 = true := by decide +kernel
theorem c432 : quick 432 = true := by decide +kernel
theorem c433 : quick 433 = true := by decide +kernel
theorem c434 : quick 434 = true := by decide +kernel
theorem c435 : quick 435 = true := by decide +kernel
theorem c436 : quick 436 = true := by decide +kernel
theorem c437 : quick 437 = true := by decide +kernel
theorem c438 : quick 438 = true := by decide +kernel
theorem c439 : quick 439 = true := by decide +kernel
theorem c440 : quick 440 = true := by decide +kernel
theorem c441 : quick 441 = true := by decide +kernel
theorem c442 : quick 442 = true := by decide +kernel
def batchShortMap001 : List Nat := [431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442]
theorem proofShortMap001 : batchShortMap001.all quick = true := by
  simp only [batchShortMap001,List.all_cons,List.all_nil,Bool.and_self,c431,c432,c433,c434,c435,c436,c437,c438,c439,c440,c441,c442]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap001
