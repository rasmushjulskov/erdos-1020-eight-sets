import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c456 : quick 456 = true := by decide +kernel
theorem c457 : quick 457 = true := by decide +kernel
theorem c458 : quick 458 = true := by decide +kernel
theorem c459 : quick 459 = true := by decide +kernel
theorem c460 : quick 460 = true := by decide +kernel
theorem c461 : quick 461 = true := by decide +kernel
theorem c462 : quick 462 = true := by decide +kernel
theorem c463 : quick 463 = true := by decide +kernel
theorem c464 : quick 464 = true := by decide +kernel
theorem c465 : quick 465 = true := by decide +kernel
theorem c466 : quick 466 = true := by decide +kernel
theorem c467 : quick 467 = true := by decide +kernel
def batchShortMap003 : List Nat := [456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467]
theorem proofShortMap003 : batchShortMap003.all quick = true := by
  simp only [batchShortMap003,List.all_cons,List.all_nil,Bool.and_self,c456,c457,c458,c459,c460,c461,c462,c463,c464,c465,c466,c467]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap003
