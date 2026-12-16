import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c504 : quick 504 = true := by decide +kernel
theorem c505 : quick 505 = true := by decide +kernel
theorem c506 : quick 506 = true := by decide +kernel
theorem c507 : quick 507 = true := by decide +kernel
theorem c508 : quick 508 = true := by decide +kernel
theorem c509 : quick 509 = true := by decide +kernel
theorem c510 : quick 510 = true := by decide +kernel
theorem c511 : quick 511 = true := by decide +kernel
theorem c512 : quick 512 = true := by decide +kernel
theorem c513 : quick 513 = true := by decide +kernel
theorem c514 : quick 514 = true := by decide +kernel
theorem c515 : quick 515 = true := by decide +kernel
def batchShortMap007 : List Nat := [504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515]
theorem proofShortMap007 : batchShortMap007.all quick = true := by
  simp only [batchShortMap007,List.all_cons,List.all_nil,Bool.and_self,c504,c505,c506,c507,c508,c509,c510,c511,c512,c513,c514,c515]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap007
