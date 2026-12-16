import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c492 : quick 492 = true := by decide +kernel
theorem c493 : quick 493 = true := by decide +kernel
theorem c494 : quick 494 = true := by decide +kernel
theorem c495 : quick 495 = true := by decide +kernel
theorem c496 : quick 496 = true := by decide +kernel
theorem c497 : quick 497 = true := by decide +kernel
theorem c498 : quick 498 = true := by decide +kernel
theorem c499 : quick 499 = true := by decide +kernel
theorem c500 : quick 500 = true := by decide +kernel
theorem c501 : quick 501 = true := by decide +kernel
theorem c502 : quick 502 = true := by decide +kernel
theorem c503 : quick 503 = true := by decide +kernel
def batchShortMap006 : List Nat := [492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503]
theorem proofShortMap006 : batchShortMap006.all quick = true := by
  simp only [batchShortMap006,List.all_cons,List.all_nil,Bool.and_self,c492,c493,c494,c495,c496,c497,c498,c499,c500,c501,c502,c503]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap006
