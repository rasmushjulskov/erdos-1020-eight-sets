import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c443 : quick 443 = true := by decide +kernel
theorem c444 : quick 444 = true := by decide +kernel
theorem c445 : quick 445 = true := by decide +kernel
theorem c446 : quick 446 = true := by decide +kernel
theorem c447 : quick 447 = true := by decide +kernel
theorem c448 : quick 448 = true := by decide +kernel
theorem c449 : quick 449 = true := by decide +kernel
theorem c450 : quick 450 = true := by decide +kernel
theorem c451 : quick 451 = true := by decide +kernel
theorem c452 : quick 452 = true := by decide +kernel
theorem c453 : quick 453 = true := by decide +kernel
theorem c454 : quick 454 = true := by decide +kernel
def batchShortMap002 : List Nat := [443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454]
theorem proofShortMap002 : batchShortMap002.all quick = true := by
  simp only [batchShortMap002,List.all_cons,List.all_nil,Bool.and_self,c443,c444,c445,c446,c447,c448,c449,c450,c451,c452,c453,c454]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap002
