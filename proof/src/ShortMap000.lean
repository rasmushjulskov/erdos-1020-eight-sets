import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c419 : quick 419 = true := by decide +kernel
theorem c420 : quick 420 = true := by decide +kernel
theorem c421 : quick 421 = true := by decide +kernel
theorem c422 : quick 422 = true := by decide +kernel
theorem c423 : quick 423 = true := by decide +kernel
theorem c424 : quick 424 = true := by decide +kernel
theorem c425 : quick 425 = true := by decide +kernel
theorem c426 : quick 426 = true := by decide +kernel
theorem c427 : quick 427 = true := by decide +kernel
theorem c428 : quick 428 = true := by decide +kernel
theorem c429 : quick 429 = true := by decide +kernel
theorem c430 : quick 430 = true := by decide +kernel
def batchShortMap000 : List Nat := [419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430]
theorem proofShortMap000 : batchShortMap000.all quick = true := by
  simp only [batchShortMap000,List.all_cons,List.all_nil,Bool.and_self,c419,c420,c421,c422,c423,c424,c425,c426,c427,c428,c429,c430]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap000
