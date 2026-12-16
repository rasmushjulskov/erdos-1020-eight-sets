import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c528 : paired 528 = true := by decide +kernel
theorem c530 : paired 530 = true := by decide +kernel
theorem c531 : paired 531 = true := by decide +kernel
theorem c532 : paired 532 = true := by decide +kernel
theorem c534 : paired 534 = true := by decide +kernel
theorem c535 : paired 535 = true := by decide +kernel
theorem c537 : paired 537 = true := by decide +kernel
theorem c538 : paired 538 = true := by decide +kernel
def batchPairedMap000 : List Nat := [528, 530, 531, 532, 534, 535, 537, 538]
theorem proofPairedMap000 : batchPairedMap000.all paired = true := by
  simp only [batchPairedMap000,List.all_cons,List.all_nil,Bool.and_self,c528,c530,c531,c532,c534,c535,c537,c538]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap000
