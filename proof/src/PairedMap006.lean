import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c590 : paired 590 = true := by decide +kernel
theorem c591 : paired 591 = true := by decide +kernel
theorem c592 : paired 592 = true := by decide +kernel
theorem c594 : paired 594 = true := by decide +kernel
theorem c596 : paired 596 = true := by decide +kernel
theorem c597 : paired 597 = true := by decide +kernel
theorem c599 : paired 599 = true := by decide +kernel
theorem c600 : paired 600 = true := by decide +kernel
def batchPairedMap006 : List Nat := [590, 591, 592, 594, 596, 597, 599, 600]
theorem proofPairedMap006 : batchPairedMap006.all paired = true := by
  simp only [batchPairedMap006,List.all_cons,List.all_nil,Bool.and_self,c590,c591,c592,c594,c596,c597,c599,c600]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap006
