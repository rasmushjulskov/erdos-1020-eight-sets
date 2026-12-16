import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c579 : paired 579 = true := by decide +kernel
theorem c580 : paired 580 = true := by decide +kernel
theorem c582 : paired 582 = true := by decide +kernel
theorem c583 : paired 583 = true := by decide +kernel
theorem c585 : paired 585 = true := by decide +kernel
theorem c586 : paired 586 = true := by decide +kernel
theorem c588 : paired 588 = true := by decide +kernel
theorem c589 : paired 589 = true := by decide +kernel
def batchPairedMap005 : List Nat := [579, 580, 582, 583, 585, 586, 588, 589]
theorem proofPairedMap005 : batchPairedMap005.all paired = true := by
  simp only [batchPairedMap005,List.all_cons,List.all_nil,Bool.and_self,c579,c580,c582,c583,c585,c586,c588,c589]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap005
