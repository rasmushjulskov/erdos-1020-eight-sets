import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c684 : paired 684 = true := by decide +kernel
theorem c685 : paired 685 = true := by decide +kernel
theorem c686 : paired 686 = true := by decide +kernel
theorem c687 : paired 687 = true := by decide +kernel
theorem c688 : paired 688 = true := by decide +kernel
theorem c689 : paired 689 = true := by decide +kernel
theorem c690 : paired 690 = true := by decide +kernel
theorem c691 : paired 691 = true := by decide +kernel
def batchPairedMap017 : List Nat := [684, 685, 686, 687, 688, 689, 690, 691]
theorem proofPairedMap017 : batchPairedMap017.all paired = true := by
  simp only [batchPairedMap017,List.all_cons,List.all_nil,Bool.and_self,c684,c685,c686,c687,c688,c689,c690,c691]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap017
