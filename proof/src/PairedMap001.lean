import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c539 : paired 539 = true := by decide +kernel
theorem c540 : paired 540 = true := by decide +kernel
theorem c543 : paired 543 = true := by decide +kernel
theorem c544 : paired 544 = true := by decide +kernel
theorem c545 : paired 545 = true := by decide +kernel
theorem c546 : paired 546 = true := by decide +kernel
theorem c547 : paired 547 = true := by decide +kernel
theorem c548 : paired 548 = true := by decide +kernel
def batchPairedMap001 : List Nat := [539, 540, 543, 544, 545, 546, 547, 548]
theorem proofPairedMap001 : batchPairedMap001.all paired = true := by
  simp only [batchPairedMap001,List.all_cons,List.all_nil,Bool.and_self,c539,c540,c543,c544,c545,c546,c547,c548]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap001
