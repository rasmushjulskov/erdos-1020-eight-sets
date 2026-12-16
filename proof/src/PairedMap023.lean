import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c733 : paired 733 = true := by decide +kernel
theorem c734 : paired 734 = true := by decide +kernel
theorem c735 : paired 735 = true := by decide +kernel
theorem c736 : paired 736 = true := by decide +kernel
theorem c737 : paired 737 = true := by decide +kernel
theorem c738 : paired 738 = true := by decide +kernel
theorem c739 : paired 739 = true := by decide +kernel
theorem c740 : paired 740 = true := by decide +kernel
def batchPairedMap023 : List Nat := [733, 734, 735, 736, 737, 738, 739, 740]
theorem proofPairedMap023 : batchPairedMap023.all paired = true := by
  simp only [batchPairedMap023,List.all_cons,List.all_nil,Bool.and_self,c733,c734,c735,c736,c737,c738,c739,c740]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap023
