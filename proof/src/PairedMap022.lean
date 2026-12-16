import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c725 : paired 725 = true := by decide +kernel
theorem c726 : paired 726 = true := by decide +kernel
theorem c727 : paired 727 = true := by decide +kernel
theorem c728 : paired 728 = true := by decide +kernel
theorem c729 : paired 729 = true := by decide +kernel
theorem c730 : paired 730 = true := by decide +kernel
theorem c731 : paired 731 = true := by decide +kernel
theorem c732 : paired 732 = true := by decide +kernel
def batchPairedMap022 : List Nat := [725, 726, 727, 728, 729, 730, 731, 732]
theorem proofPairedMap022 : batchPairedMap022.all paired = true := by
  simp only [batchPairedMap022,List.all_cons,List.all_nil,Bool.and_self,c725,c726,c727,c728,c729,c730,c731,c732]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap022
