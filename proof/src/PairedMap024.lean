import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c741 : paired 741 = true := by decide +kernel
theorem c742 : paired 742 = true := by decide +kernel
theorem c743 : paired 743 = true := by decide +kernel
theorem c744 : paired 744 = true := by decide +kernel
theorem c745 : paired 745 = true := by decide +kernel
theorem c746 : paired 746 = true := by decide +kernel
theorem c747 : paired 747 = true := by decide +kernel
theorem c748 : paired 748 = true := by decide +kernel
def batchPairedMap024 : List Nat := [741, 742, 743, 744, 745, 746, 747, 748]
theorem proofPairedMap024 : batchPairedMap024.all paired = true := by
  simp only [batchPairedMap024,List.all_cons,List.all_nil,Bool.and_self,c741,c742,c743,c744,c745,c746,c747,c748]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap024
