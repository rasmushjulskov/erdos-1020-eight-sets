import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c701 : paired 701 = true := by decide +kernel
theorem c702 : paired 702 = true := by decide +kernel
theorem c703 : paired 703 = true := by decide +kernel
theorem c704 : paired 704 = true := by decide +kernel
theorem c705 : paired 705 = true := by decide +kernel
theorem c706 : paired 706 = true := by decide +kernel
theorem c707 : paired 707 = true := by decide +kernel
theorem c708 : paired 708 = true := by decide +kernel
def batchPairedMap019 : List Nat := [701, 702, 703, 704, 705, 706, 707, 708]
theorem proofPairedMap019 : batchPairedMap019.all paired = true := by
  simp only [batchPairedMap019,List.all_cons,List.all_nil,Bool.and_self,c701,c702,c703,c704,c705,c706,c707,c708]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap019
