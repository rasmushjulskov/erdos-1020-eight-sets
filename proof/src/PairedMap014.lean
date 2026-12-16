import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c660 : paired 660 = true := by decide +kernel
theorem c661 : paired 661 = true := by decide +kernel
theorem c662 : paired 662 = true := by decide +kernel
theorem c663 : paired 663 = true := by decide +kernel
theorem c664 : paired 664 = true := by decide +kernel
theorem c665 : paired 665 = true := by decide +kernel
theorem c666 : paired 666 = true := by decide +kernel
theorem c667 : paired 667 = true := by decide +kernel
def batchPairedMap014 : List Nat := [660, 661, 662, 663, 664, 665, 666, 667]
theorem proofPairedMap014 : batchPairedMap014.all paired = true := by
  simp only [batchPairedMap014,List.all_cons,List.all_nil,Bool.and_self,c660,c661,c662,c663,c664,c665,c666,c667]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap014
