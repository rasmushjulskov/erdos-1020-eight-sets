import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c609 : paired 609 = true := by decide +kernel
theorem c610 : paired 610 = true := by decide +kernel
theorem c611 : paired 611 = true := by decide +kernel
theorem c612 : paired 612 = true := by decide +kernel
theorem c613 : paired 613 = true := by decide +kernel
theorem c615 : paired 615 = true := by decide +kernel
theorem c616 : paired 616 = true := by decide +kernel
theorem c617 : paired 617 = true := by decide +kernel
def batchPairedMap008 : List Nat := [609, 610, 611, 612, 613, 615, 616, 617]
theorem proofPairedMap008 : batchPairedMap008.all paired = true := by
  simp only [batchPairedMap008,List.all_cons,List.all_nil,Bool.and_self,c609,c610,c611,c612,c613,c615,c616,c617]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap008
