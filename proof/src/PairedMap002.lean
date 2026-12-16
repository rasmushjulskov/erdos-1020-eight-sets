import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c549 : paired 549 = true := by decide +kernel
theorem c551 : paired 551 = true := by decide +kernel
theorem c552 : paired 552 = true := by decide +kernel
theorem c553 : paired 553 = true := by decide +kernel
theorem c554 : paired 554 = true := by decide +kernel
theorem c555 : paired 555 = true := by decide +kernel
theorem c556 : paired 556 = true := by decide +kernel
theorem c557 : paired 557 = true := by decide +kernel
def batchPairedMap002 : List Nat := [549, 551, 552, 553, 554, 555, 556, 557]
theorem proofPairedMap002 : batchPairedMap002.all paired = true := by
  simp only [batchPairedMap002,List.all_cons,List.all_nil,Bool.and_self,c549,c551,c552,c553,c554,c555,c556,c557]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap002
