import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c635 : paired 635 = true := by decide +kernel
theorem c636 : paired 636 = true := by decide +kernel
theorem c637 : paired 637 = true := by decide +kernel
theorem c638 : paired 638 = true := by decide +kernel
theorem c639 : paired 639 = true := by decide +kernel
theorem c640 : paired 640 = true := by decide +kernel
theorem c641 : paired 641 = true := by decide +kernel
theorem c643 : paired 643 = true := by decide +kernel
def batchPairedMap011 : List Nat := [635, 636, 637, 638, 639, 640, 641, 643]
theorem proofPairedMap011 : batchPairedMap011.all paired = true := by
  simp only [batchPairedMap011,List.all_cons,List.all_nil,Bool.and_self,c635,c636,c637,c638,c639,c640,c641,c643]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap011
