import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c652 : paired 652 = true := by decide +kernel
theorem c653 : paired 653 = true := by decide +kernel
theorem c654 : paired 654 = true := by decide +kernel
theorem c655 : paired 655 = true := by decide +kernel
theorem c656 : paired 656 = true := by decide +kernel
theorem c657 : paired 657 = true := by decide +kernel
theorem c658 : paired 658 = true := by decide +kernel
theorem c659 : paired 659 = true := by decide +kernel
def batchPairedMap013 : List Nat := [652, 653, 654, 655, 656, 657, 658, 659]
theorem proofPairedMap013 : batchPairedMap013.all paired = true := by
  simp only [batchPairedMap013,List.all_cons,List.all_nil,Bool.and_self,c652,c653,c654,c655,c656,c657,c658,c659]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap013
