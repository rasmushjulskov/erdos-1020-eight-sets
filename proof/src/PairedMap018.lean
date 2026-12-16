import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c692 : paired 692 = true := by decide +kernel
theorem c693 : paired 693 = true := by decide +kernel
theorem c694 : paired 694 = true := by decide +kernel
theorem c695 : paired 695 = true := by decide +kernel
theorem c696 : paired 696 = true := by decide +kernel
theorem c697 : paired 697 = true := by decide +kernel
theorem c698 : paired 698 = true := by decide +kernel
theorem c699 : paired 699 = true := by decide +kernel
def batchPairedMap018 : List Nat := [692, 693, 694, 695, 696, 697, 698, 699]
theorem proofPairedMap018 : batchPairedMap018.all paired = true := by
  simp only [batchPairedMap018,List.all_cons,List.all_nil,Bool.and_self,c692,c693,c694,c695,c696,c697,c698,c699]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap018
