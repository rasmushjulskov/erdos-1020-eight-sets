import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c668 : paired 668 = true := by decide +kernel
theorem c669 : paired 669 = true := by decide +kernel
theorem c670 : paired 670 = true := by decide +kernel
theorem c671 : paired 671 = true := by decide +kernel
theorem c672 : paired 672 = true := by decide +kernel
theorem c673 : paired 673 = true := by decide +kernel
theorem c674 : paired 674 = true := by decide +kernel
theorem c675 : paired 675 = true := by decide +kernel
def batchPairedMap015 : List Nat := [668, 669, 670, 671, 672, 673, 674, 675]
theorem proofPairedMap015 : batchPairedMap015.all paired = true := by
  simp only [batchPairedMap015,List.all_cons,List.all_nil,Bool.and_self,c668,c669,c670,c671,c672,c673,c674,c675]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap015
