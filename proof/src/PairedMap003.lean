import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c558 : paired 558 = true := by decide +kernel
theorem c560 : paired 560 = true := by decide +kernel
theorem c561 : paired 561 = true := by decide +kernel
theorem c563 : paired 563 = true := by decide +kernel
theorem c564 : paired 564 = true := by decide +kernel
theorem c565 : paired 565 = true := by decide +kernel
theorem c566 : paired 566 = true := by decide +kernel
theorem c568 : paired 568 = true := by decide +kernel
def batchPairedMap003 : List Nat := [558, 560, 561, 563, 564, 565, 566, 568]
theorem proofPairedMap003 : batchPairedMap003.all paired = true := by
  simp only [batchPairedMap003,List.all_cons,List.all_nil,Bool.and_self,c558,c560,c561,c563,c564,c565,c566,c568]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap003
