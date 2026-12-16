import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c601 : paired 601 = true := by decide +kernel
theorem c602 : paired 602 = true := by decide +kernel
theorem c603 : paired 603 = true := by decide +kernel
theorem c604 : paired 604 = true := by decide +kernel
theorem c605 : paired 605 = true := by decide +kernel
theorem c606 : paired 606 = true := by decide +kernel
theorem c607 : paired 607 = true := by decide +kernel
theorem c608 : paired 608 = true := by decide +kernel
def batchPairedMap007 : List Nat := [601, 602, 603, 604, 605, 606, 607, 608]
theorem proofPairedMap007 : batchPairedMap007.all paired = true := by
  simp only [batchPairedMap007,List.all_cons,List.all_nil,Bool.and_self,c601,c602,c603,c604,c605,c606,c607,c608]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap007
