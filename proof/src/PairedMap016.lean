import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c676 : paired 676 = true := by decide +kernel
theorem c677 : paired 677 = true := by decide +kernel
theorem c678 : paired 678 = true := by decide +kernel
theorem c679 : paired 679 = true := by decide +kernel
theorem c680 : paired 680 = true := by decide +kernel
theorem c681 : paired 681 = true := by decide +kernel
theorem c682 : paired 682 = true := by decide +kernel
theorem c683 : paired 683 = true := by decide +kernel
def batchPairedMap016 : List Nat := [676, 677, 678, 679, 680, 681, 682, 683]
theorem proofPairedMap016 : batchPairedMap016.all paired = true := by
  simp only [batchPairedMap016,List.all_cons,List.all_nil,Bool.and_self,c676,c677,c678,c679,c680,c681,c682,c683]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap016
