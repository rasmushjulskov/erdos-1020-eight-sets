import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c709 : paired 709 = true := by decide +kernel
theorem c710 : paired 710 = true := by decide +kernel
theorem c711 : paired 711 = true := by decide +kernel
theorem c712 : paired 712 = true := by decide +kernel
theorem c713 : paired 713 = true := by decide +kernel
theorem c714 : paired 714 = true := by decide +kernel
theorem c715 : paired 715 = true := by decide +kernel
theorem c716 : paired 716 = true := by decide +kernel
def batchPairedMap020 : List Nat := [709, 710, 711, 712, 713, 714, 715, 716]
theorem proofPairedMap020 : batchPairedMap020.all paired = true := by
  simp only [batchPairedMap020,List.all_cons,List.all_nil,Bool.and_self,c709,c710,c711,c712,c713,c714,c715,c716]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap020
