import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c619 : paired 619 = true := by decide +kernel
theorem c620 : paired 620 = true := by decide +kernel
theorem c621 : paired 621 = true := by decide +kernel
theorem c622 : paired 622 = true := by decide +kernel
theorem c623 : paired 623 = true := by decide +kernel
theorem c624 : paired 624 = true := by decide +kernel
theorem c625 : paired 625 = true := by decide +kernel
theorem c626 : paired 626 = true := by decide +kernel
def batchPairedMap009 : List Nat := [619, 620, 621, 622, 623, 624, 625, 626]
theorem proofPairedMap009 : batchPairedMap009.all paired = true := by
  simp only [batchPairedMap009,List.all_cons,List.all_nil,Bool.and_self,c619,c620,c621,c622,c623,c624,c625,c626]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap009
