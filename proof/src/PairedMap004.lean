import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c569 : paired 569 = true := by decide +kernel
theorem c571 : paired 571 = true := by decide +kernel
theorem c572 : paired 572 = true := by decide +kernel
theorem c574 : paired 574 = true := by decide +kernel
theorem c575 : paired 575 = true := by decide +kernel
theorem c576 : paired 576 = true := by decide +kernel
theorem c577 : paired 577 = true := by decide +kernel
theorem c578 : paired 578 = true := by decide +kernel
def batchPairedMap004 : List Nat := [569, 571, 572, 574, 575, 576, 577, 578]
theorem proofPairedMap004 : batchPairedMap004.all paired = true := by
  simp only [batchPairedMap004,List.all_cons,List.all_nil,Bool.and_self,c569,c571,c572,c574,c575,c576,c577,c578]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap004
