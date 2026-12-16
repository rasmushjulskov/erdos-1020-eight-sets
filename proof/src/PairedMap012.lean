import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c644 : paired 644 = true := by decide +kernel
theorem c645 : paired 645 = true := by decide +kernel
theorem c646 : paired 646 = true := by decide +kernel
theorem c647 : paired 647 = true := by decide +kernel
theorem c648 : paired 648 = true := by decide +kernel
theorem c649 : paired 649 = true := by decide +kernel
theorem c650 : paired 650 = true := by decide +kernel
theorem c651 : paired 651 = true := by decide +kernel
def batchPairedMap012 : List Nat := [644, 645, 646, 647, 648, 649, 650, 651]
theorem proofPairedMap012 : batchPairedMap012.all paired = true := by
  simp only [batchPairedMap012,List.all_cons,List.all_nil,Bool.and_self,c644,c645,c646,c647,c648,c649,c650,c651]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap012
