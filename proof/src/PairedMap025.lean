import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c749 : paired 749 = true := by decide +kernel
theorem c750 : paired 750 = true := by decide +kernel
theorem c751 : paired 751 = true := by decide +kernel
theorem c752 : paired 752 = true := by decide +kernel
theorem c753 : paired 753 = true := by decide +kernel
theorem c754 : paired 754 = true := by decide +kernel
theorem c755 : paired 755 = true := by decide +kernel
theorem c756 : paired 756 = true := by decide +kernel
def batchPairedMap025 : List Nat := [749, 750, 751, 752, 753, 754, 755, 756]
theorem proofPairedMap025 : batchPairedMap025.all paired = true := by
  simp only [batchPairedMap025,List.all_cons,List.all_nil,Bool.and_self,c749,c750,c751,c752,c753,c754,c755,c756]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap025
