import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c717 : paired 717 = true := by decide +kernel
theorem c718 : paired 718 = true := by decide +kernel
theorem c719 : paired 719 = true := by decide +kernel
theorem c720 : paired 720 = true := by decide +kernel
theorem c721 : paired 721 = true := by decide +kernel
theorem c722 : paired 722 = true := by decide +kernel
theorem c723 : paired 723 = true := by decide +kernel
theorem c724 : paired 724 = true := by decide +kernel
def batchPairedMap021 : List Nat := [717, 718, 719, 720, 721, 722, 723, 724]
theorem proofPairedMap021 : batchPairedMap021.all paired = true := by
  simp only [batchPairedMap021,List.all_cons,List.all_nil,Bool.and_self,c717,c718,c719,c720,c721,c722,c723,c724]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap021
