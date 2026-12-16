import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c765 : paired 765 = true := by decide +kernel
theorem c766 : paired 766 = true := by decide +kernel
theorem c767 : paired 767 = true := by decide +kernel
theorem c768 : paired 768 = true := by decide +kernel
def batchPairedMap027 : List Nat := [765, 766, 767, 768]
theorem proofPairedMap027 : batchPairedMap027.all paired = true := by
  simp only [batchPairedMap027,List.all_cons,List.all_nil,Bool.and_self,c765,c766,c767,c768]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap027
