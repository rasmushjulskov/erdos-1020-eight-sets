import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c627 : paired 627 = true := by decide +kernel
theorem c628 : paired 628 = true := by decide +kernel
theorem c629 : paired 629 = true := by decide +kernel
theorem c630 : paired 630 = true := by decide +kernel
theorem c631 : paired 631 = true := by decide +kernel
theorem c632 : paired 632 = true := by decide +kernel
theorem c633 : paired 633 = true := by decide +kernel
theorem c634 : paired 634 = true := by decide +kernel
def batchPairedMap010 : List Nat := [627, 628, 629, 630, 631, 632, 633, 634]
theorem proofPairedMap010 : batchPairedMap010.all paired = true := by
  simp only [batchPairedMap010,List.all_cons,List.all_nil,Bool.and_self,c627,c628,c629,c630,c631,c632,c633,c634]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap010
