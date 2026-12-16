import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c757 : paired 757 = true := by decide +kernel
theorem c758 : paired 758 = true := by decide +kernel
theorem c759 : paired 759 = true := by decide +kernel
theorem c760 : paired 760 = true := by decide +kernel
theorem c761 : paired 761 = true := by decide +kernel
theorem c762 : paired 762 = true := by decide +kernel
theorem c763 : paired 763 = true := by decide +kernel
theorem c764 : paired 764 = true := by decide +kernel
def batchPairedMap026 : List Nat := [757, 758, 759, 760, 761, 762, 763, 764]
theorem proofPairedMap026 : batchPairedMap026.all paired = true := by
  simp only [batchPairedMap026,List.all_cons,List.all_nil,Bool.and_self,c757,c758,c759,c760,c761,c762,c763,c764]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofPairedMap026
