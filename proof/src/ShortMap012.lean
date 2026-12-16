import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c829 : quick 829 = true := by decide +kernel
theorem c830 : quick 830 = true := by decide +kernel
theorem c832 : quick 832 = true := by decide +kernel
theorem c833 : quick 833 = true := by decide +kernel
theorem c834 : quick 834 = true := by decide +kernel
theorem c835 : quick 835 = true := by decide +kernel
theorem c836 : quick 836 = true := by decide +kernel
theorem c837 : quick 837 = true := by decide +kernel
theorem c838 : quick 838 = true := by decide +kernel
theorem c839 : quick 839 = true := by decide +kernel
theorem c840 : quick 840 = true := by decide +kernel
theorem c842 : quick 842 = true := by decide +kernel
def batchShortMap012 : List Nat := [829, 830, 832, 833, 834, 835, 836, 837, 838, 839, 840, 842]
theorem proofShortMap012 : batchShortMap012.all quick = true := by
  simp only [batchShortMap012,List.all_cons,List.all_nil,Bool.and_self,c829,c830,c832,c833,c834,c835,c836,c837,c838,c839,c840,c842]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap012
