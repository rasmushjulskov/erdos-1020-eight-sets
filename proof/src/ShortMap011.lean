import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c816 : quick 816 = true := by decide +kernel
theorem c818 : quick 818 = true := by decide +kernel
theorem c819 : quick 819 = true := by decide +kernel
theorem c820 : quick 820 = true := by decide +kernel
theorem c821 : quick 821 = true := by decide +kernel
theorem c822 : quick 822 = true := by decide +kernel
theorem c823 : quick 823 = true := by decide +kernel
theorem c824 : quick 824 = true := by decide +kernel
theorem c825 : quick 825 = true := by decide +kernel
theorem c826 : quick 826 = true := by decide +kernel
theorem c827 : quick 827 = true := by decide +kernel
theorem c828 : quick 828 = true := by decide +kernel
def batchShortMap011 : List Nat := [816, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828]
theorem proofShortMap011 : batchShortMap011.all quick = true := by
  simp only [batchShortMap011,List.all_cons,List.all_nil,Bool.and_self,c816,c818,c819,c820,c821,c822,c823,c824,c825,c826,c827,c828]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap011
