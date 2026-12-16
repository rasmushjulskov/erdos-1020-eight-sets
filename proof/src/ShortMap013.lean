import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c843 : quick 843 = true := by decide +kernel
theorem c844 : quick 844 = true := by decide +kernel
theorem c845 : quick 845 = true := by decide +kernel
theorem c846 : quick 846 = true := by decide +kernel
theorem c847 : quick 847 = true := by decide +kernel
theorem c848 : quick 848 = true := by decide +kernel
theorem c849 : quick 849 = true := by decide +kernel
theorem c850 : quick 850 = true := by decide +kernel
theorem c851 : quick 851 = true := by decide +kernel
theorem c852 : quick 852 = true := by decide +kernel
theorem c853 : quick 853 = true := by decide +kernel
theorem c855 : quick 855 = true := by decide +kernel
def batchShortMap013 : List Nat := [843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 855]
theorem proofShortMap013 : batchShortMap013.all quick = true := by
  simp only [batchShortMap013,List.all_cons,List.all_nil,Bool.and_self,c843,c844,c845,c846,c847,c848,c849,c850,c851,c852,c853,c855]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap013
