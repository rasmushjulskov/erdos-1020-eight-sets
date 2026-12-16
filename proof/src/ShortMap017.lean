import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c892 : quick 892 = true := by decide +kernel
theorem c893 : quick 893 = true := by decide +kernel
theorem c894 : quick 894 = true := by decide +kernel
theorem c895 : quick 895 = true := by decide +kernel
theorem c896 : quick 896 = true := by decide +kernel
theorem c897 : quick 897 = true := by decide +kernel
theorem c898 : quick 898 = true := by decide +kernel
theorem c899 : quick 899 = true := by decide +kernel
theorem c900 : quick 900 = true := by decide +kernel
theorem c901 : quick 901 = true := by decide +kernel
theorem c902 : quick 902 = true := by decide +kernel
theorem c903 : quick 903 = true := by decide +kernel
def batchShortMap017 : List Nat := [892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903]
theorem proofShortMap017 : batchShortMap017.all quick = true := by
  simp only [batchShortMap017,List.all_cons,List.all_nil,Bool.and_self,c892,c893,c894,c895,c896,c897,c898,c899,c900,c901,c902,c903]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap017
