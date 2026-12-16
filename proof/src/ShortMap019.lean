import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c916 : quick 916 = true := by decide +kernel
theorem c917 : quick 917 = true := by decide +kernel
theorem c918 : quick 918 = true := by decide +kernel
theorem c919 : quick 919 = true := by decide +kernel
theorem c920 : quick 920 = true := by decide +kernel
theorem c921 : quick 921 = true := by decide +kernel
theorem c922 : quick 922 = true := by decide +kernel
theorem c923 : quick 923 = true := by decide +kernel
theorem c924 : quick 924 = true := by decide +kernel
theorem c925 : quick 925 = true := by decide +kernel
theorem c926 : quick 926 = true := by decide +kernel
theorem c927 : quick 927 = true := by decide +kernel
def batchShortMap019 : List Nat := [916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927]
theorem proofShortMap019 : batchShortMap019.all quick = true := by
  simp only [batchShortMap019,List.all_cons,List.all_nil,Bool.and_self,c916,c917,c918,c919,c920,c921,c922,c923,c924,c925,c926,c927]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap019
