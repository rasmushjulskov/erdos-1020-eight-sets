import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c904 : quick 904 = true := by decide +kernel
theorem c905 : quick 905 = true := by decide +kernel
theorem c906 : quick 906 = true := by decide +kernel
theorem c907 : quick 907 = true := by decide +kernel
theorem c908 : quick 908 = true := by decide +kernel
theorem c909 : quick 909 = true := by decide +kernel
theorem c910 : quick 910 = true := by decide +kernel
theorem c911 : quick 911 = true := by decide +kernel
theorem c912 : quick 912 = true := by decide +kernel
theorem c913 : quick 913 = true := by decide +kernel
theorem c914 : quick 914 = true := by decide +kernel
theorem c915 : quick 915 = true := by decide +kernel
def batchShortMap018 : List Nat := [904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915]
theorem proofShortMap018 : batchShortMap018.all quick = true := by
  simp only [batchShortMap018,List.all_cons,List.all_nil,Bool.and_self,c904,c905,c906,c907,c908,c909,c910,c911,c912,c913,c914,c915]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap018
