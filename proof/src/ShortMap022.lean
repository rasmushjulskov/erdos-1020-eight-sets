import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c952 : quick 952 = true := by decide +kernel
theorem c953 : quick 953 = true := by decide +kernel
theorem c954 : quick 954 = true := by decide +kernel
theorem c955 : quick 955 = true := by decide +kernel
theorem c957 : quick 957 = true := by decide +kernel
theorem c959 : quick 959 = true := by decide +kernel
theorem c960 : quick 960 = true := by decide +kernel
theorem c961 : quick 961 = true := by decide +kernel
theorem c962 : quick 962 = true := by decide +kernel
theorem c963 : quick 963 = true := by decide +kernel
theorem c964 : quick 964 = true := by decide +kernel
theorem c965 : quick 965 = true := by decide +kernel
def batchShortMap022 : List Nat := [952, 953, 954, 955, 957, 959, 960, 961, 962, 963, 964, 965]
theorem proofShortMap022 : batchShortMap022.all quick = true := by
  simp only [batchShortMap022,List.all_cons,List.all_nil,Bool.and_self,c952,c953,c954,c955,c957,c959,c960,c961,c962,c963,c964,c965]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap022
