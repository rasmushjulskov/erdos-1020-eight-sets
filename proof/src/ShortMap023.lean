import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c966 : quick 966 = true := by decide +kernel
theorem c967 : quick 967 = true := by decide +kernel
theorem c968 : quick 968 = true := by decide +kernel
theorem c969 : quick 969 = true := by decide +kernel
theorem c970 : quick 970 = true := by decide +kernel
theorem c971 : quick 971 = true := by decide +kernel
theorem c972 : quick 972 = true := by decide +kernel
theorem c973 : quick 973 = true := by decide +kernel
theorem c974 : quick 974 = true := by decide +kernel
theorem c975 : quick 975 = true := by decide +kernel
theorem c976 : quick 976 = true := by decide +kernel
theorem c977 : quick 977 = true := by decide +kernel
def batchShortMap023 : List Nat := [966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977]
theorem proofShortMap023 : batchShortMap023.all quick = true := by
  simp only [batchShortMap023,List.all_cons,List.all_nil,Bool.and_self,c966,c967,c968,c969,c970,c971,c972,c973,c974,c975,c976,c977]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap023
