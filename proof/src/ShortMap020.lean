import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c928 : quick 928 = true := by decide +kernel
theorem c929 : quick 929 = true := by decide +kernel
theorem c930 : quick 930 = true := by decide +kernel
theorem c931 : quick 931 = true := by decide +kernel
theorem c932 : quick 932 = true := by decide +kernel
theorem c933 : quick 933 = true := by decide +kernel
theorem c934 : quick 934 = true := by decide +kernel
theorem c935 : quick 935 = true := by decide +kernel
theorem c936 : quick 936 = true := by decide +kernel
theorem c937 : quick 937 = true := by decide +kernel
theorem c938 : quick 938 = true := by decide +kernel
theorem c939 : quick 939 = true := by decide +kernel
def batchShortMap020 : List Nat := [928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939]
theorem proofShortMap020 : batchShortMap020.all quick = true := by
  simp only [batchShortMap020,List.all_cons,List.all_nil,Bool.and_self,c928,c929,c930,c931,c932,c933,c934,c935,c936,c937,c938,c939]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap020
