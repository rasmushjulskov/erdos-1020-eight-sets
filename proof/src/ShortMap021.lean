import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c940 : quick 940 = true := by decide +kernel
theorem c941 : quick 941 = true := by decide +kernel
theorem c942 : quick 942 = true := by decide +kernel
theorem c943 : quick 943 = true := by decide +kernel
theorem c944 : quick 944 = true := by decide +kernel
theorem c945 : quick 945 = true := by decide +kernel
theorem c946 : quick 946 = true := by decide +kernel
theorem c947 : quick 947 = true := by decide +kernel
theorem c948 : quick 948 = true := by decide +kernel
theorem c949 : quick 949 = true := by decide +kernel
theorem c950 : quick 950 = true := by decide +kernel
theorem c951 : quick 951 = true := by decide +kernel
def batchShortMap021 : List Nat := [940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951]
theorem proofShortMap021 : batchShortMap021.all quick = true := by
  simp only [batchShortMap021,List.all_cons,List.all_nil,Bool.and_self,c940,c941,c942,c943,c944,c945,c946,c947,c948,c949,c950,c951]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap021
