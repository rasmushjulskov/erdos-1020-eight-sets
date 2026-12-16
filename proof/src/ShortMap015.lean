import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c868 : quick 868 = true := by decide +kernel
theorem c869 : quick 869 = true := by decide +kernel
theorem c870 : quick 870 = true := by decide +kernel
theorem c871 : quick 871 = true := by decide +kernel
theorem c872 : quick 872 = true := by decide +kernel
theorem c873 : quick 873 = true := by decide +kernel
theorem c874 : quick 874 = true := by decide +kernel
theorem c875 : quick 875 = true := by decide +kernel
theorem c876 : quick 876 = true := by decide +kernel
theorem c877 : quick 877 = true := by decide +kernel
theorem c878 : quick 878 = true := by decide +kernel
theorem c879 : quick 879 = true := by decide +kernel
def batchShortMap015 : List Nat := [868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879]
theorem proofShortMap015 : batchShortMap015.all quick = true := by
  simp only [batchShortMap015,List.all_cons,List.all_nil,Bool.and_self,c868,c869,c870,c871,c872,c873,c874,c875,c876,c877,c878,c879]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap015
