import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c880 : quick 880 = true := by decide +kernel
theorem c881 : quick 881 = true := by decide +kernel
theorem c882 : quick 882 = true := by decide +kernel
theorem c883 : quick 883 = true := by decide +kernel
theorem c884 : quick 884 = true := by decide +kernel
theorem c885 : quick 885 = true := by decide +kernel
theorem c886 : quick 886 = true := by decide +kernel
theorem c887 : quick 887 = true := by decide +kernel
theorem c888 : quick 888 = true := by decide +kernel
theorem c889 : quick 889 = true := by decide +kernel
theorem c890 : quick 890 = true := by decide +kernel
theorem c891 : quick 891 = true := by decide +kernel
def batchShortMap016 : List Nat := [880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891]
theorem proofShortMap016 : batchShortMap016.all quick = true := by
  simp only [batchShortMap016,List.all_cons,List.all_nil,Bool.and_self,c880,c881,c882,c883,c884,c885,c886,c887,c888,c889,c890,c891]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap016
