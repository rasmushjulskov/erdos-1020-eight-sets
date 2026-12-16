import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c978 : quick 978 = true := by decide +kernel
theorem c979 : quick 979 = true := by decide +kernel
theorem c980 : quick 980 = true := by decide +kernel
theorem c981 : quick 981 = true := by decide +kernel
theorem c982 : quick 982 = true := by decide +kernel
theorem c983 : quick 983 = true := by decide +kernel
theorem c984 : quick 984 = true := by decide +kernel
theorem c985 : quick 985 = true := by decide +kernel
theorem c986 : quick 986 = true := by decide +kernel
theorem c987 : quick 987 = true := by decide +kernel
theorem c988 : quick 988 = true := by decide +kernel
theorem c989 : quick 989 = true := by decide +kernel
def batchShortMap024 : List Nat := [978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989]
theorem proofShortMap024 : batchShortMap024.all quick = true := by
  simp only [batchShortMap024,List.all_cons,List.all_nil,Bool.and_self,c978,c979,c980,c981,c982,c983,c984,c985,c986,c987,c988,c989]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap024
