import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c990 : quick 990 = true := by decide +kernel
theorem c991 : quick 991 = true := by decide +kernel
theorem c992 : quick 992 = true := by decide +kernel
theorem c993 : quick 993 = true := by decide +kernel
theorem c994 : quick 994 = true := by decide +kernel
theorem c995 : quick 995 = true := by decide +kernel
theorem c996 : quick 996 = true := by decide +kernel
theorem c997 : quick 997 = true := by decide +kernel
theorem c998 : quick 998 = true := by decide +kernel
theorem c999 : quick 999 = true := by decide +kernel
theorem c1001 : quick 1001 = true := by decide +kernel
theorem c1002 : quick 1002 = true := by decide +kernel
def batchShortMap025 : List Nat := [990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1001, 1002]
theorem proofShortMap025 : batchShortMap025.all quick = true := by
  simp only [batchShortMap025,List.all_cons,List.all_nil,Bool.and_self,c990,c991,c992,c993,c994,c995,c996,c997,c998,c999,c1001,c1002]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap025
