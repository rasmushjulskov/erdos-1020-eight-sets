import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c1003 : quick 1003 = true := by decide +kernel
theorem c1004 : quick 1004 = true := by decide +kernel
theorem c1005 : quick 1005 = true := by decide +kernel
theorem c1006 : quick 1006 = true := by decide +kernel
theorem c1007 : quick 1007 = true := by decide +kernel
theorem c1008 : quick 1008 = true := by decide +kernel
def batchShortMap026 : List Nat := [1003, 1004, 1005, 1006, 1007, 1008]
theorem proofShortMap026 : batchShortMap026.all quick = true := by
  simp only [batchShortMap026,List.all_cons,List.all_nil,Bool.and_self,c1003,c1004,c1005,c1006,c1007,c1008]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap026
