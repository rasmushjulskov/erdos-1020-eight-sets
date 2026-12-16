import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c278 : multi 278 = true := by decide +kernel
theorem c279 : multi 279 = true := by decide +kernel
theorem c280 : multi 280 = true := by decide +kernel
theorem c281 : multi 281 = true := by decide +kernel
theorem c282 : multi 282 = true := by decide +kernel
def batchDeletingSmall028 : List Nat := [278, 279, 280, 281, 282]
theorem proofDeletingSmall028 : batchDeletingSmall028.all multi = true := by
  simp only [batchDeletingSmall028,List.all_cons,List.all_nil,Bool.and_self,c278,c279,c280,c281,c282]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall028
