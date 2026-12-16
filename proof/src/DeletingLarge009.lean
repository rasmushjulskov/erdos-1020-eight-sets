import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c298 : multi 298 = true := by decide +kernel
theorem c299 : multi 299 = true := by decide +kernel
def batchDeletingLarge009 : List Nat := [298, 299]
theorem proofDeletingLarge009 : batchDeletingLarge009.all multi = true := by
  simp only [batchDeletingLarge009,List.all_cons,List.all_nil,Bool.and_self,c298,c299]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingLarge009
