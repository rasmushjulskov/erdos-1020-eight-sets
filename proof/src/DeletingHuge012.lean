import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c144 : multi 144 = true := by decide +kernel
def batchDeletingHuge012 : List Nat := [144]
theorem proofDeletingHuge012 : batchDeletingHuge012.all multi = true := by
  simp only [batchDeletingHuge012,List.all_cons,List.all_nil,Bool.and_self,c144]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingHuge012
