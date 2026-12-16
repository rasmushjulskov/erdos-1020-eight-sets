import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c416 : multi 416 = true := by decide +kernel
theorem c781 : multi 781 = true := by decide +kernel
theorem c782 : multi 782 = true := by decide +kernel
def batchDeletingMedium017 : List Nat := [416, 781, 782]
theorem proofDeletingMedium017 : batchDeletingMedium017.all multi = true := by
  simp only [batchDeletingMedium017,List.all_cons,List.all_nil,Bool.and_self,c416,c781,c782]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium017
