import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c211 : multi 211 = true := by decide +kernel
theorem c212 : multi 212 = true := by decide +kernel
theorem c213 : multi 213 = true := by decide +kernel
def batchDeletingMedium006 : List Nat := [211, 212, 213]
theorem proofDeletingMedium006 : batchDeletingMedium006.all multi = true := by
  simp only [batchDeletingMedium006,List.all_cons,List.all_nil,Bool.and_self,c211,c212,c213]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingMedium006
