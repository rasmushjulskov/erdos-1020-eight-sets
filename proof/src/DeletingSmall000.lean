import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c770 : multi 770 = true := by decide +kernel
theorem c771 : multi 771 = true := by decide +kernel
theorem c772 : multi 772 = true := by decide +kernel
theorem c773 : multi 773 = true := by decide +kernel
theorem c774 : multi 774 = true := by decide +kernel
def batchDeletingSmall000 : List Nat := [770, 771, 772, 773, 774]
theorem proofDeletingSmall000 : batchDeletingSmall000.all multi = true := by
  simp only [batchDeletingSmall000,List.all_cons,List.all_nil,Bool.and_self,c770,c771,c772,c773,c774]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall000
