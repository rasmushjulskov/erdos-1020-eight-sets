import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c179 : multi 179 = true := by decide +kernel
theorem c181 : multi 181 = true := by decide +kernel
theorem c182 : multi 182 = true := by decide +kernel
theorem c183 : multi 183 = true := by decide +kernel
theorem c185 : multi 185 = true := by decide +kernel
def batchDeletingSmall018 : List Nat := [179, 181, 182, 183, 185]
theorem proofDeletingSmall018 : batchDeletingSmall018.all multi = true := by
  simp only [batchDeletingSmall018,List.all_cons,List.all_nil,Bool.and_self,c179,c181,c182,c183,c185]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofDeletingSmall018
