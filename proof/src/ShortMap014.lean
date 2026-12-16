import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c856 : quick 856 = true := by decide +kernel
theorem c857 : quick 857 = true := by decide +kernel
theorem c858 : quick 858 = true := by decide +kernel
theorem c859 : quick 859 = true := by decide +kernel
theorem c860 : quick 860 = true := by decide +kernel
theorem c861 : quick 861 = true := by decide +kernel
theorem c862 : quick 862 = true := by decide +kernel
theorem c863 : quick 863 = true := by decide +kernel
theorem c864 : quick 864 = true := by decide +kernel
theorem c865 : quick 865 = true := by decide +kernel
theorem c866 : quick 866 = true := by decide +kernel
theorem c867 : quick 867 = true := by decide +kernel
def batchShortMap014 : List Nat := [856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867]
theorem proofShortMap014 : batchShortMap014.all quick = true := by
  simp only [batchShortMap014,List.all_cons,List.all_nil,Bool.and_self,c856,c857,c858,c859,c860,c861,c862,c863,c864,c865,c866,c867]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap014
