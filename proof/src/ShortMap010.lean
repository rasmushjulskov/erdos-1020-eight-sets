import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c803 : quick 803 = true := by decide +kernel
theorem c804 : quick 804 = true := by decide +kernel
theorem c805 : quick 805 = true := by decide +kernel
theorem c806 : quick 806 = true := by decide +kernel
theorem c807 : quick 807 = true := by decide +kernel
theorem c808 : quick 808 = true := by decide +kernel
theorem c809 : quick 809 = true := by decide +kernel
theorem c810 : quick 810 = true := by decide +kernel
theorem c812 : quick 812 = true := by decide +kernel
theorem c813 : quick 813 = true := by decide +kernel
theorem c814 : quick 814 = true := by decide +kernel
theorem c815 : quick 815 = true := by decide +kernel
def batchShortMap010 : List Nat := [803, 804, 805, 806, 807, 808, 809, 810, 812, 813, 814, 815]
theorem proofShortMap010 : batchShortMap010.all quick = true := by
  simp only [batchShortMap010,List.all_cons,List.all_nil,Bool.and_self,c803,c804,c805,c806,c807,c808,c809,c810,c812,c813,c814,c815]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap010
