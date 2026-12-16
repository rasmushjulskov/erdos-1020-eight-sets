import FirstTest
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem c790 : quick 790 = true := by decide +kernel
theorem c791 : quick 791 = true := by decide +kernel
theorem c793 : quick 793 = true := by decide +kernel
theorem c794 : quick 794 = true := by decide +kernel
theorem c795 : quick 795 = true := by decide +kernel
theorem c796 : quick 796 = true := by decide +kernel
theorem c797 : quick 797 = true := by decide +kernel
theorem c798 : quick 798 = true := by decide +kernel
theorem c799 : quick 799 = true := by decide +kernel
theorem c800 : quick 800 = true := by decide +kernel
theorem c801 : quick 801 = true := by decide +kernel
theorem c802 : quick 802 = true := by decide +kernel
def batchShortMap009 : List Nat := [790, 791, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802]
theorem proofShortMap009 : batchShortMap009.all quick = true := by
  simp only [batchShortMap009,List.all_cons,List.all_nil,Bool.and_self,c790,c791,c793,c794,c795,c796,c797,c798,c799,c800,c801,c802]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.proofShortMap009
