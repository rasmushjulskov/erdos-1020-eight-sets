import SingleAxis
import P1HighCuts
import P1LowCuts
import Q1HighCuts
import Q1LowCuts
import Q0HighCuts
import Q0LowCuts
namespace EMC.U.Cuts
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
namespace P1High
theorem part0Alone : part0.all SingleAxis.one = true := by decide +kernel
theorem part1Alone : part1.all SingleAxis.one = true := by decide +kernel
theorem part2Alone : part2.all SingleAxis.one = true := by decide +kernel
theorem part3Alone : part3.all SingleAxis.one = true := by decide +kernel
theorem part4Alone : part4.all SingleAxis.one = true := by decide +kernel
theorem part5Alone : part5.all SingleAxis.one = true := by decide +kernel
theorem part6Alone : part6.all SingleAxis.one = true := by decide +kernel
theorem part7Alone : part7.all SingleAxis.one = true := by decide +kernel
theorem part8Alone : part8.all SingleAxis.one = true := by decide +kernel
theorem part9Alone : part9.all SingleAxis.one = true := by decide +kernel
theorem part10Alone : part10.all SingleAxis.one = true := by decide +kernel
theorem part11Alone : part11.all SingleAxis.one = true := by decide +kernel
theorem part12Alone : part12.all SingleAxis.one = true := by decide +kernel
theorem part13Alone : part13.all SingleAxis.one = true := by decide +kernel
theorem part14Alone : part14.all SingleAxis.one = true := by decide +kernel
theorem part15Alone : part15.all SingleAxis.one = true := by decide +kernel
theorem part16Alone : part16.all SingleAxis.one = true := by decide +kernel
theorem part17Alone : part17.all SingleAxis.one = true := by decide +kernel
theorem part18Alone : part18.all SingleAxis.one = true := by decide +kernel
theorem part19Alone : part19.all SingleAxis.one = true := by decide +kernel
theorem part20Alone : part20.all SingleAxis.one = true := by decide +kernel
theorem part21Alone : part21.all SingleAxis.one = true := by decide +kernel
theorem part22Alone : part22.all SingleAxis.one = true := by decide +kernel
theorem part23Alone : part23.all SingleAxis.one = true := by decide +kernel
theorem alone : cuts.all SingleAxis.one = true := by
  simp only [cuts,List.all_append,part0Alone,part1Alone,part2Alone,part3Alone,part4Alone,part5Alone,part6Alone,part7Alone,part8Alone,part9Alone,part10Alone,part11Alone,part12Alone,part13Alone,part14Alone,part15Alone,part16Alone,part17Alone,part18Alone,part19Alone,part20Alone,part21Alone,part22Alone,part23Alone,Bool.and_self]
end P1High
#print axioms P1High.alone
namespace P1Low
theorem part0Alone : part0.all SingleAxis.one = true := by decide +kernel
theorem part1Alone : part1.all SingleAxis.one = true := by decide +kernel
theorem part2Alone : part2.all SingleAxis.one = true := by decide +kernel
theorem part3Alone : part3.all SingleAxis.one = true := by decide +kernel
theorem part4Alone : part4.all SingleAxis.one = true := by decide +kernel
theorem part5Alone : part5.all SingleAxis.one = true := by decide +kernel
theorem part6Alone : part6.all SingleAxis.one = true := by decide +kernel
theorem part7Alone : part7.all SingleAxis.one = true := by decide +kernel
theorem part8Alone : part8.all SingleAxis.one = true := by decide +kernel
theorem part9Alone : part9.all SingleAxis.one = true := by decide +kernel
theorem part10Alone : part10.all SingleAxis.one = true := by decide +kernel
theorem part11Alone : part11.all SingleAxis.one = true := by decide +kernel
theorem part12Alone : part12.all SingleAxis.one = true := by decide +kernel
theorem part13Alone : part13.all SingleAxis.one = true := by decide +kernel
theorem part14Alone : part14.all SingleAxis.one = true := by decide +kernel
theorem part15Alone : part15.all SingleAxis.one = true := by decide +kernel
theorem part16Alone : part16.all SingleAxis.one = true := by decide +kernel
theorem part17Alone : part17.all SingleAxis.one = true := by decide +kernel
theorem part18Alone : part18.all SingleAxis.one = true := by decide +kernel
theorem alone : cuts.all SingleAxis.one = true := by
  simp only [cuts,List.all_append,part0Alone,part1Alone,part2Alone,part3Alone,part4Alone,part5Alone,part6Alone,part7Alone,part8Alone,part9Alone,part10Alone,part11Alone,part12Alone,part13Alone,part14Alone,part15Alone,part16Alone,part17Alone,part18Alone,Bool.and_self]
end P1Low
#print axioms P1Low.alone
namespace Q1High
theorem part0Alone : part0.all SingleAxis.one = true := by decide +kernel
theorem part1Alone : part1.all SingleAxis.one = true := by decide +kernel
theorem part2Alone : part2.all SingleAxis.one = true := by decide +kernel
theorem part3Alone : part3.all SingleAxis.one = true := by decide +kernel
theorem part4Alone : part4.all SingleAxis.one = true := by decide +kernel
theorem part5Alone : part5.all SingleAxis.one = true := by decide +kernel
theorem part6Alone : part6.all SingleAxis.one = true := by decide +kernel
theorem part7Alone : part7.all SingleAxis.one = true := by decide +kernel
theorem part8Alone : part8.all SingleAxis.one = true := by decide +kernel
theorem part9Alone : part9.all SingleAxis.one = true := by decide +kernel
theorem part10Alone : part10.all SingleAxis.one = true := by decide +kernel
theorem part11Alone : part11.all SingleAxis.one = true := by decide +kernel
theorem part12Alone : part12.all SingleAxis.one = true := by decide +kernel
theorem part13Alone : part13.all SingleAxis.one = true := by decide +kernel
theorem part14Alone : part14.all SingleAxis.one = true := by decide +kernel
theorem part15Alone : part15.all SingleAxis.one = true := by decide +kernel
theorem part16Alone : part16.all SingleAxis.one = true := by decide +kernel
theorem part17Alone : part17.all SingleAxis.one = true := by decide +kernel
theorem part18Alone : part18.all SingleAxis.one = true := by decide +kernel
theorem part19Alone : part19.all SingleAxis.one = true := by decide +kernel
theorem part20Alone : part20.all SingleAxis.one = true := by decide +kernel
theorem part21Alone : part21.all SingleAxis.one = true := by decide +kernel
theorem part22Alone : part22.all SingleAxis.one = true := by decide +kernel
theorem part23Alone : part23.all SingleAxis.one = true := by decide +kernel
theorem part24Alone : part24.all SingleAxis.one = true := by decide +kernel
theorem part25Alone : part25.all SingleAxis.one = true := by decide +kernel
theorem part26Alone : part26.all SingleAxis.one = true := by decide +kernel
theorem part27Alone : part27.all SingleAxis.one = true := by decide +kernel
theorem part28Alone : part28.all SingleAxis.one = true := by decide +kernel
theorem part29Alone : part29.all SingleAxis.one = true := by decide +kernel
theorem part30Alone : part30.all SingleAxis.one = true := by decide +kernel
theorem part31Alone : part31.all SingleAxis.one = true := by decide +kernel
theorem part32Alone : part32.all SingleAxis.one = true := by decide +kernel
theorem part33Alone : part33.all SingleAxis.one = true := by decide +kernel
theorem part34Alone : part34.all SingleAxis.one = true := by decide +kernel
theorem part35Alone : part35.all SingleAxis.one = true := by decide +kernel
theorem part36Alone : part36.all SingleAxis.one = true := by decide +kernel
theorem part37Alone : part37.all SingleAxis.one = true := by decide +kernel
theorem part38Alone : part38.all SingleAxis.one = true := by decide +kernel
theorem part39Alone : part39.all SingleAxis.one = true := by decide +kernel
theorem part40Alone : part40.all SingleAxis.one = true := by decide +kernel
theorem alone : cuts.all SingleAxis.one = true := by
  simp only [cuts,List.all_append,part0Alone,part1Alone,part2Alone,part3Alone,part4Alone,part5Alone,part6Alone,part7Alone,part8Alone,part9Alone,part10Alone,part11Alone,part12Alone,part13Alone,part14Alone,part15Alone,part16Alone,part17Alone,part18Alone,part19Alone,part20Alone,part21Alone,part22Alone,part23Alone,part24Alone,part25Alone,part26Alone,part27Alone,part28Alone,part29Alone,part30Alone,part31Alone,part32Alone,part33Alone,part34Alone,part35Alone,part36Alone,part37Alone,part38Alone,part39Alone,part40Alone,Bool.and_self]
end Q1High
#print axioms Q1High.alone
namespace Q1Low
theorem part0Alone : part0.all SingleAxis.one = true := by decide +kernel
theorem part1Alone : part1.all SingleAxis.one = true := by decide +kernel
theorem part2Alone : part2.all SingleAxis.one = true := by decide +kernel
theorem part3Alone : part3.all SingleAxis.one = true := by decide +kernel
theorem part4Alone : part4.all SingleAxis.one = true := by decide +kernel
theorem part5Alone : part5.all SingleAxis.one = true := by decide +kernel
theorem part6Alone : part6.all SingleAxis.one = true := by decide +kernel
theorem part7Alone : part7.all SingleAxis.one = true := by decide +kernel
theorem part8Alone : part8.all SingleAxis.one = true := by decide +kernel
theorem part9Alone : part9.all SingleAxis.one = true := by decide +kernel
theorem part10Alone : part10.all SingleAxis.one = true := by decide +kernel
theorem alone : cuts.all SingleAxis.one = true := by
  simp only [cuts,List.all_append,part0Alone,part1Alone,part2Alone,part3Alone,part4Alone,part5Alone,part6Alone,part7Alone,part8Alone,part9Alone,part10Alone,Bool.and_self]
end Q1Low
#print axioms Q1Low.alone
namespace Q0High
theorem part0Alone : part0.all SingleAxis.one = true := by decide +kernel
theorem part1Alone : part1.all SingleAxis.one = true := by decide +kernel
theorem part2Alone : part2.all SingleAxis.one = true := by decide +kernel
theorem part3Alone : part3.all SingleAxis.one = true := by decide +kernel
theorem part4Alone : part4.all SingleAxis.one = true := by decide +kernel
theorem part5Alone : part5.all SingleAxis.one = true := by decide +kernel
theorem part6Alone : part6.all SingleAxis.one = true := by decide +kernel
theorem part7Alone : part7.all SingleAxis.one = true := by decide +kernel
theorem part8Alone : part8.all SingleAxis.one = true := by decide +kernel
theorem part9Alone : part9.all SingleAxis.one = true := by decide +kernel
theorem part10Alone : part10.all SingleAxis.one = true := by decide +kernel
theorem part11Alone : part11.all SingleAxis.one = true := by decide +kernel
theorem part12Alone : part12.all SingleAxis.one = true := by decide +kernel
theorem part13Alone : part13.all SingleAxis.one = true := by decide +kernel
theorem part14Alone : part14.all SingleAxis.one = true := by decide +kernel
theorem part15Alone : part15.all SingleAxis.one = true := by decide +kernel
theorem part16Alone : part16.all SingleAxis.one = true := by decide +kernel
theorem part17Alone : part17.all SingleAxis.one = true := by decide +kernel
theorem part18Alone : part18.all SingleAxis.one = true := by decide +kernel
theorem part19Alone : part19.all SingleAxis.one = true := by decide +kernel
theorem part20Alone : part20.all SingleAxis.one = true := by decide +kernel
theorem part21Alone : part21.all SingleAxis.one = true := by decide +kernel
theorem part22Alone : part22.all SingleAxis.one = true := by decide +kernel
theorem part23Alone : part23.all SingleAxis.one = true := by decide +kernel
theorem part24Alone : part24.all SingleAxis.one = true := by decide +kernel
theorem part25Alone : part25.all SingleAxis.one = true := by decide +kernel
theorem part26Alone : part26.all SingleAxis.one = true := by decide +kernel
theorem part27Alone : part27.all SingleAxis.one = true := by decide +kernel
theorem part28Alone : part28.all SingleAxis.one = true := by decide +kernel
theorem alone : cuts.all SingleAxis.one = true := by
  simp only [cuts,List.all_append,part0Alone,part1Alone,part2Alone,part3Alone,part4Alone,part5Alone,part6Alone,part7Alone,part8Alone,part9Alone,part10Alone,part11Alone,part12Alone,part13Alone,part14Alone,part15Alone,part16Alone,part17Alone,part18Alone,part19Alone,part20Alone,part21Alone,part22Alone,part23Alone,part24Alone,part25Alone,part26Alone,part27Alone,part28Alone,Bool.and_self]
end Q0High
#print axioms Q0High.alone
namespace Q0Low
theorem part0Alone : part0.all SingleAxis.one = true := by decide +kernel
theorem part1Alone : part1.all SingleAxis.one = true := by decide +kernel
theorem part2Alone : part2.all SingleAxis.one = true := by decide +kernel
theorem part3Alone : part3.all SingleAxis.one = true := by decide +kernel
theorem part4Alone : part4.all SingleAxis.one = true := by decide +kernel
theorem part5Alone : part5.all SingleAxis.one = true := by decide +kernel
theorem part6Alone : part6.all SingleAxis.one = true := by decide +kernel
theorem part7Alone : part7.all SingleAxis.one = true := by decide +kernel
theorem part8Alone : part8.all SingleAxis.one = true := by decide +kernel
theorem part9Alone : part9.all SingleAxis.one = true := by decide +kernel
theorem part10Alone : part10.all SingleAxis.one = true := by decide +kernel
theorem part11Alone : part11.all SingleAxis.one = true := by decide +kernel
theorem alone : cuts.all SingleAxis.one = true := by
  simp only [cuts,List.all_append,part0Alone,part1Alone,part2Alone,part3Alone,part4Alone,part5Alone,part6Alone,part7Alone,part8Alone,part9Alone,part10Alone,part11Alone,Bool.and_self]
end Q0Low
#print axioms Q0Low.alone
end EMC.U.Cuts
