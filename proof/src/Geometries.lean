import Coordinate
import CutWalks
namespace EMC.U.Cuts
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace P1High
theorem part0Isolated : part0.all Coordinate.singleton = true := by decide +kernel
theorem part1Isolated : part1.all Coordinate.singleton = true := by decide +kernel
theorem part2Isolated : part2.all Coordinate.singleton = true := by decide +kernel
theorem part3Isolated : part3.all Coordinate.singleton = true := by decide +kernel
theorem part4Isolated : part4.all Coordinate.singleton = true := by decide +kernel
theorem part5Isolated : part5.all Coordinate.singleton = true := by decide +kernel
theorem part6Isolated : part6.all Coordinate.singleton = true := by decide +kernel
theorem part7Isolated : part7.all Coordinate.singleton = true := by decide +kernel
theorem part8Isolated : part8.all Coordinate.singleton = true := by decide +kernel
theorem part9Isolated : part9.all Coordinate.singleton = true := by decide +kernel
theorem part10Isolated : part10.all Coordinate.singleton = true := by decide +kernel
theorem part11Isolated : part11.all Coordinate.singleton = true := by decide +kernel
theorem part12Isolated : part12.all Coordinate.singleton = true := by decide +kernel
theorem part13Isolated : part13.all Coordinate.singleton = true := by decide +kernel
theorem part14Isolated : part14.all Coordinate.singleton = true := by decide +kernel
theorem part15Isolated : part15.all Coordinate.singleton = true := by decide +kernel
theorem part16Isolated : part16.all Coordinate.singleton = true := by decide +kernel
theorem part17Isolated : part17.all Coordinate.singleton = true := by decide +kernel
theorem part18Isolated : part18.all Coordinate.singleton = true := by decide +kernel
theorem part19Isolated : part19.all Coordinate.singleton = true := by decide +kernel
theorem part20Isolated : part20.all Coordinate.singleton = true := by decide +kernel
theorem part21Isolated : part21.all Coordinate.singleton = true := by decide +kernel
theorem part22Isolated : part22.all Coordinate.singleton = true := by decide +kernel
theorem part23Isolated : part23.all Coordinate.singleton = true := by decide +kernel
theorem isolated : cuts.all Coordinate.singleton = true := by
  simp only [cuts,List.all_append,part0Isolated,part1Isolated,part2Isolated,part3Isolated,part4Isolated,part5Isolated,part6Isolated,part7Isolated,part8Isolated,part9Isolated,part10Isolated,part11Isolated,part12Isolated,part13Isolated,part14Isolated,part15Isolated,part16Isolated,part17Isolated,part18Isolated,part19Isolated,part20Isolated,part21Isolated,part22Isolated,part23Isolated,Bool.and_self]
theorem byGeometry (g : Coordinate.Nontrivial cuts) : Walk.Systems 2397256 false cuts :=
  Coordinate.toSystems orderedCuts isolated g
end P1High
namespace P1Low
theorem part0Isolated : part0.all Coordinate.singleton = true := by decide +kernel
theorem part1Isolated : part1.all Coordinate.singleton = true := by decide +kernel
theorem part2Isolated : part2.all Coordinate.singleton = true := by decide +kernel
theorem part3Isolated : part3.all Coordinate.singleton = true := by decide +kernel
theorem part4Isolated : part4.all Coordinate.singleton = true := by decide +kernel
theorem part5Isolated : part5.all Coordinate.singleton = true := by decide +kernel
theorem part6Isolated : part6.all Coordinate.singleton = true := by decide +kernel
theorem part7Isolated : part7.all Coordinate.singleton = true := by decide +kernel
theorem part8Isolated : part8.all Coordinate.singleton = true := by decide +kernel
theorem part9Isolated : part9.all Coordinate.singleton = true := by decide +kernel
theorem part10Isolated : part10.all Coordinate.singleton = true := by decide +kernel
theorem part11Isolated : part11.all Coordinate.singleton = true := by decide +kernel
theorem part12Isolated : part12.all Coordinate.singleton = true := by decide +kernel
theorem part13Isolated : part13.all Coordinate.singleton = true := by decide +kernel
theorem part14Isolated : part14.all Coordinate.singleton = true := by decide +kernel
theorem part15Isolated : part15.all Coordinate.singleton = true := by decide +kernel
theorem part16Isolated : part16.all Coordinate.singleton = true := by decide +kernel
theorem part17Isolated : part17.all Coordinate.singleton = true := by decide +kernel
theorem part18Isolated : part18.all Coordinate.singleton = true := by decide +kernel
theorem isolated : cuts.all Coordinate.singleton = true := by
  simp only [cuts,List.all_append,part0Isolated,part1Isolated,part2Isolated,part3Isolated,part4Isolated,part5Isolated,part6Isolated,part7Isolated,part8Isolated,part9Isolated,part10Isolated,part11Isolated,part12Isolated,part13Isolated,part14Isolated,part15Isolated,part16Isolated,part17Isolated,part18Isolated,Bool.and_self]
theorem byGeometry (g : Coordinate.Nontrivial cuts) : Walk.Systems 2397256 true cuts :=
  Coordinate.toSystems orderedCuts isolated g
end P1Low
namespace Q1High
theorem part0Isolated : part0.all Coordinate.singleton = true := by decide +kernel
theorem part1Isolated : part1.all Coordinate.singleton = true := by decide +kernel
theorem part2Isolated : part2.all Coordinate.singleton = true := by decide +kernel
theorem part3Isolated : part3.all Coordinate.singleton = true := by decide +kernel
theorem part4Isolated : part4.all Coordinate.singleton = true := by decide +kernel
theorem part5Isolated : part5.all Coordinate.singleton = true := by decide +kernel
theorem part6Isolated : part6.all Coordinate.singleton = true := by decide +kernel
theorem part7Isolated : part7.all Coordinate.singleton = true := by decide +kernel
theorem part8Isolated : part8.all Coordinate.singleton = true := by decide +kernel
theorem part9Isolated : part9.all Coordinate.singleton = true := by decide +kernel
theorem part10Isolated : part10.all Coordinate.singleton = true := by decide +kernel
theorem part11Isolated : part11.all Coordinate.singleton = true := by decide +kernel
theorem part12Isolated : part12.all Coordinate.singleton = true := by decide +kernel
theorem part13Isolated : part13.all Coordinate.singleton = true := by decide +kernel
theorem part14Isolated : part14.all Coordinate.singleton = true := by decide +kernel
theorem part15Isolated : part15.all Coordinate.singleton = true := by decide +kernel
theorem part16Isolated : part16.all Coordinate.singleton = true := by decide +kernel
theorem part17Isolated : part17.all Coordinate.singleton = true := by decide +kernel
theorem part18Isolated : part18.all Coordinate.singleton = true := by decide +kernel
theorem part19Isolated : part19.all Coordinate.singleton = true := by decide +kernel
theorem part20Isolated : part20.all Coordinate.singleton = true := by decide +kernel
theorem part21Isolated : part21.all Coordinate.singleton = true := by decide +kernel
theorem part22Isolated : part22.all Coordinate.singleton = true := by decide +kernel
theorem part23Isolated : part23.all Coordinate.singleton = true := by decide +kernel
theorem part24Isolated : part24.all Coordinate.singleton = true := by decide +kernel
theorem part25Isolated : part25.all Coordinate.singleton = true := by decide +kernel
theorem part26Isolated : part26.all Coordinate.singleton = true := by decide +kernel
theorem part27Isolated : part27.all Coordinate.singleton = true := by decide +kernel
theorem part28Isolated : part28.all Coordinate.singleton = true := by decide +kernel
theorem part29Isolated : part29.all Coordinate.singleton = true := by decide +kernel
theorem part30Isolated : part30.all Coordinate.singleton = true := by decide +kernel
theorem part31Isolated : part31.all Coordinate.singleton = true := by decide +kernel
theorem part32Isolated : part32.all Coordinate.singleton = true := by decide +kernel
theorem part33Isolated : part33.all Coordinate.singleton = true := by decide +kernel
theorem part34Isolated : part34.all Coordinate.singleton = true := by decide +kernel
theorem part35Isolated : part35.all Coordinate.singleton = true := by decide +kernel
theorem part36Isolated : part36.all Coordinate.singleton = true := by decide +kernel
theorem part37Isolated : part37.all Coordinate.singleton = true := by decide +kernel
theorem part38Isolated : part38.all Coordinate.singleton = true := by decide +kernel
theorem part39Isolated : part39.all Coordinate.singleton = true := by decide +kernel
theorem part40Isolated : part40.all Coordinate.singleton = true := by decide +kernel
theorem isolated : cuts.all Coordinate.singleton = true := by
  simp only [cuts,List.all_append,part0Isolated,part1Isolated,part2Isolated,part3Isolated,part4Isolated,part5Isolated,part6Isolated,part7Isolated,part8Isolated,part9Isolated,part10Isolated,part11Isolated,part12Isolated,part13Isolated,part14Isolated,part15Isolated,part16Isolated,part17Isolated,part18Isolated,part19Isolated,part20Isolated,part21Isolated,part22Isolated,part23Isolated,part24Isolated,part25Isolated,part26Isolated,part27Isolated,part28Isolated,part29Isolated,part30Isolated,part31Isolated,part32Isolated,part33Isolated,part34Isolated,part35Isolated,part36Isolated,part37Isolated,part38Isolated,part39Isolated,part40Isolated,Bool.and_self]
theorem byGeometry (g : Coordinate.Nontrivial cuts) : Walk.Systems 2658888 false cuts :=
  Coordinate.toSystems orderedCuts isolated g
end Q1High
namespace Q1Low
theorem part0Isolated : part0.all Coordinate.singleton = true := by decide +kernel
theorem part1Isolated : part1.all Coordinate.singleton = true := by decide +kernel
theorem part2Isolated : part2.all Coordinate.singleton = true := by decide +kernel
theorem part3Isolated : part3.all Coordinate.singleton = true := by decide +kernel
theorem part4Isolated : part4.all Coordinate.singleton = true := by decide +kernel
theorem part5Isolated : part5.all Coordinate.singleton = true := by decide +kernel
theorem part6Isolated : part6.all Coordinate.singleton = true := by decide +kernel
theorem part7Isolated : part7.all Coordinate.singleton = true := by decide +kernel
theorem part8Isolated : part8.all Coordinate.singleton = true := by decide +kernel
theorem part9Isolated : part9.all Coordinate.singleton = true := by decide +kernel
theorem part10Isolated : part10.all Coordinate.singleton = true := by decide +kernel
theorem isolated : cuts.all Coordinate.singleton = true := by
  simp only [cuts,List.all_append,part0Isolated,part1Isolated,part2Isolated,part3Isolated,part4Isolated,part5Isolated,part6Isolated,part7Isolated,part8Isolated,part9Isolated,part10Isolated,Bool.and_self]
theorem byGeometry (g : Coordinate.Nontrivial cuts) : Walk.Systems 2658888 true cuts :=
  Coordinate.toSystems orderedCuts isolated g
end Q1Low
namespace Q0High
theorem part0Isolated : part0.all Coordinate.singleton = true := by decide +kernel
theorem part1Isolated : part1.all Coordinate.singleton = true := by decide +kernel
theorem part2Isolated : part2.all Coordinate.singleton = true := by decide +kernel
theorem part3Isolated : part3.all Coordinate.singleton = true := by decide +kernel
theorem part4Isolated : part4.all Coordinate.singleton = true := by decide +kernel
theorem part5Isolated : part5.all Coordinate.singleton = true := by decide +kernel
theorem part6Isolated : part6.all Coordinate.singleton = true := by decide +kernel
theorem part7Isolated : part7.all Coordinate.singleton = true := by decide +kernel
theorem part8Isolated : part8.all Coordinate.singleton = true := by decide +kernel
theorem part9Isolated : part9.all Coordinate.singleton = true := by decide +kernel
theorem part10Isolated : part10.all Coordinate.singleton = true := by decide +kernel
theorem part11Isolated : part11.all Coordinate.singleton = true := by decide +kernel
theorem part12Isolated : part12.all Coordinate.singleton = true := by decide +kernel
theorem part13Isolated : part13.all Coordinate.singleton = true := by decide +kernel
theorem part14Isolated : part14.all Coordinate.singleton = true := by decide +kernel
theorem part15Isolated : part15.all Coordinate.singleton = true := by decide +kernel
theorem part16Isolated : part16.all Coordinate.singleton = true := by decide +kernel
theorem part17Isolated : part17.all Coordinate.singleton = true := by decide +kernel
theorem part18Isolated : part18.all Coordinate.singleton = true := by decide +kernel
theorem part19Isolated : part19.all Coordinate.singleton = true := by decide +kernel
theorem part20Isolated : part20.all Coordinate.singleton = true := by decide +kernel
theorem part21Isolated : part21.all Coordinate.singleton = true := by decide +kernel
theorem part22Isolated : part22.all Coordinate.singleton = true := by decide +kernel
theorem part23Isolated : part23.all Coordinate.singleton = true := by decide +kernel
theorem part24Isolated : part24.all Coordinate.singleton = true := by decide +kernel
theorem part25Isolated : part25.all Coordinate.singleton = true := by decide +kernel
theorem part26Isolated : part26.all Coordinate.singleton = true := by decide +kernel
theorem part27Isolated : part27.all Coordinate.singleton = true := by decide +kernel
theorem part28Isolated : part28.all Coordinate.singleton = true := by decide +kernel
theorem isolated : cuts.all Coordinate.singleton = true := by
  simp only [cuts,List.all_append,part0Isolated,part1Isolated,part2Isolated,part3Isolated,part4Isolated,part5Isolated,part6Isolated,part7Isolated,part8Isolated,part9Isolated,part10Isolated,part11Isolated,part12Isolated,part13Isolated,part14Isolated,part15Isolated,part16Isolated,part17Isolated,part18Isolated,part19Isolated,part20Isolated,part21Isolated,part22Isolated,part23Isolated,part24Isolated,part25Isolated,part26Isolated,part27Isolated,part28Isolated,Bool.and_self]
theorem byGeometry (g : Coordinate.Nontrivial cuts) : Walk.Systems 2658888 false cuts :=
  Coordinate.toSystems orderedCuts isolated g
end Q0High
namespace Q0Low
theorem part0Isolated : part0.all Coordinate.singleton = true := by decide +kernel
theorem part1Isolated : part1.all Coordinate.singleton = true := by decide +kernel
theorem part2Isolated : part2.all Coordinate.singleton = true := by decide +kernel
theorem part3Isolated : part3.all Coordinate.singleton = true := by decide +kernel
theorem part4Isolated : part4.all Coordinate.singleton = true := by decide +kernel
theorem part5Isolated : part5.all Coordinate.singleton = true := by decide +kernel
theorem part6Isolated : part6.all Coordinate.singleton = true := by decide +kernel
theorem part7Isolated : part7.all Coordinate.singleton = true := by decide +kernel
theorem part8Isolated : part8.all Coordinate.singleton = true := by decide +kernel
theorem part9Isolated : part9.all Coordinate.singleton = true := by decide +kernel
theorem part10Isolated : part10.all Coordinate.singleton = true := by decide +kernel
theorem part11Isolated : part11.all Coordinate.singleton = true := by decide +kernel
theorem isolated : cuts.all Coordinate.singleton = true := by
  simp only [cuts,List.all_append,part0Isolated,part1Isolated,part2Isolated,part3Isolated,part4Isolated,part5Isolated,part6Isolated,part7Isolated,part8Isolated,part9Isolated,part10Isolated,part11Isolated,Bool.and_self]
theorem byGeometry (g : Coordinate.Nontrivial cuts) : Walk.Systems 2658888 true cuts :=
  Coordinate.toSystems orderedCuts isolated g
end Q0Low
structure AllGeometry : Prop where
  p1high : Coordinate.Nontrivial P1High.cuts
  p1low : Coordinate.Nontrivial P1Low.cuts
  q1high : Coordinate.Nontrivial Q1High.cuts
  q1low : Coordinate.Nontrivial Q1Low.cuts
  q0high : Coordinate.Nontrivial Q0High.cuts
  q0low : Coordinate.Nontrivial Q0Low.cuts

theorem AllGeometry.systems (g : AllGeometry) : AllSystems :=
  ⟨P1High.byGeometry g.p1high,
   P1Low.byGeometry g.p1low,
   Q1High.byGeometry g.q1high,
   Q1Low.byGeometry g.q1low,
   Q0High.byGeometry g.q0high,
   Q0Low.byGeometry g.q0low⟩

end EMC.U.Cuts
#print axioms EMC.U.Cuts.AllGeometry.systems
#check EMC.U.Cuts.AllGeometry.systems
