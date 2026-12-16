import Q0HighCuts0
import Q0HighCuts1
namespace EMC.U.Cuts.Q0High
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false
def cuts : List Cut := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18 ++ part19 ++ part20 ++ part21 ++ part22 ++ part23 ++ part24 ++ part25 ++ part26 ++ part27 ++ part28
theorem valid : ∀ c ∈ cuts, Good 2658888 false c := by
  apply checked
  simp only [cuts,List.all_append,part0pass,part1pass,part2pass,part3pass,part4pass,part5pass,part6pass,part7pass,part8pass,part9pass,part10pass,part11pass,part12pass,part13pass,part14pass,part15pass,part16pass,part17pass,part18pass,part19pass,part20pass,part21pass,part22pass,part23pass,part24pass,part25pass,part26pass,part27pass,part28pass,Bool.and_self]
theorem count : cuts.length = 2259 := by decide +kernel
end EMC.U.Cuts.Q0High
#print axioms EMC.U.Cuts.Q0High.valid
#check EMC.U.Cuts.Q0High.valid
