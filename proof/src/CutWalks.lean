import P1HighWalk
import P1LowWalk
import Q1HighWalk
import Q1LowWalk
import Q0HighWalk
import Q0LowWalk

namespace EMC.U.Cuts

structure AllSystems : Prop where
  p1high : Walk.Systems 2397256 false P1High.cuts
  p1low : Walk.Systems 2397256 true P1Low.cuts
  q1high : Walk.Systems 2658888 false Q1High.cuts
  q1low : Walk.Systems 2658888 true Q1Low.cuts
  q0high : Walk.Systems 2658888 false Q0High.cuts
  q0low : Walk.Systems 2658888 true Q0Low.cuts

theorem AllSystems.physicalRows (s : AllSystems) :
    physical 2397256 46 false P1High.cuts ∧ physical 2397256 46 true P1Low.cuts ∧
    physical 2658888 49 false Q1High.cuts ∧ physical 2658888 49 true Q1Low.cuts ∧
    physical 2658888 67 false Q0High.cuts ∧ physical 2658888 67 true Q0Low.cuts :=
  ⟨P1High.physicalBySystems s.p1high,P1Low.physicalBySystems s.p1low,
   Q1High.physicalBySystems s.q1high,Q1Low.physicalBySystems s.q1low,
   Q0High.physicalBySystems s.q0high,Q0Low.physicalBySystems s.q0low⟩

end EMC.U.Cuts
#print axioms EMC.U.Cuts.AllSystems.physicalRows
#check EMC.U.Cuts.AllSystems.physicalRows
