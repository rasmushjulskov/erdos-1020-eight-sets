import Layouts
import OneProof
import Singles
namespace EMC.U.Cuts

structure ManyAxes : Prop where
  p1high : SingleAxis.Many P1High.cuts
  p1low : SingleAxis.Many P1Low.cuts
  q1high : SingleAxis.Many Q1High.cuts
  q1low : SingleAxis.Many Q1Low.cuts
  q0high : SingleAxis.Many Q0High.cuts
  q0low : SingleAxis.Many Q0Low.cuts

theorem ManyAxes.layouts (h : ManyAxes) : AllLayouts :=
  ⟨SingleAxis.many P1High.valid P1High.alone h.p1high,
   SingleAxis.many P1Low.valid P1Low.alone h.p1low,
   SingleAxis.many Q1High.valid Q1High.alone h.q1high,
   SingleAxis.many Q1Low.valid Q1Low.alone h.q1low,
   SingleAxis.many Q0High.valid Q0High.alone h.q0high,
   SingleAxis.many Q0Low.valid Q0Low.alone h.q0low⟩

theorem ManyAxes.systems (h : ManyAxes) : AllSystems := h.layouts.systems

end EMC.U.Cuts
#print EMC.U.Cuts.SingleAxis.Many
#print EMC.U.Cuts.Coordinate.Arrangement
#print axioms EMC.U.Cuts.ManyAxes.systems
#check EMC.U.Cuts.ManyAxes.systems
