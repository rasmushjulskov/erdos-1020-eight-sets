import Geometries
import AxisCost
namespace EMC.U.Cuts

structure AllLayouts : Prop where
  p1high : Coordinate.Layouts P1High.cuts
  p1low : Coordinate.Layouts P1Low.cuts
  q1high : Coordinate.Layouts Q1High.cuts
  q1low : Coordinate.Layouts Q1Low.cuts
  q0high : Coordinate.Layouts Q0High.cuts
  q0low : Coordinate.Layouts Q0Low.cuts

theorem AllLayouts.geometry (h : AllLayouts) : AllGeometry :=
  ⟨Coordinate.layouts h.p1high,Coordinate.layouts h.p1low,
   Coordinate.layouts h.q1high,Coordinate.layouts h.q1low,
   Coordinate.layouts h.q0high,Coordinate.layouts h.q0low⟩

theorem AllLayouts.systems (h : AllLayouts) : AllSystems := h.geometry.systems

end EMC.U.Cuts
#print axioms EMC.U.Cuts.AllLayouts.systems
#check EMC.U.Cuts.AllLayouts.systems
