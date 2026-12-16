import Six
import NoFixed
namespace EMC.U.Assembly
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
/-! An explicit structural target. None of the following fields asks for
an upper bound on the size of an eight-uniform family. The six required
derivations are still open. One class is empty on Q0High and proved here. -/
structure Remaining : Prop where
  p1high : Realization P1High.cert .p1 2397256 46 false
  p1low : Realization P1Low.cert .p1 2397256 46 true
  q1high : Realization Q1High.cert .q1 2658888 49 false
  q1low : Realization Q1Low.cert .q1 2658888 49 true
  q0high_order : Derived .q0high 2658888 67 false (margin Q0High.cert orderS Q0High.cert.ord)
  q0high_deadline : Derived .q0high 2658888 67 false (margin Q0High.cert deadlineS Q0High.cert.deadline)
  q0high_lift : Derived .q0high 2658888 67 false (margin Q0High.cert liftS Q0High.cert.lift)
  q0high_variance : Derived .q0high 2658888 67 false (margin Q0High.cert varS Q0High.cert.variance)
  q0low : Realization Q0Low.cert .q0low 2658888 67 true

theorem supply {r v j t low} (a : Ranks) (d : Realization r v j t low) : Need r v j t low :=
  fun _ sh nf _ facts p => d.core a sh nf facts p

theorem inputs (a : Ranks) (d : Remaining) : Inputs :=
  ⟨supply a d.p1high,supply a d.p1low,supply a d.q1high,supply a d.q1low,
    supply a ⟨d.q0high_order,d.q0high_deadline,Q0High.no_fixed_rows,d.q0high_lift,d.q0high_variance⟩,
    supply a d.q0low⟩

theorem exterior (a : Ranks) (d : Remaining) {F : Family} (sh : Shifted F) (nf : NoFour F)
    (ext : 0 < misses F (first 3)) : card F ≤ 8030757 :=
  shifted_exterior (inputs a d) sh nf ext

theorem at33 (a : Ranks) (d : Remaining) (F : Family) (nf : NoFour F) :
    card F ≤ 8031231 ∧ (card F = 8031231 ↔ FullStar F) :=
  unrestricted33 (inputs a d) F nf
end EMC.U.Assembly

#print EMC.Lopez29
#print EMC.U.Projection.RankSix
#print EMC.U.Projection.RestrictedSix
#print EMC.U.Assembly.Ranks
#print EMC.U.Assembly.Remaining
#print EMC.U.Assembly.Realization
#print EMC.U.Assembly.Derived
#print axioms EMC.U.Assembly.inputs
#print axioms EMC.U.Assembly.exterior
#print axioms EMC.U.Assembly.at33
#check EMC.U.Assembly.exterior
#check EMC.U.Assembly.at33
