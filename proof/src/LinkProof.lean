import CriticalEight
import Limits8
import OrderedWork
import ManyAxes
import AlternativeRows

/-! Join the transfer proofs, slice comparisons and the flexible
projection rule. The remaining fields describe checkable physical data. -/
namespace EMC.U.Assembly
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

structure Transposes : Prop where
  p1high : Cuts.transpose P1High.cert 46 false Cuts.P1High.cuts
  p1low : Cuts.transpose P1Low.cert 46 true Cuts.P1Low.cuts
  q1high : Cuts.transpose Q1High.cert 49 false Cuts.Q1High.cuts
  q1low : Cuts.transpose Q1Low.cert 49 true Cuts.Q1Low.cuts
  q0high : Cuts.transpose Q0High.cert 67 false Cuts.Q0High.cuts
  q0low : Cuts.transpose Q0Low.cert 67 true Cuts.Q0Low.cuts

structure Witnesses : Prop where
  p1high : PhysicalRows P1High.cert .p1 Four.P1High.rows
  p1low : PhysicalRows P1Low.cert .p1 Four.P1Low.rows
  q1high : PhysicalRows Q1High.cert .q1 Four.Q1High.rows
  q1low : PhysicalRows Q1Low.cert .q1 Four.Q1Low.rows
  q0high : PhysicalRows Q0High.cert .q0high Four.Q0High.rows
  q0low : PhysicalRows Q0Low.cert .q0low Four.Q0Low.rows
  frozenP1High : Services .p1 (margin P1High.cert fixedS P1High.cert.fixed)
  frozenP1Low : Services .p1 (margin P1Low.cert fixedS P1Low.cert.fixed)
  frozenQ1High : Services .q1 (margin Q1High.cert fixedS Q1High.cert.fixed)
  frozenQ1Low : Services .q1 (margin Q1Low.cert fixedS Q1Low.cert.fixed)
  frozenQ0Low : Services .q0low (margin Q0Low.cert fixedS Q0Low.cert.fixed)
  geometry : Cuts.ManyAxes

theorem Witnesses.close (w : Witnesses) (v : Transposes) (r : Ranks) : Inputs := by
  have axes := w.geometry.systems
  exact
    ⟨w.p1high.need sixRoutes.p1high (Cuts.P1High.physicalBySystems axes.p1high)
       v.p1high Cuts.P1High.valid Four.P1High.valid (service_rows w.frozenP1High) r,
     w.p1low.need sixRoutes.p1low (Cuts.P1Low.physicalBySystems axes.p1low)
       v.p1low Cuts.P1Low.valid Four.P1Low.valid (service_rows w.frozenP1Low) r,
     w.q1high.need sixRoutes.q1high (Cuts.Q1High.physicalBySystems axes.q1high)
       v.q1high Cuts.Q1High.valid Four.Q1High.valid (service_rows w.frozenQ1High) r,
     w.q1low.need sixRoutes.q1low (Cuts.Q1Low.physicalBySystems axes.q1low)
       v.q1low Cuts.Q1Low.valid Four.Q1Low.valid (service_rows w.frozenQ1Low) r,
     w.q0high.need sixRoutes.q0high (Cuts.Q0High.physicalBySystems axes.q0high)
       v.q0high Cuts.Q0High.valid Four.Q0High.valid Q0High.no_fixed_rows r,
     w.q0low.need sixRoutes.q0low (Cuts.Q0Low.physicalBySystems axes.q0low)
       v.q0low Cuts.Q0Low.valid Four.Q0Low.valid (service_rows w.frozenQ0Low) r⟩
end EMC.U.Assembly
#print axioms EMC.U.Assembly.Witnesses.close

namespace EMC.Leaves
theorem of_work (six : General.Critical.Bound6) (seven : General.Critical.Bound7)
    (work : U.Assembly.Work) : Gap33 :=
  fun _ sh nf ext => U.Assembly.shifted33
    (General.Critical.ranks_iff.mpr ⟨six,seven⟩) work sh nf ext
end EMC.Leaves
namespace EMC.Sets
open General
theorem via_candidates (h : ∀ F, Critical.Candidate8 F → card F ≤ 8030757) :
    ∀ n, Classified n :=
  Leaves.Gap33.classify (Critical.gap_iff.mpr h)
end EMC.Sets
#print axioms EMC.Sets.via_candidates
#print EMC.General.Critical.Candidate8
#check EMC.FourCover.exact_near33
#check EMC.FourCover.exact_nested
#check EMC.General.Critical.gap_iff
#print axioms EMC.FourCover.exact_near33
#print axioms EMC.FourCover.exact_nested
#print axioms EMC.General.Critical.gap_iff
#print axioms EMC.Leaves.of_work
