import Targets

namespace EMC.U.Assembly
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
/- The hypotheses left in the 33-point checker after validating all six
   order streams. The order and frozen-row fields are deliberately separate. -/
structure Unrouted (r : Cert) (v : Region) (j t : Nat) (b : Bool) (cs : List Cuts.Cut)
    (rs : List Four.Record) : Prop where
  deadline : Services v (residualDeadline r rs)
  lift : Projected v r
  slices : Cuts.physical j t b cs
  variance : Cuts.transpose r t b cs

theorem Unrouted.addRoutes {r v j t b cs rs} (h : Unrouted r v j t b cs rs)
    (ord : Routes r) : Target r v j t b cs rs :=
  ⟨ord,h.deadline,h.lift,h.slices,h.variance⟩

structure AfterOrder : Prop where
  p1high : Unrouted P1High.cert .p1 2397256 46 false Cuts.P1High.cuts Four.P1High.rows
  p1low : Unrouted P1Low.cert .p1 2397256 46 true Cuts.P1Low.cuts Four.P1Low.rows
  q1high : Unrouted Q1High.cert .q1 2658888 49 false Cuts.Q1High.cuts Four.Q1High.rows
  q1low : Unrouted Q1Low.cert .q1 2658888 49 true Cuts.Q1Low.cuts Four.Q1Low.rows
  q0high : Unrouted Q0High.cert .q0high 2658888 67 false Cuts.Q0High.cuts Four.Q0High.rows
  q0low : Unrouted Q0Low.cert .q0low 2658888 67 true Cuts.Q0Low.cuts Four.Q0Low.rows
  frozenP1High : Services .p1 (margin P1High.cert fixedS P1High.cert.fixed)
  frozenP1Low : Services .p1 (margin P1Low.cert fixedS P1Low.cert.fixed)
  frozenQ1High : Services .q1 (margin Q1High.cert fixedS Q1High.cert.fixed)
  frozenQ1Low : Services .q1 (margin Q1Low.cert fixedS Q1Low.cert.fixed)
  frozenQ0Low : Services .q0low (margin Q0Low.cert fixedS Q0Low.cert.fixed)

structure SixRoutes : Prop where
  p1high : Routes P1High.cert
  p1low : Routes P1Low.cert
  q1high : Routes Q1High.cert
  q1low : Routes Q1Low.cert
  q0high : Routes Q0High.cert
  q0low : Routes Q0Low.cert

theorem AfterOrder.combine (h : AfterOrder) (q : SixRoutes) : Work :=
  ⟨h.p1high.addRoutes q.p1high,h.p1low.addRoutes q.p1low,
   h.q1high.addRoutes q.q1high,h.q1low.addRoutes q.q1low,
   h.q0high.addRoutes q.q0high,h.q0low.addRoutes q.q0low,
   h.frozenP1High,h.frozenP1Low,h.frozenQ1High,h.frozenQ1Low,h.frozenQ0Low⟩

end EMC.U.Assembly
#print axioms EMC.U.Assembly.AfterOrder.combine
