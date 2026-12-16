import Research
import Tally

/-! Deadlines are discharged directly by physical inequalities. They
are independent of both rank bounds, the projections, and the variance
placements. -/
namespace EMC.U.Dispatch
open Assembly General.Critical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

structure Paid (v : Region) (r : Cert) : Prop where
  ordinary : Proven v r deadlineS r.deadline
  fixed : Proven v r fixedS r.fixed

structure Deadlines : Prop where
  p1high : Paid .p1 P1High.cert
  p1low : Paid .p1 P1Low.cert
  q1high : Paid .q1 Q1High.cert
  q1low : Paid .q1 Q1Low.cert
  q0high : Paid .q0high Q0High.cert
  q0low : Paid .q0low Q0Low.cert

structure Projections : Prop where
  p1high : Lifts .p1 P1High.cert
  p1low : Lifts .p1 P1Low.cert
  q1high : Lifts .q1 Q1High.cert
  q1low : Lifts .q1 Q1Low.cert
  q0high : Lifts .q0high Q0High.cert
  q0low : Lifts .q0low Q0Low.cert

theorem noFixed : Proven .q0high Q0High.cert fixedS Q0High.cert.fixed := by
  intro F _ _ _
  apply Int.sub_nonneg.mp
  rw [show _ - _ = margin Q0High.cert fixedS Q0High.cert.fixed (holes F) from rfl,
    Q0High.fixed_empty]
  exact Int.le_refl _

theorem leafRows {v r j t b cs} (d : Paid v r) (lift : Lifts v r)
    (ord : Routes r) (slices : Cuts.physical j t b cs) (trans : Cuts.transpose r t b cs)
    (ok : ∀ c ∈ cs, Cuts.Good j b c) (ranks : Assembly.Ranks) : Need r v j t b := by
  intro F sh nf _ facts p
  have row {s rhs} (proof : Derived v j t b (margin r s rhs)) : Row r (holes F) s rhs :=
    Int.sub_nonneg.mp (proof.sound ranks sh nf facts p)
  exact ⟨row (order_rows ord), d.ordinary sh nf facts, d.fixed sh nf facts,
    Int.sub_nonneg.mp (lift.sound ranks sh nf facts p),row (Cuts.variance ok slices trans)⟩

theorem assemble (d : Deadlines) (s : Bound6) (t : Bound7) (p : Projections)
    (g : Cuts.ManyAxes) : Inputs := by
  have r := ranks_iff.mpr ⟨s,t⟩
  have a := g.systems
  exact
    ⟨leafRows d.p1high p.p1high sixRoutes.p1high (Cuts.P1High.physicalBySystems a.p1high)
       transposed.p1high Cuts.P1High.valid r,
     leafRows d.p1low p.p1low sixRoutes.p1low (Cuts.P1Low.physicalBySystems a.p1low)
       transposed.p1low Cuts.P1Low.valid r,
     leafRows d.q1high p.q1high sixRoutes.q1high (Cuts.Q1High.physicalBySystems a.q1high)
       transposed.q1high Cuts.Q1High.valid r,
     leafRows d.q1low p.q1low sixRoutes.q1low (Cuts.Q1Low.physicalBySystems a.q1low)
       transposed.q1low Cuts.Q1Low.valid r,
     leafRows d.q0high p.q0high sixRoutes.q0high (Cuts.Q0High.physicalBySystems a.q0high)
       transposed.q0high Cuts.Q0High.valid r,
     leafRows d.q0low p.q0low sixRoutes.q0low (Cuts.Q0Low.physicalBySystems a.q0low)
       transposed.q0low Cuts.Q0Low.valid r⟩
end EMC.U.Dispatch
#print axioms EMC.U.Dispatch.assemble
