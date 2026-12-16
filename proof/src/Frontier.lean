import Frequencies
import Progress
import CostsP1High
import CostsP1Low
import CostsQ1High
import CostsQ1Low
import CostsQ0High
import CostsQ0Low

/-! The precise outstanding projection obligations for the supplied
10,039 rows. Their regions, constants and local premium counts are
already proved. The recipes, their prefix bounds and the equality
of the weighted output frequencies remain open. -/
namespace EMC.U.Frontier
open Projection.Pricing General.Critical
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

structure Maps : Prop where
  p1high : Coefficients P1High.cert CostsP1High.entries
  p1low : Coefficients P1Low.cert CostsP1Low.entries
  q1high : Coefficients Q1High.cert CostsQ1High.entries
  q1low : Coefficients Q1Low.cert CostsQ1Low.entries
  q0high : Coefficients Q0High.cert CostsQ0High.entries
  q0low : Coefficients Q0Low.cert CostsQ0Low.entries

theorem rowCount :
    CostsP1High.entries.length + CostsP1Low.entries.length +
    CostsQ1High.entries.length + CostsQ1Low.entries.length +
    CostsQ0High.entries.length + CostsQ0Low.entries.length = 10039 := by
  rw [CostsP1High.count,CostsP1Low.count,CostsQ1High.count,CostsQ1Low.count,
    CostsQ0High.count,CostsQ0Low.count]

theorem columns {C : Cert} {t j ub} (h : Checked C t j ub) :
    C.columns.flatten.length = 18729 := by
  obtain ⟨_,u⟩ := h.parts
  exact u.spec.2.1

theorem columnCount :
    P1High.cert.columns.flatten.length + P1Low.cert.columns.flatten.length +
    Q1High.cert.columns.flatten.length + Q1Low.cert.columns.flatten.length +
    Q0High.cert.columns.flatten.length + Q0Low.cert.columns.flatten.length = 112374 := by
  rw [columns P1High.checked,columns P1Low.checked,columns Q1High.checked,
    columns Q1Low.checked,columns Q0High.checked,columns Q0Low.checked]

theorem Maps.projections (m : Maps) : Dispatch.Projections :=
  ⟨CostsP1High.works
     (sufficient P1High.checked (correct P1High.boxes_checked) m.p1high),CostsP1Low.works
     (sufficient P1Low.checked (correct P1Low.boxes_checked) m.p1low),
   CostsQ1High.works
     (sufficient Q1High.checked (correct Q1High.boxes_checked) m.q1high),CostsQ1Low.works
     (sufficient Q1Low.checked (correct Q1Low.boxes_checked) m.q1low),
   CostsQ0High.works
     (sufficient Q0High.checked (correct Q0High.boxes_checked) m.q0high),CostsQ0Low.works
     (sufficient Q0Low.checked (correct Q0Low.boxes_checked) m.q0low)⟩

theorem gap (six : Bound6) (seven : Bound7) (m : Maps) : Leaves.Gap33 :=
  Dispatch.gap six seven m.projections

theorem all_sizes (six : Bound6) (seven : Bound7) (m : Maps) :
    ∀ n, Sets.Classified n := (gap six seven m).classify

theorem deficit (six : Bound6) (seven : Bound7) (m : Maps)
    {n : Nat} (hn : 33 ≤ n) {F : Sets.System n}
    (hu : Sets.Uniform F) (nf : Sets.NoMatching F) (nc : ¬Sets.ThreeCover F) :
    Sets.cardinal F + min (binom (n-18) 7) (474 + (n-33)*71510) ≤ General.B n 8 :=
  Dispatch.deficit six seven m.projections hn hu nf nc
end EMC.U.Frontier

#print EMC.General.Critical.Bound6
#print EMC.General.Critical.Bound7
#print EMC.U.Frontier.Maps
#print EMC.U.Projection.Pricing.Coefficients
#print EMC.U.Projection.Pricing.contribution
#print EMC.U.Projection.Pricing.Book
#print EMC.U.Projection.Scatter.Recipe
#check EMC.U.Projection.Pricing.counts
#check EMC.U.Frontier.rowCount
#check EMC.U.Frontier.columnCount
#check EMC.U.Frontier.gap
#check EMC.U.Frontier.all_sizes
#check EMC.U.Frontier.deficit
#print axioms EMC.U.Frontier.rowCount
#print axioms EMC.U.Dispatch.deadlines
#print axioms EMC.U.Cuts.ProductAxis.complete
#print axioms EMC.U.Projection.Pricing.checked
#print axioms EMC.U.Projection.Pricing.dominated
#print axioms EMC.U.Frontier.Maps.projections
#print axioms EMC.U.Frontier.gap
#print axioms EMC.U.Frontier.all_sizes
#print axioms EMC.U.Frontier.deficit
