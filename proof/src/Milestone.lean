import Realize
import LinkP1High
import LinkP1Low
import LinkQ1High
import LinkQ1Low
import LinkQ0High
import LinkQ0Low

/-! No map, pattern, layout, allocation or trace has to be provided
by the caller. Only fixed numerical sums and the two lower ranks remain. -/
namespace EMC.U.Projection.Concrete
open General.Critical Pricing
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

structure Counts : Prop where
  p1high : Exact P1High.cert CostsP1High.entries
  p1low : Exact P1Low.cert CostsP1Low.entries
  q1high : Exact Q1High.cert CostsQ1High.entries
  q1low : Exact Q1Low.cert CostsQ1Low.entries
  q0high : Exact Q0High.cert CostsQ0High.entries
  q0low : Exact Q0Low.cert CostsQ0Low.entries

theorem Counts.maps (m : Counts) : Frontier.Maps :=
  ⟨sufficient P1High.checked (Pricing.correct P1High.boxes_checked) linkP1High m.p1high,
   sufficient P1Low.checked (Pricing.correct P1Low.boxes_checked) linkP1Low m.p1low,
   sufficient Q1High.checked (Pricing.correct Q1High.boxes_checked) linkQ1High m.q1high,
   sufficient Q1Low.checked (Pricing.correct Q1Low.boxes_checked) linkQ1Low m.q1low,
   sufficient Q0High.checked (Pricing.correct Q0High.boxes_checked) linkQ0High m.q0high,
   sufficient Q0Low.checked (Pricing.correct Q0Low.boxes_checked) linkQ0Low m.q0low⟩

theorem gap (six : Bound6) (seven : Bound7) (m : Counts) : Leaves.Gap33 :=
  Frontier.gap six seven m.maps

theorem all_sizes (six : Bound6) (seven : Bound7) (m : Counts) :
    ∀ n, Sets.Classified n := Frontier.all_sizes six seven m.maps

theorem deficit (six : Bound6) (seven : Bound7) (m : Counts)
    {n : Nat} (hn : 33 ≤ n) {F : Sets.System n}
    (hu : Sets.Uniform F) (nf : Sets.NoMatching F) (nc : ¬Sets.ThreeCover F) :
    Sets.cardinal F + min (binom (n-18) 7) (474 + (n-33)*71510) ≤ General.B n 8 :=
  Frontier.deficit six seven m.maps hn hu nf nc
end EMC.U.Projection.Concrete
open EMC.U.Projection.Concrete
#print EMC.General.Critical.Bound6
#print EMC.General.Critical.Bound7
#print Counts
#print Exact
#print hits
#print multiplicity
#check sixCount
#check sevenCount
#check EMC.U.Frontier.rowCount
#check EMC.U.Frontier.columnCount
#check gap
#check all_sizes
#check deficit
#print axioms output_valid
#print axioms trace
#print axioms checked_cap
#print axioms book
#print axioms computed
#print axioms caps_proved
#print axioms Counts.maps
#print axioms gap
#print axioms all_sizes
#print axioms deficit
