import Remainder
import AllAxes
import P1HighOrdPaid
import P1HighFixedPaid
import P1LowOrdPaid
import P1LowFixedPaid
import Q1HighOrdPaid
import Q1HighFixedPaid
import Q1LowOrdPaid
import Q1LowFixedPaid
import Q0HighOrdPaid
import Q0LowOrdPaid
import Q0LowFixedPaid

/-! The order, deadline, fixed-edge and variance inequalities have been
discharged for all six regions.  The two lower-rank bounds and the six
projection sums are still hypotheses of the classification theorem. -/
namespace EMC.U.Dispatch
open General.Critical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

theorem deadlines : Deadlines :=
  ⟨⟨P1HighOrd.checked,P1HighFixed.checked⟩,
   ⟨P1LowOrd.checked,P1LowFixed.checked⟩,
   ⟨Q1HighOrd.checked,Q1HighFixed.checked⟩,
   ⟨Q1LowOrd.checked,Q1LowFixed.checked⟩,
   ⟨Q0HighOrd.checked,noFixed⟩,
   ⟨Q0LowOrd.checked,Q0LowFixed.checked⟩⟩

theorem gap (six : Bound6) (seven : Bound7) (p : Projections) : Leaves.Gap33 :=
  fun _ sh nf ext => shifted_exterior
    (assemble deadlines six seven p Cuts.ProductAxis.complete) sh nf ext

theorem all_sizes (six : Bound6) (seven : Bound7) (p : Projections) :
    ∀ n, Sets.Classified n := (gap six seven p).classify

theorem deficit (six : Bound6) (seven : Bound7) (p : Projections)
    {n : Nat} (hn : 33 ≤ n) {F : Sets.System n}
    (hu : Sets.Uniform F) (nf : Sets.NoMatching F) (nc : ¬Sets.ThreeCover F) :
    Sets.cardinal F + min (binom (n-18) 7) (474 + (n-33)*71510) ≤ General.B n 8 :=
  Sets.gap_all (gap six seven p) hn hu nf nc
end EMC.U.Dispatch
#print EMC.General.Critical.Bound6
#print EMC.General.Critical.Bound7
#print EMC.U.Dispatch.Projections
#print EMC.U.Assembly.Lifts
#check EMC.U.Dispatch.gap
#check EMC.U.Dispatch.all_sizes
#check EMC.U.Dispatch.deficit
#print axioms EMC.U.Dispatch.deadlines
#print axioms EMC.U.Cuts.ProductAxis.complete
#print axioms EMC.U.Dispatch.gap
#print axioms EMC.U.Dispatch.all_sizes
#print axioms EMC.U.Dispatch.deficit
