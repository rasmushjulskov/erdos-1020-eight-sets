import VerifyP1High
import VerifyP1Low
import VerifyQ1High
import VerifyQ1Low
import VerifyQ0High
import VerifyQ0Low
namespace EMC.U.Projection.Concrete
open General.Critical
theorem Histograms.counts (h : Histograms) : Counts :=
  ⟨VerifyP1High.exact_counts h, VerifyP1Low.exact_counts h,
   VerifyQ1High.exact_counts h, VerifyQ1Low.exact_counts h,
   VerifyQ0High.exact_counts h, VerifyQ0Low.exact_counts h⟩
theorem Histograms.all_sizes (h : Histograms) (six : Bound6) (seven : Bound7) :
    ∀ n, Sets.Classified n := Concrete.all_sizes six seven h.counts
end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.Histograms.all_sizes
