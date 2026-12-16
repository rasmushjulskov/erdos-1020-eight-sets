import ColsQ1Low
import RowsQ1Low
namespace EMC.U.Projection.Concrete
set_option maxHeartbeats 180000000
set_option maxRecDepth 150000
set_option Elab.async false
open Pricing
namespace VerifyQ1Low
theorem totals : Z ds (fun d => d.1) < radix := by decide +kernel
theorem agree : combinePages cs = Z ds (fun d => d.2) := by decide +kernel
theorem exact_counts (h : Histograms) : Exact Q1Low.cert CostsQ1Low.entries :=
  via_pages columns rows totals agree h
#print axioms agree
#print axioms exact_counts
end VerifyQ1Low
end EMC.U.Projection.Concrete
