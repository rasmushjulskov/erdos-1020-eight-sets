import ColsQ0High
import RowsQ0High
namespace EMC.U.Projection.Concrete
set_option maxHeartbeats 180000000
set_option maxRecDepth 150000
set_option Elab.async false
open Pricing
namespace VerifyQ0High
theorem totals : Z ds (fun d => d.1) < radix := by decide +kernel
theorem agree : combinePages cs = Z ds (fun d => d.2) := by decide +kernel
theorem exact_counts (h : Histograms) : Exact Q0High.cert CostsQ0High.entries :=
  via_pages columns rows totals agree h
#print axioms agree
#print axioms exact_counts
end VerifyQ0High
end EMC.U.Projection.Concrete
