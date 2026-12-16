import ColsP1High
import RowsP1High
namespace EMC.U.Projection.Concrete
set_option maxHeartbeats 180000000
set_option maxRecDepth 150000
set_option Elab.async false
open Pricing
namespace VerifyP1High
theorem totals : Z ds (fun d => d.1) < radix := by decide +kernel
theorem agree : combinePages cs = Z ds (fun d => d.2) := by decide +kernel
theorem exact_counts (h : Histograms) : Exact P1High.cert CostsP1High.entries :=
  via_pages columns rows totals agree h
#print axioms agree
#print axioms exact_counts
end VerifyP1High
end EMC.U.Projection.Concrete
