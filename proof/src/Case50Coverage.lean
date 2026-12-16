import Case50Inputs
namespace EMC.U.Projection.Concrete.Case50
set_option maxHeartbeats 250000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem covers : cases50.map Prod.fst = representatives 6 (sixAt 50) := by apply beq_iff_eq.mp; decide +kernel
end EMC.U.Projection.Concrete.Case50
