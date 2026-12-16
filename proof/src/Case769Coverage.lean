import Case769Inputs
namespace EMC.U.Projection.Concrete.Case769
set_option maxHeartbeats 250000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem covers : cases769.map Prod.fst = representatives 7 (sevenAt 769) := by apply beq_iff_eq.mp; decide +kernel
end EMC.U.Projection.Concrete.Case769
