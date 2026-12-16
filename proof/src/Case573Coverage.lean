import Case573Inputs
namespace EMC.U.Projection.Concrete.Case573
set_option maxHeartbeats 250000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem covers : cases573.map Prod.fst = representatives 6 (sixAt 573) := by apply beq_iff_eq.mp; decide +kernel
end EMC.U.Projection.Concrete.Case573
