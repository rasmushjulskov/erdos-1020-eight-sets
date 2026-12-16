import Case789Inputs
namespace EMC.U.Projection.Concrete.Case789
set_option maxHeartbeats 250000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem covers : cases789.map Prod.fst = representatives 7 (sevenAt 789) := by apply beq_iff_eq.mp; decide +kernel
end EMC.U.Projection.Concrete.Case789
