import Inventory
import CostsQ1High
namespace EMC.U.Projection.Concrete
open Pricing
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem linkQ1High : CostsQ1High.entries.all connected = true := by decide +kernel
end EMC.U.Projection.Concrete
