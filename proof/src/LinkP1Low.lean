import Inventory
import CostsP1Low
namespace EMC.U.Projection.Concrete
open Pricing
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem linkP1Low : CostsP1Low.entries.all connected = true := by decide +kernel
end EMC.U.Projection.Concrete
