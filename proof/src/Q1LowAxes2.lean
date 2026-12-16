import Arrange
import Catalogue
import Q1LowCuts
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q1Low
open EMC.U.Cuts.Q1Low
theorem geopart10 : part10.all (multi indexAll) = true := by decide +kernel
end Q1Low
end EMC.U.Cuts.ProductAxis
