import Arrange
import Catalogue
import Q0LowCuts
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q0Low
open EMC.U.Cuts.Q0Low
theorem geopart10 : part10.all (multi indexAll) = true := by decide +kernel
theorem geopart11 : part11.all (multi indexAll) = true := by decide +kernel
end Q0Low
end EMC.U.Cuts.ProductAxis
