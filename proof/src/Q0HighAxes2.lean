import Arrange
import Catalogue
import Q0HighCuts
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q0High
open EMC.U.Cuts.Q0High
theorem geopart10 : part10.all (multi indexAll) = true := by decide +kernel
theorem geopart11 : part11.all (multi indexAll) = true := by decide +kernel
theorem geopart12 : part12.all (multi indexAll) = true := by decide +kernel
theorem geopart13 : part13.all (multi indexAll) = true := by decide +kernel
theorem geopart14 : part14.all (multi indexAll) = true := by decide +kernel
end Q0High
end EMC.U.Cuts.ProductAxis
