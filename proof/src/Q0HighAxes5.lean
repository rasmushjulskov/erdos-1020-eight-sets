import Arrange
import Catalogue
import Q0HighCuts
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q0High
open EMC.U.Cuts.Q0High
theorem geopart25 : part25.all (multi indexAll) = true := by decide +kernel
theorem geopart26 : part26.all (multi indexAll) = true := by decide +kernel
theorem geopart27 : part27.all (multi indexAll) = true := by decide +kernel
theorem geopart28 : part28.all (multi indexAll) = true := by decide +kernel
end Q0High
end EMC.U.Cuts.ProductAxis
