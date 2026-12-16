import Arrange
import Catalogue
import Q1HighCuts
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q1High
open EMC.U.Cuts.Q1High
theorem geopart20 : part20.all (multi indexAll) = true := by decide +kernel
theorem geopart21 : part21.all (multi indexAll) = true := by decide +kernel
theorem geopart22 : part22.all (multi indexAll) = true := by decide +kernel
theorem geopart23 : part23.all (multi indexAll) = true := by decide +kernel
theorem geopart24 : part24.all (multi indexAll) = true := by decide +kernel
end Q1High
end EMC.U.Cuts.ProductAxis
