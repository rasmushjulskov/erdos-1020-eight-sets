import Arrange
import Catalogue
import Q1HighCuts
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q1High
open EMC.U.Cuts.Q1High
theorem geopart35 : part35.all (multi indexAll) = true := by decide +kernel
theorem geopart36 : part36.all (multi indexAll) = true := by decide +kernel
theorem geopart37 : part37.all (multi indexAll) = true := by decide +kernel
theorem geopart38 : part38.all (multi indexAll) = true := by decide +kernel
theorem geopart39 : part39.all (multi indexAll) = true := by decide +kernel
end Q1High
end EMC.U.Cuts.ProductAxis
