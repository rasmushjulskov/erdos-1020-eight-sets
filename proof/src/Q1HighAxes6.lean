import Arrange
import Catalogue
import Q1HighCuts
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q1High
open EMC.U.Cuts.Q1High
theorem geopart30 : part30.all (multi indexAll) = true := by decide +kernel
theorem geopart31 : part31.all (multi indexAll) = true := by decide +kernel
theorem geopart32 : part32.all (multi indexAll) = true := by decide +kernel
theorem geopart33 : part33.all (multi indexAll) = true := by decide +kernel
theorem geopart34 : part34.all (multi indexAll) = true := by decide +kernel
end Q1High
end EMC.U.Cuts.ProductAxis
