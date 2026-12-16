import Arrange
import Catalogue
import Q0HighCuts
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q0High
open EMC.U.Cuts.Q0High
theorem geopart0 : part0.all (multi indexAll) = true := by decide +kernel
theorem geopart1 : part1.all (multi indexAll) = true := by decide +kernel
theorem geopart2 : part2.all (multi indexAll) = true := by decide +kernel
theorem geopart3 : part3.all (multi indexAll) = true := by decide +kernel
theorem geopart4 : part4.all (multi indexAll) = true := by decide +kernel
end Q0High
end EMC.U.Cuts.ProductAxis
