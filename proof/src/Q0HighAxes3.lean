import Arrange
import Catalogue
import Q0HighCuts
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q0High
open EMC.U.Cuts.Q0High
theorem geopart15 : part15.all (multi indexAll) = true := by decide +kernel
theorem geopart16 : part16.all (multi indexAll) = true := by decide +kernel
theorem geopart17 : part17.all (multi indexAll) = true := by decide +kernel
theorem geopart18 : part18.all (multi indexAll) = true := by decide +kernel
theorem geopart19 : part19.all (multi indexAll) = true := by decide +kernel
end Q0High
end EMC.U.Cuts.ProductAxis
