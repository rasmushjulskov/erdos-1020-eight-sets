import Arrange
import Catalogue
import P1HighCuts
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace P1High
open EMC.U.Cuts.P1High
theorem geopart5 : part5.all (multi indexAll) = true := by decide +kernel
theorem geopart6 : part6.all (multi indexAll) = true := by decide +kernel
theorem geopart7 : part7.all (multi indexAll) = true := by decide +kernel
theorem geopart8 : part8.all (multi indexAll) = true := by decide +kernel
theorem geopart9 : part9.all (multi indexAll) = true := by decide +kernel
end P1High
end EMC.U.Cuts.ProductAxis
