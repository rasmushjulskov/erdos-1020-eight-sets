import Q0LowAxes0
import Q0LowAxes1
import Q0LowAxes2
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q0Low
open EMC.U.Cuts.Q0Low
theorem many : SingleAxis.Many cuts := by
  apply multiple indexOK EMC.U.Cuts.Q0Low.valid
  simp only [cuts,List.all_append,geopart0,geopart1,geopart2,geopart3,geopart4,geopart5,geopart6,geopart7,geopart8,geopart9,geopart10,geopart11,Bool.and_self]
#print axioms many
end Q0Low
end EMC.U.Cuts.ProductAxis
