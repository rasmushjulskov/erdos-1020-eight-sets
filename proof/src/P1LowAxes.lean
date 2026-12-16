import P1LowAxes0
import P1LowAxes1
import P1LowAxes2
import P1LowAxes3
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace P1Low
open EMC.U.Cuts.P1Low
theorem many : SingleAxis.Many cuts := by
  apply multiple indexOK EMC.U.Cuts.P1Low.valid
  simp only [cuts,List.all_append,geopart0,geopart1,geopart2,geopart3,geopart4,geopart5,geopart6,geopart7,geopart8,geopart9,geopart10,geopart11,geopart12,geopart13,geopart14,geopart15,geopart16,geopart17,geopart18,Bool.and_self]
#print axioms many
end P1Low
end EMC.U.Cuts.ProductAxis
