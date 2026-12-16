import Q0HighAxes0
import Q0HighAxes1
import Q0HighAxes2
import Q0HighAxes3
import Q0HighAxes4
import Q0HighAxes5
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q0High
open EMC.U.Cuts.Q0High
theorem many : SingleAxis.Many cuts := by
  apply multiple indexOK EMC.U.Cuts.Q0High.valid
  simp only [cuts,List.all_append,geopart0,geopart1,geopart2,geopart3,geopart4,geopart5,geopart6,geopart7,geopart8,geopart9,geopart10,geopart11,geopart12,geopart13,geopart14,geopart15,geopart16,geopart17,geopart18,geopart19,geopart20,geopart21,geopart22,geopart23,geopart24,geopart25,geopart26,geopart27,geopart28,Bool.and_self]
#print axioms many
end Q0High
end EMC.U.Cuts.ProductAxis
