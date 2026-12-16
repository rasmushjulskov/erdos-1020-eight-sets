import Q1HighAxes0
import Q1HighAxes1
import Q1HighAxes2
import Q1HighAxes3
import Q1HighAxes4
import Q1HighAxes5
import Q1HighAxes6
import Q1HighAxes7
import Q1HighAxes8
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace Q1High
open EMC.U.Cuts.Q1High
theorem many : SingleAxis.Many cuts := by
  apply multiple indexOK EMC.U.Cuts.Q1High.valid
  simp only [cuts,List.all_append,geopart0,geopart1,geopart2,geopart3,geopart4,geopart5,geopart6,geopart7,geopart8,geopart9,geopart10,geopart11,geopart12,geopart13,geopart14,geopart15,geopart16,geopart17,geopart18,geopart19,geopart20,geopart21,geopart22,geopart23,geopart24,geopart25,geopart26,geopart27,geopart28,geopart29,geopart30,geopart31,geopart32,geopart33,geopart34,geopart35,geopart36,geopart37,geopart38,geopart39,geopart40,Bool.and_self]
#print axioms many
end Q1High
end EMC.U.Cuts.ProductAxis
