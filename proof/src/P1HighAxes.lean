import P1HighAxes0
import P1HighAxes1
import P1HighAxes2
import P1HighAxes3
import P1HighAxes4
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
namespace P1High
open EMC.U.Cuts.P1High
theorem many : SingleAxis.Many cuts := by
  apply multiple indexOK EMC.U.Cuts.P1High.valid
  simp only [cuts,List.all_append,geopart0,geopart1,geopart2,geopart3,geopart4,geopart5,geopart6,geopart7,geopart8,geopart9,geopart10,geopart11,geopart12,geopart13,geopart14,geopart15,geopart16,geopart17,geopart18,geopart19,geopart20,geopart21,geopart22,geopart23,Bool.and_self]
#print axioms many
end P1High
end EMC.U.Cuts.ProductAxis
