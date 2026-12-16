import ManyAxes
import P1HighAxes
import P1LowAxes
import Q1HighAxes
import Q1LowAxes
import Q0HighAxes
import Q0LowAxes
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem complete : ManyAxes := ⟨P1High.many,P1Low.many,Q1High.many,Q1Low.many,Q0High.many,Q0Low.many⟩
#print axioms complete
end EMC.U.Cuts.ProductAxis
