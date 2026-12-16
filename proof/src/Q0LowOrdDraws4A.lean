import Ticket
import Q0LowOrdPart4
namespace EMC.U.Dispatch.Q0LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j32Good : All .q0low j32 := verifyAll (start:=0) (by decide +kernel)
theorem j33Good : All .q0low j33 := verifyAll (start:=0) (by decide +kernel)
theorem j34Good : All .q0low j34 := verifyAll (start:=0) (by decide +kernel)
theorem j35Good : All .q0low j35 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0LowOrd
