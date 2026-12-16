import Ticket
import Q0LowOrdPart2
namespace EMC.U.Dispatch.Q0LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j20Good : All .q0low j20 := verifyAll (start:=0) (by decide +kernel)
theorem j21Good : All .q0low j21 := verifyAll (start:=0) (by decide +kernel)
theorem j22Good : All .q0low j22 := verifyAll (start:=0) (by decide +kernel)
theorem j23Good : All .q0low j23 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0LowOrd
