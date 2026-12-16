import Ticket
import Q0LowOrdPart1
namespace EMC.U.Dispatch.Q0LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j8Good : All .q0low j8 := verifyAll (start:=0) (by decide +kernel)
theorem j9Good : All .q0low j9 := verifyAll (start:=0) (by decide +kernel)
theorem j10Good : All .q0low j10 := verifyAll (start:=0) (by decide +kernel)
theorem j11Good : All .q0low j11 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0LowOrd
