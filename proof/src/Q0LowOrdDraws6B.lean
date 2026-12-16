import Ticket
import Q0LowOrdPart6
namespace EMC.U.Dispatch.Q0LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j52Good : All .q0low j52 := verifyAll (start:=0) (by decide +kernel)
theorem j53Good : All .q0low j53 := verifyAll (start:=0) (by decide +kernel)
theorem j54Good : All .q0low j54 := verifyAll (start:=0) (by decide +kernel)
theorem j55Good : All .q0low j55 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0LowOrd
