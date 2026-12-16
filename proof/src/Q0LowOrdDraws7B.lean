import Ticket
import Q0LowOrdPart7
namespace EMC.U.Dispatch.Q0LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j60Good : All .q0low j60 := verifyAll (start:=0) (by decide +kernel)
theorem j61Good : All .q0low j61 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0LowOrd
