import Ticket
import Q0LowOrdPart3
namespace EMC.U.Dispatch.Q0LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j24Good : All .q0low j24 := verifyAll (start:=0) (by decide +kernel)
theorem j25Good : All .q0low j25 := verifyAll (start:=0) (by decide +kernel)
theorem j26Good : All .q0low j26 := verifyAll (start:=0) (by decide +kernel)
theorem j27Good : All .q0low j27 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0LowOrd
