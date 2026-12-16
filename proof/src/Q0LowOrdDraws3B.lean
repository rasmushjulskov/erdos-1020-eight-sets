import Ticket
import Q0LowOrdPart3
namespace EMC.U.Dispatch.Q0LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j28Good : All .q0low j28 := verifyAll (start:=0) (by decide +kernel)
theorem j29Good : All .q0low j29 := verifyAll (start:=0) (by decide +kernel)
theorem j30Good : All .q0low j30 := verifyAll (start:=0) (by decide +kernel)
theorem j31Good : All .q0low j31 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0LowOrd
