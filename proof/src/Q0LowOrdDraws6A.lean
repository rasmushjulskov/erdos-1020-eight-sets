import Ticket
import Q0LowOrdPart6
namespace EMC.U.Dispatch.Q0LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j48Good : All .q0low j48 := verifyAll (start:=0) (by decide +kernel)
theorem j49Good : All .q0low j49 := verifyAll (start:=0) (by decide +kernel)
theorem j50Good : All .q0low j50 := verifyAll (start:=0) (by decide +kernel)
theorem j51Good : All .q0low j51 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0LowOrd
