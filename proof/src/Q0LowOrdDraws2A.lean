import Ticket
import Q0LowOrdPart2
namespace EMC.U.Dispatch.Q0LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j16Good : All .q0low j16 := verifyAll (start:=0) (by decide +kernel)
theorem j17Good : All .q0low j17 := verifyAll (start:=0) (by decide +kernel)
theorem j18Good : All .q0low j18 := verifyAll (start:=0) (by decide +kernel)
theorem j19Good : All .q0low j19 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0LowOrd
