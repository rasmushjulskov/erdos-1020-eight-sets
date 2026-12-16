import Ticket
import Q0LowFixedPart0
namespace EMC.U.Dispatch.Q0LowFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j4Good : All .q0low j4 := verifyAll (start:=1) (by decide +kernel)
theorem j5Good : All .q0low j5 := verifyAll (start:=1) (by decide +kernel)
theorem j6Good : All .q0low j6 := verifyAll (start:=1) (by decide +kernel)
theorem j7Good : All .q0low j7 := verifyAll (start:=1) (by decide +kernel)
end EMC.U.Dispatch.Q0LowFixed
