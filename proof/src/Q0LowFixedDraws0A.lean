import Ticket
import Q0LowFixedPart0
namespace EMC.U.Dispatch.Q0LowFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j0Good : All .q0low j0 := verifyAll (start:=1) (by decide +kernel)
theorem j1Good : All .q0low j1 := verifyAll (start:=1) (by decide +kernel)
theorem j2Good : All .q0low j2 := verifyAll (start:=1) (by decide +kernel)
theorem j3Good : All .q0low j3 := verifyAll (start:=1) (by decide +kernel)
end EMC.U.Dispatch.Q0LowFixed
