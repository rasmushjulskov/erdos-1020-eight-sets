import Ticket
import Q0LowFixedPart1
namespace EMC.U.Dispatch.Q0LowFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j12Good : All .q0low j12 := verifyAll (start:=1) (by decide +kernel)
theorem j13Good : All .q0low j13 := verifyAll (start:=1) (by decide +kernel)
theorem j14Good : All .q0low j14 := verifyAll (start:=1) (by decide +kernel)
theorem j15Good : All .q0low j15 := verifyAll (start:=1) (by decide +kernel)
end EMC.U.Dispatch.Q0LowFixed
