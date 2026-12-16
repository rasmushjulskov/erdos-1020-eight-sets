import Ticket
import Q0LowFixedPart2
namespace EMC.U.Dispatch.Q0LowFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j16Good : All .q0low j16 := verifyAll (start:=1) (by decide +kernel)
theorem j17Good : All .q0low j17 := verifyAll (start:=1) (by decide +kernel)
end EMC.U.Dispatch.Q0LowFixed
