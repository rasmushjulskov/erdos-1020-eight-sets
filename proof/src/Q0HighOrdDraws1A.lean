import Ticket
import Q0HighOrdPart1
namespace EMC.U.Dispatch.Q0HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j8Good : All .q0high j8 := verifyAll (start:=0) (by decide +kernel)
theorem j9Good : All .q0high j9 := verifyAll (start:=0) (by decide +kernel)
theorem j10Good : All .q0high j10 := verifyAll (start:=0) (by decide +kernel)
theorem j11Good : All .q0high j11 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0HighOrd
