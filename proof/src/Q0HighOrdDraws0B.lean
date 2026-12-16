import Ticket
import Q0HighOrdPart0
namespace EMC.U.Dispatch.Q0HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j4Good : All .q0high j4 := verifyAll (start:=0) (by decide +kernel)
theorem j5Good : All .q0high j5 := verifyAll (start:=0) (by decide +kernel)
theorem j6Good : All .q0high j6 := verifyAll (start:=0) (by decide +kernel)
theorem j7Good : All .q0high j7 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0HighOrd
