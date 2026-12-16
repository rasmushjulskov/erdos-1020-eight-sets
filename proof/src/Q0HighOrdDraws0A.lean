import Ticket
import Q0HighOrdPart0
namespace EMC.U.Dispatch.Q0HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j0Good : All .q0high j0 := verifyAll (start:=0) (by decide +kernel)
theorem j1Good : All .q0high j1 := verifyAll (start:=0) (by decide +kernel)
theorem j2Good : All .q0high j2 := verifyAll (start:=0) (by decide +kernel)
theorem j3Good : All .q0high j3 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0HighOrd
