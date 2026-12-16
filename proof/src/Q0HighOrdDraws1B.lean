import Ticket
import Q0HighOrdPart1
namespace EMC.U.Dispatch.Q0HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j12Good : All .q0high j12 := verifyAll (start:=0) (by decide +kernel)
theorem j13Good : All .q0high j13 := verifyAll (start:=0) (by decide +kernel)
theorem j14Good : All .q0high j14 := verifyAll (start:=0) (by decide +kernel)
theorem j15Good : All .q0high j15 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0HighOrd
