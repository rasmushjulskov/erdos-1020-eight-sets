import Ticket
import Q0HighOrdPart3
namespace EMC.U.Dispatch.Q0HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j28Good : All .q0high j28 := verifyAll (start:=0) (by decide +kernel)
theorem j29Good : All .q0high j29 := verifyAll (start:=0) (by decide +kernel)
theorem j30Good : All .q0high j30 := verifyAll (start:=0) (by decide +kernel)
theorem j31Good : All .q0high j31 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0HighOrd
