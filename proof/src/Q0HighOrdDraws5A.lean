import Ticket
import Q0HighOrdPart5
namespace EMC.U.Dispatch.Q0HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j40Good : All .q0high j40 := verifyAll (start:=0) (by decide +kernel)
theorem j41Good : All .q0high j41 := verifyAll (start:=0) (by decide +kernel)
theorem j42Good : All .q0high j42 := verifyAll (start:=0) (by decide +kernel)
theorem j43Good : All .q0high j43 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0HighOrd
