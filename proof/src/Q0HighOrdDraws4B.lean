import Ticket
import Q0HighOrdPart4
namespace EMC.U.Dispatch.Q0HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j36Good : All .q0high j36 := verifyAll (start:=0) (by decide +kernel)
theorem j37Good : All .q0high j37 := verifyAll (start:=0) (by decide +kernel)
theorem j38Good : All .q0high j38 := verifyAll (start:=0) (by decide +kernel)
theorem j39Good : All .q0high j39 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0HighOrd
