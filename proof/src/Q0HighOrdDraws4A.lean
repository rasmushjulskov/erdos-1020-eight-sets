import Ticket
import Q0HighOrdPart4
namespace EMC.U.Dispatch.Q0HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j32Good : All .q0high j32 := verifyAll (start:=0) (by decide +kernel)
theorem j33Good : All .q0high j33 := verifyAll (start:=0) (by decide +kernel)
theorem j34Good : All .q0high j34 := verifyAll (start:=0) (by decide +kernel)
theorem j35Good : All .q0high j35 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0HighOrd
