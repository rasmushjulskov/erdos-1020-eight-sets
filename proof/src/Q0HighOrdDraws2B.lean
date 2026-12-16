import Ticket
import Q0HighOrdPart2
namespace EMC.U.Dispatch.Q0HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j20Good : All .q0high j20 := verifyAll (start:=0) (by decide +kernel)
theorem j21Good : All .q0high j21 := verifyAll (start:=0) (by decide +kernel)
theorem j22Good : All .q0high j22 := verifyAll (start:=0) (by decide +kernel)
theorem j23Good : All .q0high j23 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0HighOrd
