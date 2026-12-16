import Ticket
import Q1HighOrdPart2
namespace EMC.U.Dispatch.Q1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j20Good : All .q1 j20 := verifyAll (start:=0) (by decide +kernel)
theorem j21Good : All .q1 j21 := verifyAll (start:=0) (by decide +kernel)
theorem j22Good : All .q1 j22 := verifyAll (start:=0) (by decide +kernel)
theorem j23Good : All .q1 j23 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q1HighOrd
