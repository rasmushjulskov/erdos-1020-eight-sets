import Ticket
import P1HighOrdPart2
namespace EMC.U.Dispatch.P1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j20Good : All .p1 j20 := verifyAll (start:=0) (by decide +kernel)
theorem j21Good : All .p1 j21 := verifyAll (start:=0) (by decide +kernel)
theorem j22Good : All .p1 j22 := verifyAll (start:=0) (by decide +kernel)
theorem j23Good : All .p1 j23 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1HighOrd
