import Ticket
import P1HighOrdPart6
namespace EMC.U.Dispatch.P1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j48Good : All .p1 j48 := verifyAll (start:=0) (by decide +kernel)
theorem j49Good : All .p1 j49 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1HighOrd
