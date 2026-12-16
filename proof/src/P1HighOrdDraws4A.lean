import Ticket
import P1HighOrdPart4
namespace EMC.U.Dispatch.P1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j32Good : All .p1 j32 := verifyAll (start:=0) (by decide +kernel)
theorem j33Good : All .p1 j33 := verifyAll (start:=0) (by decide +kernel)
theorem j34Good : All .p1 j34 := verifyAll (start:=0) (by decide +kernel)
theorem j35Good : All .p1 j35 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1HighOrd
