import Ticket
import Q1HighOrdPart4
namespace EMC.U.Dispatch.Q1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j32Good : All .q1 j32 := verifyAll (start:=0) (by decide +kernel)
theorem j33Good : All .q1 j33 := verifyAll (start:=0) (by decide +kernel)
theorem j34Good : All .q1 j34 := verifyAll (start:=0) (by decide +kernel)
theorem j35Good : All .q1 j35 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q1HighOrd
