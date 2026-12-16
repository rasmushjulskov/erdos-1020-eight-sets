import Ticket
import Q1HighOrdPart1
namespace EMC.U.Dispatch.Q1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j8Good : All .q1 j8 := verifyAll (start:=0) (by decide +kernel)
theorem j9Good : All .q1 j9 := verifyAll (start:=0) (by decide +kernel)
theorem j10Good : All .q1 j10 := verifyAll (start:=0) (by decide +kernel)
theorem j11Good : All .q1 j11 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q1HighOrd
