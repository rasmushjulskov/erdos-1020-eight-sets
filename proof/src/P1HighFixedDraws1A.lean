import Ticket
import P1HighFixedPart1
namespace EMC.U.Dispatch.P1HighFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j8Good : All .p1 j8 := verifyAll (start:=1) (by decide +kernel)
theorem j9Good : All .p1 j9 := verifyAll (start:=1) (by decide +kernel)
theorem j10Good : All .p1 j10 := verifyAll (start:=1) (by decide +kernel)
theorem j11Good : All .p1 j11 := verifyAll (start:=1) (by decide +kernel)
end EMC.U.Dispatch.P1HighFixed
