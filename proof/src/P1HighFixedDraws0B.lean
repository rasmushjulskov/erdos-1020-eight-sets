import Ticket
import P1HighFixedPart0
namespace EMC.U.Dispatch.P1HighFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j4Good : All .p1 j4 := verifyAll (start:=1) (by decide +kernel)
theorem j5Good : All .p1 j5 := verifyAll (start:=1) (by decide +kernel)
theorem j6Good : All .p1 j6 := verifyAll (start:=1) (by decide +kernel)
theorem j7Good : All .p1 j7 := verifyAll (start:=1) (by decide +kernel)
end EMC.U.Dispatch.P1HighFixed
