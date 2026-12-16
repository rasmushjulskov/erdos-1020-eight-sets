import Ticket
import P1HighFixedPart0
namespace EMC.U.Dispatch.P1HighFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j0Good : All .p1 j0 := verifyAll (start:=1) (by decide +kernel)
theorem j1Good : All .p1 j1 := verifyAll (start:=1) (by decide +kernel)
theorem j2Good : All .p1 j2 := verifyAll (start:=1) (by decide +kernel)
theorem j3Good : All .p1 j3 := verifyAll (start:=1) (by decide +kernel)
end EMC.U.Dispatch.P1HighFixed
