import Ticket
import P1HighFixedPart2
namespace EMC.U.Dispatch.P1HighFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j16Good : All .p1 j16 := verifyAll (start:=1) (by decide +kernel)
theorem j17Good : All .p1 j17 := verifyAll (start:=1) (by decide +kernel)
end EMC.U.Dispatch.P1HighFixed
