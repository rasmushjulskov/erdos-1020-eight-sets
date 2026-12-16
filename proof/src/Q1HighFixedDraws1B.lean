import Ticket
import Q1HighFixedPart1
namespace EMC.U.Dispatch.Q1HighFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j12Good : All .q1 j12 := verifyAll (start:=1) (by decide +kernel)
theorem j13Good : All .q1 j13 := verifyAll (start:=1) (by decide +kernel)
theorem j14Good : All .q1 j14 := verifyAll (start:=1) (by decide +kernel)
theorem j15Good : All .q1 j15 := verifyAll (start:=1) (by decide +kernel)
end EMC.U.Dispatch.Q1HighFixed
