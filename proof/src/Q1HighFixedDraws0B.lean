import Ticket
import Q1HighFixedPart0
namespace EMC.U.Dispatch.Q1HighFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j4Good : All .q1 j4 := verifyAll (start:=1) (by decide +kernel)
theorem j5Good : All .q1 j5 := verifyAll (start:=1) (by decide +kernel)
theorem j6Good : All .q1 j6 := verifyAll (start:=1) (by decide +kernel)
theorem j7Good : All .q1 j7 := verifyAll (start:=1) (by decide +kernel)
end EMC.U.Dispatch.Q1HighFixed
