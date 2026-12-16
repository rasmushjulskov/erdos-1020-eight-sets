import Ticket
import Q1HighFixedPart2
namespace EMC.U.Dispatch.Q1HighFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j16Good : All .q1 j16 := verifyAll (start:=1) (by decide +kernel)
theorem j17Good : All .q1 j17 := verifyAll (start:=1) (by decide +kernel)
theorem j18Good : All .q1 j18 := verifyAll (start:=1) (by decide +kernel)
theorem j19Good : All .q1 j19 := verifyAll (start:=1) (by decide +kernel)
end EMC.U.Dispatch.Q1HighFixed
