import Ticket
import Q1HighOrdPart5
namespace EMC.U.Dispatch.Q1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j44Good : All .q1 j44 := verifyAll (start:=0) (by decide +kernel)
theorem j45Good : All .q1 j45 := verifyAll (start:=0) (by decide +kernel)
theorem j46Good : All .q1 j46 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q1HighOrd
