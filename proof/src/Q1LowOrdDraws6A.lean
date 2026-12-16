import Ticket
import Q1LowOrdPart6
namespace EMC.U.Dispatch.Q1LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j48Good : All .q1 j48 := verifyAll (start:=0) (by decide +kernel)
theorem j49Good : All .q1 j49 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q1LowOrd
