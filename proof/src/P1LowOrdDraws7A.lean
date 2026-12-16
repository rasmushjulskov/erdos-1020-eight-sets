import Ticket
import P1LowOrdPart7
namespace EMC.U.Dispatch.P1LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j56Good : All .p1 j56 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1LowOrd
