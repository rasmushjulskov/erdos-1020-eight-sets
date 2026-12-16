import Ticket
import P1LowOrdPart6
namespace EMC.U.Dispatch.P1LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j52Good : All .p1 j52 := verifyAll (start:=0) (by decide +kernel)
theorem j53Good : All .p1 j53 := verifyAll (start:=0) (by decide +kernel)
theorem j54Good : All .p1 j54 := verifyAll (start:=0) (by decide +kernel)
theorem j55Good : All .p1 j55 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1LowOrd
