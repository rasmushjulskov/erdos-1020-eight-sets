import Ticket
import P1LowOrdPart6
namespace EMC.U.Dispatch.P1LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j48Good : All .p1 j48 := verifyAll (start:=0) (by decide +kernel)
theorem j49Good : All .p1 j49 := verifyAll (start:=0) (by decide +kernel)
theorem j50Good : All .p1 j50 := verifyAll (start:=0) (by decide +kernel)
theorem j51Good : All .p1 j51 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1LowOrd
