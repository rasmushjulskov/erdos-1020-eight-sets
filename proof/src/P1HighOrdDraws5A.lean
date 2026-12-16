import Ticket
import P1HighOrdPart5
namespace EMC.U.Dispatch.P1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j40Good : All .p1 j40 := verifyAll (start:=0) (by decide +kernel)
theorem j41Good : All .p1 j41 := verifyAll (start:=0) (by decide +kernel)
theorem j42Good : All .p1 j42 := verifyAll (start:=0) (by decide +kernel)
theorem j43Good : All .p1 j43 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1HighOrd
