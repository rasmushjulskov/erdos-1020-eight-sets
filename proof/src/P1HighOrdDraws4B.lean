import Ticket
import P1HighOrdPart4
namespace EMC.U.Dispatch.P1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j36Good : All .p1 j36 := verifyAll (start:=0) (by decide +kernel)
theorem j37Good : All .p1 j37 := verifyAll (start:=0) (by decide +kernel)
theorem j38Good : All .p1 j38 := verifyAll (start:=0) (by decide +kernel)
theorem j39Good : All .p1 j39 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1HighOrd
