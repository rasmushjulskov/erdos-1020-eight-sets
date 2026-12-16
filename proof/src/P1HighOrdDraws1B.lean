import Ticket
import P1HighOrdPart1
namespace EMC.U.Dispatch.P1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j12Good : All .p1 j12 := verifyAll (start:=0) (by decide +kernel)
theorem j13Good : All .p1 j13 := verifyAll (start:=0) (by decide +kernel)
theorem j14Good : All .p1 j14 := verifyAll (start:=0) (by decide +kernel)
theorem j15Good : All .p1 j15 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1HighOrd
