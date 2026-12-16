import Ticket
import P1HighOrdPart2
namespace EMC.U.Dispatch.P1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j16Good : All .p1 j16 := verifyAll (start:=0) (by decide +kernel)
theorem j17Good : All .p1 j17 := verifyAll (start:=0) (by decide +kernel)
theorem j18Good : All .p1 j18 := verifyAll (start:=0) (by decide +kernel)
theorem j19Good : All .p1 j19 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1HighOrd
