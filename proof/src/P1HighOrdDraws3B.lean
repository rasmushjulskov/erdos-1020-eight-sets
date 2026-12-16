import Ticket
import P1HighOrdPart3
namespace EMC.U.Dispatch.P1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j28Good : All .p1 j28 := verifyAll (start:=0) (by decide +kernel)
theorem j29Good : All .p1 j29 := verifyAll (start:=0) (by decide +kernel)
theorem j30Good : All .p1 j30 := verifyAll (start:=0) (by decide +kernel)
theorem j31Good : All .p1 j31 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1HighOrd
