import Ticket
import P1HighOrdPart5
namespace EMC.U.Dispatch.P1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j44Good : All .p1 j44 := verifyAll (start:=0) (by decide +kernel)
theorem j45Good : All .p1 j45 := verifyAll (start:=0) (by decide +kernel)
theorem j46Good : All .p1 j46 := verifyAll (start:=0) (by decide +kernel)
theorem j47Good : All .p1 j47 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.P1HighOrd
