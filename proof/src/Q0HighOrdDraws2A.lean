import Ticket
import Q0HighOrdPart2
namespace EMC.U.Dispatch.Q0HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j16Good : All .q0high j16 := verifyAll (start:=0) (by decide +kernel)
theorem j17Good : All .q0high j17 := verifyAll (start:=0) (by decide +kernel)
theorem j18Good : All .q0high j18 := verifyAll (start:=0) (by decide +kernel)
theorem j19Good : All .q0high j19 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0HighOrd
