import Ticket
import Q0LowOrdPart7
namespace EMC.U.Dispatch.Q0LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem j56Good : All .q0low j56 := verifyAll (start:=0) (by decide +kernel)
theorem j57Good : All .q0low j57 := verifyAll (start:=0) (by decide +kernel)
theorem j58Good : All .q0low j58 := verifyAll (start:=0) (by decide +kernel)
theorem j59Good : All .q0low j59 := verifyAll (start:=0) (by decide +kernel)
end EMC.U.Dispatch.Q0LowOrd
