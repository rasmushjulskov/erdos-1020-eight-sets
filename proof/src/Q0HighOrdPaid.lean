import Q0HighOrd
import Q0HighOrdDraws0A
import Q0HighOrdDraws0B
import Q0HighOrdDraws1A
import Q0HighOrdDraws1B
import Q0HighOrdDraws2A
import Q0HighOrdDraws2B
import Q0HighOrdDraws3A
import Q0HighOrdDraws3B
import Q0HighOrdDraws4A
import Q0HighOrdDraws4B
import Q0HighOrdDraws5A
namespace EMC.U.Dispatch.Q0HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
open EMC.U.Q0High
theorem paid : All .q0high jobs := (join (join (join (join (join (join j0Good j1Good) (join j2Good j3Good)) (join (join j4Good j5Good) (join j6Good j7Good))) (join (join (join j8Good j9Good) (join j10Good j11Good)) (join (join j12Good j13Good) (join j14Good j15Good)))) (join (join (join (join j16Good j17Good) (join j18Good j19Good)) (join (join j20Good j21Good) (join j22Good j23Good))) (join (join (join j24Good j25Good) (join j26Good j27Good)) (join (join j28Good j29Good) (join j30Good j31Good))))) (join (join (join (join j32Good j33Good) (join j34Good j35Good)) (join (join j36Good j37Good) (join j38Good j39Good))) (join (join j40Good j41Good) (join j42Good j43Good))))
theorem checked : Proven .q0high cert deadlineS cert.deadline := proved paid
#print axioms checked
end EMC.U.Dispatch.Q0HighOrd
