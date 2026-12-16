import P1HighOrd
import P1HighOrdDraws0A
import P1HighOrdDraws0B
import P1HighOrdDraws1A
import P1HighOrdDraws1B
import P1HighOrdDraws2A
import P1HighOrdDraws2B
import P1HighOrdDraws3A
import P1HighOrdDraws3B
import P1HighOrdDraws4A
import P1HighOrdDraws4B
import P1HighOrdDraws5A
import P1HighOrdDraws5B
import P1HighOrdDraws6A
namespace EMC.U.Dispatch.P1HighOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
open EMC.U.P1High
theorem paid : All .p1 jobs := (join (join (join (join (join (join j0Good j1Good) (join j2Good j3Good)) (join (join j4Good j5Good) (join j6Good j7Good))) (join (join (join j8Good j9Good) (join j10Good j11Good)) (join (join j12Good j13Good) (join j14Good j15Good)))) (join (join (join (join j16Good j17Good) (join j18Good j19Good)) (join (join j20Good j21Good) (join j22Good j23Good))) (join (join (join j24Good j25Good) (join j26Good j27Good)) (join (join j28Good j29Good) (join j30Good j31Good))))) (join (join (join (join (join j32Good j33Good) (join j34Good j35Good)) (join (join j36Good j37Good) (join j38Good j39Good))) (join (join (join j40Good j41Good) (join j42Good j43Good)) (join (join j44Good j45Good) (join j46Good j47Good)))) (join j48Good j49Good)))
theorem checked : Proven .p1 cert deadlineS cert.deadline := proved paid
#print axioms checked
end EMC.U.Dispatch.P1HighOrd
