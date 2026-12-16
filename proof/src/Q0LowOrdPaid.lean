import Q0LowOrd
import Q0LowOrdDraws0A
import Q0LowOrdDraws0B
import Q0LowOrdDraws1A
import Q0LowOrdDraws1B
import Q0LowOrdDraws2A
import Q0LowOrdDraws2B
import Q0LowOrdDraws3A
import Q0LowOrdDraws3B
import Q0LowOrdDraws4A
import Q0LowOrdDraws4B
import Q0LowOrdDraws5A
import Q0LowOrdDraws5B
import Q0LowOrdDraws6A
import Q0LowOrdDraws6B
import Q0LowOrdDraws7A
import Q0LowOrdDraws7B
namespace EMC.U.Dispatch.Q0LowOrd
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
open EMC.U.Q0Low
theorem paid : All .q0low jobs := (join (join (join (join (join (join j0Good j1Good) (join j2Good j3Good)) (join (join j4Good j5Good) (join j6Good j7Good))) (join (join (join j8Good j9Good) (join j10Good j11Good)) (join (join j12Good j13Good) (join j14Good j15Good)))) (join (join (join (join j16Good j17Good) (join j18Good j19Good)) (join (join j20Good j21Good) (join j22Good j23Good))) (join (join (join j24Good j25Good) (join j26Good j27Good)) (join (join j28Good j29Good) (join j30Good j31Good))))) (join (join (join (join (join j32Good j33Good) (join j34Good j35Good)) (join (join j36Good j37Good) (join j38Good j39Good))) (join (join (join j40Good j41Good) (join j42Good j43Good)) (join (join j44Good j45Good) (join j46Good j47Good)))) (join (join (join (join j48Good j49Good) (join j50Good j51Good)) (join (join j52Good j53Good) (join j54Good j55Good))) (join (join (join j56Good j57Good) (join j58Good j59Good)) (join j60Good j61Good)))))
theorem checked : Proven .q0low cert deadlineS cert.deadline := proved paid
#print axioms checked
end EMC.U.Dispatch.Q0LowOrd
