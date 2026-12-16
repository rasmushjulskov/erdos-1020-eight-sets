import Q1LowFixed
import Q1LowFixedDraws0A
import Q1LowFixedDraws0B
import Q1LowFixedDraws1A
import Q1LowFixedDraws1B
import Q1LowFixedDraws2A
namespace EMC.U.Dispatch.Q1LowFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
open EMC.U.Q1Low
theorem paid : All .q1 jobs := (join (join (join (join (join j0Good j1Good) (join j2Good j3Good)) (join (join j4Good j5Good) (join j6Good j7Good))) (join (join (join j8Good j9Good) (join j10Good j11Good)) (join (join j12Good j13Good) (join j14Good j15Good)))) (join (join j16Good j17Good) (join j18Good j19Good)))
theorem checked : Proven .q1 cert fixedS cert.fixed := proved paid
#print axioms checked
end EMC.U.Dispatch.Q1LowFixed
