import Q1HighFixed
import Q1HighFixedDraws0A
import Q1HighFixedDraws0B
import Q1HighFixedDraws1A
import Q1HighFixedDraws1B
import Q1HighFixedDraws2A
namespace EMC.U.Dispatch.Q1HighFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
open EMC.U.Q1High
theorem paid : All .q1 jobs := (join (join (join (join (join j0Good j1Good) (join j2Good j3Good)) (join (join j4Good j5Good) (join j6Good j7Good))) (join (join (join j8Good j9Good) (join j10Good j11Good)) (join (join j12Good j13Good) (join j14Good j15Good)))) (join (join j16Good j17Good) (join j18Good j19Good)))
theorem checked : Proven .q1 cert fixedS cert.fixed := proved paid
#print axioms checked
end EMC.U.Dispatch.Q1HighFixed
