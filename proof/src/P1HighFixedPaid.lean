import P1HighFixed
import P1HighFixedDraws0A
import P1HighFixedDraws0B
import P1HighFixedDraws1A
import P1HighFixedDraws1B
import P1HighFixedDraws2A
namespace EMC.U.Dispatch.P1HighFixed
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
open EMC.U.P1High
theorem paid : All .p1 jobs := (join (join (join (join (join j0Good j1Good) (join j2Good j3Good)) (join (join j4Good j5Good) (join j6Good j7Good))) (join (join (join j8Good j9Good) (join j10Good j11Good)) (join (join j12Good j13Good) (join j14Good j15Good)))) (join j16Good j17Good))
theorem checked : Proven .p1 cert fixedS cert.fixed := proved paid
#print axioms checked
end EMC.U.Dispatch.P1HighFixed
