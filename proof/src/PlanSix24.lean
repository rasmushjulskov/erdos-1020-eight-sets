import Plans
namespace EMC.U.Projection.Concrete
open Pricing
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
def sixP24 : List (Frame 25) := [
  ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,15,16,17,18,23,24,27,28,29,30,31,32],[⟨[(22, 14),(24, 22),(18, 21)],26,false⟩,⟨[(23, 13),(12, 20),(11, 19)],25,false⟩],116075905175811⟩]
theorem sixP24OK : sixP24.all sixTest = true := by decide +kernel
end EMC.U.Projection.Concrete
