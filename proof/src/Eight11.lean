import Eight10

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch495 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F) (fe : F [3,4,5,6,7,8,9,10] = true)
    (h : Exclusions 8 F []) : size 8 F < B 38 8 :=
  strict_node nf h [1,6,10,14,18,22,26,30] [3,5,9,12,16,20,24,28] [0,7,11,15,19,21,25,29] [2,4,8,13,17,23,27,31] (by decide +kernel)
    (branch195 sh nf)
    (branch300 sh nf fe)
    (branch410 sh nf)
    (branch494 sh nf)

end EightTree
end EMC.General
