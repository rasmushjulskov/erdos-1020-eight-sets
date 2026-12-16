import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2560 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,13,17,19,22,24,26],[0,6,10,14,19,24,28,31],[0,4,12,18,22,26,29,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,7,13,17,19,22,24,26],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,7,13,17,19,22,24,26],[0,6,10,14,19,24,28,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,7,13,17,19,22,24,26],[0,6,10,14,19,24,28,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2561 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,12,15,23,28,31],[0,6,10,14,19,24,28,31],[0,4,12,18,22,26,29,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,4,10,12,15,23,28,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,6,10,14,19,24,28,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2562 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,10,14,19,24,28,31],[0,4,12,18,22,26,29,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,14,18,20,25,30] [0,7,13,17,19,22,24,26] [3,6,9,11,16,21,27,29] [1,4,10,12,15,23,28,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch2560 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2561 sh nf)

theorem branch2563 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,11,16,20,26,30],[0,4,12,18,22,26,29,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,14,18,22,24,29] [1,6,9,12,16,21,26,30] [3,5,8,13,17,20,25,28] [0,7,11,15,19,23,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2564 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,12,15,17,21,23,27],[0,4,12,18,22,26,29,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,10,12,19,20,25,30] [3,5,9,14,15,22,24,28] [0,7,11,16,18,23,27,31] [2,6,8,13,17,21,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,10,12,19,20,25,30],[1,7,12,15,17,21,23,27],[0,4,12,18,22,26,29,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2565 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,13,18,22,25,29],[0,4,12,18,22,26,29,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,11,17,21,24,26,27] [1,7,10,12,14,20,28,30] [2,4,9,16,18,22,23,25] [3,5,6,13,15,19,29,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2566 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,12,18,22,26,29,31],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,14,19,24,28,31] [3,5,9,11,16,20,26,30] [1,7,12,15,17,21,23,27] [2,4,8,13,18,22,25,29] (by decide +kernel)
    (branch2562 sh nf)
    (branch2563 sh nf)
    (branch2564 sh nf)
    (branch2565 sh nf)

theorem branch2567 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,13,19,23,25,28,30],[1,7,11,14,17,19,23,27],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,10,12,19,20,25,30] [3,5,9,14,16,22,24,28] [0,7,11,15,18,23,27,31] [2,6,8,13,17,21,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,10,12,19,20,25,30],[0,7,13,19,23,25,28,30],[1,7,11,14,17,19,23,27],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,15,18,23,27,31],[1,7,11,14,17,19,23,27],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2568 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,12,16,21,24,29],[1,7,11,14,17,19,23,27],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,8,10,14,16,19,29] [0,9,13,17,24,26,28,30] [2,3,11,15,18,25,27,31] [4,6,7,12,20,21,22,23] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,5,8,10,14,16,19,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,9,13,17,24,26,28,30],[3,5,8,12,16,21,24,29],[1,7,11,14,17,19,23,27],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2569 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,14,17,19,23,27],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,19,23,25,28,30] [1,4,10,15,17,20,22,26] [2,6,9,11,14,18,27,31] [3,5,8,12,16,21,24,29] (by decide +kernel)
    (branch2567 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2568 sh nf)

theorem branch2570 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,12,19,23,27,30,31],[3,6,8,10,15,20,25,30],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,6,13,18,25,26,28] [0,3,7,19,21,29,30,31] [5,8,10,12,15,16,22,24] [1,9,11,14,17,20,23,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[5,8,10,12,15,16,22,24],[0,5,12,19,23,27,30,31],[3,6,8,10,15,20,25,30],[1,4,7,12,18,25,28,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2571 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,10,15,17,20,22,25],[3,6,8,10,15,20,25,30],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,14,16,17,25,27],[2,7,10,15,17,20,22,25],[3,6,8,10,15,20,25,30],[1,4,7,12,18,25,28,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[1,4,7,12,18,25,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2572 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,10,15,20,25,30],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,12,19,23,27,30,31] [1,4,8,9,14,24,28,29] [2,7,10,15,17,20,22,25] [3,6,11,13,16,18,21,26] (by decide +kernel)
    (branch2570 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2571 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch2573 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,17,21,27,29,30],[2,5,9,13,16,21,24,28],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,10,17,22,25,27,29] [1,5,12,15,19,21,24,26] [2,6,9,13,16,18,20,31] [3,4,7,11,14,23,28,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,10,17,22,25,27,29],[2,5,9,13,16,21,24,28],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,9,13,16,18,20,31],[0,9,12,17,21,27,29,30],[2,5,9,13,16,21,24,28],[1,4,7,12,18,25,28,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2574 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,10,14,20,23,25,28],[2,5,9,13,16,21,24,28],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,15,22,24,25,28,31],[1,3,10,14,20,23,25,28],[2,5,9,13,16,21,24,28],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[1,3,10,14,20,23,25,28],[2,5,9,13,16,21,24,28],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,16,18,19,21,23],[1,3,10,14,20,23,25,28],[2,5,9,13,16,21,24,28],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[1,3,10,14,20,23,25,28],[2,5,9,13,16,21,24,28],[1,4,7,12,18,25,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2575 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,13,16,21,24,28],[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,12,17,21,27,29,30] [4,6,7,11,16,18,24,26] [1,3,10,14,20,23,25,28] [2,5,8,13,15,19,22,31] (by decide +kernel)
    (branch2573 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2574 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch2576 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,12,18,25,28,31],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,12,18,22,26,29,31] [1,7,11,14,17,19,23,27] [3,6,8,10,15,20,25,30] [2,5,9,13,16,21,24,28] (by decide +kernel)
    (branch2566 sh nf)
    (branch2569 sh nf)
    (branch2572 sh nf)
    (branch2575 sh nf)

end Tree37
end EMC.General
