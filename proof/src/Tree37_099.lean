import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2593 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,14,22,25,30,31],[0,8,13,17,21,26,30,31],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[2,4,7,14,22,25,30,31],[0,8,13,17,21,26,30,31],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[0,8,13,17,21,26,30,31],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2594 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,17,21,26,30,31],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,13,15,16,20,24,29] [1,6,8,11,19,23,27,28] [2,4,7,14,22,25,30,31] [3,5,9,12,17,18,21,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2593 sh nf)
    (fun h => discard sh (shrink h [[3,5,9,12,17,18,21,26],[0,8,13,17,21,26,30,31],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2595 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,11,15,20,22,24,28],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[1,4,11,15,20,22,24,28],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2596 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,12,14,18,25,29],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,13,16,20,21,24,29] [1,5,10,12,14,17,27,31] [2,6,7,8,18,22,28,30] [3,4,11,15,19,23,25,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,13,16,20,21,24,29],[2,6,9,12,14,18,25,29],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,12,14,17,27,31],[2,6,9,12,14,18,25,29],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,7,8,18,22,28,30],[2,6,9,12,14,18,25,29],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2597 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,10,16,19,23,27],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[3,5,7,10,16,19,23,27],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[3,5,7,10,16,19,23,27],[5,8,10,12,14,16,19,23],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,5,7,10,16,19,23,27],[5,8,10,12,14,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[3,5,7,10,16,19,23,27],[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2598 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,14,16,19,23],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,13,17,21,26,30,31] [1,4,11,15,20,22,24,28] [2,6,9,12,14,18,25,29] [3,5,7,10,16,19,23,27] (by decide +kernel)
    (branch2594 sh nf)
    (branch2595 sh nf)
    (branch2596 sh nf)
    (branch2597 sh nf)

theorem branch2599 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,13,19,25,28,30],[0,6,11,17,21,25,28,30],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,12,17,20,27,30] [1,5,9,15,19,21,24,31] [3,4,8,14,18,22,26,28] [2,7,11,13,16,23,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,12,17,20,27,30],[2,4,7,13,19,25,28,30],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2600 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,9,18,22,27,29,31],[0,6,11,17,21,25,28,30],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,3,9,18,22,27,29,31],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[0,3,9,18,22,27,29,31],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2601 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,14,16,21,24],[0,6,11,17,21,25,28,30],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[5,8,10,12,14,16,21,24],[0,6,11,17,21,25,28,30],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[5,8,10,12,14,16,21,24],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2602 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,11,17,21,25,28,30],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,7,13,19,25,28,30] [0,3,9,18,22,27,29,31] [5,8,10,12,14,16,21,24] [1,6,11,15,17,20,23,26] (by decide +kernel)
    (branch2599 sh nf)
    (branch2600 sh nf)
    (branch2601 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch2603 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,6,10,12,15,18,20,24],[1,3,7,15,20,26,29,31],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[5,6,10,12,15,18,20,24],[1,3,7,15,20,26,29,31],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[5,6,10,12,15,18,20,24],[1,3,7,15,20,26,29,31],[3,5,8,11,15,20,23,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[5,6,10,12,15,18,20,24],[1,3,7,15,20,26,29,31],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2604 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,19,22,26,27,31],[1,3,7,15,20,26,29,31],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,14,23,28,30,31] [1,9,12,13,16,22,24,26] [2,7,8,10,15,17,25,27] [3,4,6,18,19,20,21,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,10,15,17,25,27],[0,8,11,19,22,26,27,31],[1,3,7,15,20,26,29,31],[3,5,8,11,15,20,23,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2605 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,7,15,20,26,29,31],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [5,6,10,12,15,18,20,24] [0,8,11,19,22,26,27,31] [1,4,7,13,17,23,28,30] [2,3,9,14,16,21,25,29] (by decide +kernel)
    (branch2603 sh nf)
    (branch2604 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2606 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,17,22,27,29,30],[2,4,9,13,18,22,24,27],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,14,23,28,30,31] [1,9,12,13,16,22,24,26] [2,7,8,10,15,17,25,27] [3,4,6,18,19,20,21,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,11,14,23,28,30,31],[2,4,9,13,18,22,24,27],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,10,15,17,25,27],[2,4,9,13,18,22,24,27],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2607 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,11,16,20,23,25,28],[2,4,9,13,18,22,24,27],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,16,18,19,21,23],[1,3,11,16,20,23,25,28],[2,4,9,13,18,22,24,27],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[1,3,11,16,20,23,25,28],[2,4,9,13,18,22,24,27],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch2608 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,13,18,22,24,27],[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,12,17,22,27,29,30] [4,6,7,10,14,18,24,26] [1,3,11,16,20,23,25,28] [2,5,8,13,15,19,21,31] (by decide +kernel)
    (branch2606 sh nf)
    (fun h => discard sh (shrink h [[4,6,7,10,14,18,24,26],[2,4,9,13,18,22,24,27],[3,5,8,11,15,20,23,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch2607 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch2609 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,11,15,20,23,30],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [5,8,10,12,14,16,19,23] [0,6,11,17,21,25,28,30] [1,3,7,15,20,26,29,31] [2,4,9,13,18,22,24,27] (by decide +kernel)
    (branch2598 sh nf)
    (branch2602 sh nf)
    (branch2605 sh nf)
    (branch2608 sh nf)

end Tree37
end EMC.General
