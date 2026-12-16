import Strict
import Tree37_091
import Tree37_092
import Tree37_096
import Tree37_097
import Tree37_098
import Tree37_099

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2559 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,14,17,21,24,26,29],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,8,15,21,25,29,31] [2,4,7,13,19,24,28,30] [1,10,12,14,16,18,22,26] [3,6,9,11,17,20,23,27] (by decide +kernel)
    (branch2410 sh nf)
    (branch2442 sh nf)
    (branch2534 sh nf)
    (branch2558 sh nf)

theorem branch2577 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,13,14,18,21,30],[0,9,12,14,17,20,24,28],[0,9,13,17,20,23,28,31],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,7,11,13,14,18,21,30],[2,6,9,13,16,19,22,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[1,7,11,13,14,18,21,30],[0,9,12,14,17,20,24,28],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,7,11,13,14,18,21,30],[0,9,12,14,17,20,24,28],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[1,7,11,13,14,18,21,30],[0,9,12,14,17,20,24,28],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2578 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,14,17,20,24,28],[0,9,13,17,20,23,28,31],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,9,17,22,26,28,31] [3,6,8,10,16,24,27,29] [2,4,12,15,19,20,23,25] [1,7,11,13,14,18,21,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,9,17,22,26,28,31],[0,9,12,14,17,20,24,28],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,10,16,24,27,29],[0,9,12,14,17,20,24,28],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,12,15,19,20,23,25],[0,9,12,14,17,20,24,28],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch2577 sh nf)

theorem branch2579 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,8,11,19,23,27,30],[0,9,13,17,20,23,28,31],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,14,16,24,28,29] [1,4,9,19,21,23,26,30] [2,8,11,12,15,18,20,25] [3,5,6,10,17,22,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,11,12,15,18,20,25],[1,6,8,11,19,23,27,30],[0,9,13,17,20,23,28,31],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,6,10,17,22,27,31],[1,6,8,11,19,23,27,30],[0,9,13,17,20,23,28,31],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2580 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,12,16,22,24,28,30],[2,4,7,16,22,26,29,31],[0,9,13,17,20,23,28,31],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[0,5,12,16,22,24,28,30],[2,4,7,16,22,26,29,31],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,5,12,16,22,24,28,30],[2,4,7,16,22,26,29,31],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[0,5,12,16,22,24,28,30],[2,4,7,16,22,26,29,31],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[0,5,12,16,22,24,28,30],[2,4,7,16,22,26,29,31],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2581 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,7,10,17,23,27,31],[2,4,7,16,22,26,29,31],[0,9,13,17,20,23,28,31],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,6,7,10,17,23,27,31],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2582 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,16,22,26,29,31],[0,9,13,17,20,23,28,31],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,12,16,22,24,28,30] [3,6,7,10,17,23,27,31] [2,4,8,14,19,21,25,29] [1,9,11,13,15,18,20,26] (by decide +kernel)
    (branch2580 sh nf)
    (branch2581 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2583 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,10,13,15,18,21,25],[0,9,13,17,20,23,28,31],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,12,19,23,27,31] [0,7,11,14,17,20,26,29] [2,4,10,15,18,21,25,30] [1,6,9,13,16,22,24,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,14,17,20,26,29],[3,5,10,13,15,18,21,25],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2584 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,13,17,20,23,28,31],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,12,14,17,20,24,28] [1,6,8,11,19,23,27,30] [2,4,7,16,22,26,29,31] [3,5,10,13,15,18,21,25] (by decide +kernel)
    (branch2578 sh nf)
    (branch2579 sh nf)
    (branch2582 sh nf)
    (branch2583 sh nf)

theorem branch2585 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,15,18,20,23,25,29],[1,4,10,15,19,21,24,26],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,16,17,18,20,25,28] [1,4,9,13,19,23,27,30] [2,7,10,12,14,21,22,26] [3,6,8,11,15,24,29,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,16,17,18,20,25,28],[1,4,10,15,19,21,24,26],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,13,19,23,27,30],[0,10,15,18,20,23,25,29],[1,4,10,15,19,21,24,26],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,10,12,14,21,22,26],[0,10,15,18,20,23,25,29],[1,4,10,15,19,21,24,26],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2586 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,15,19,21,24,26],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,15,18,20,23,25,29] [1,4,9,11,14,26,28,31] [2,5,7,12,19,22,27,30] [3,6,8,13,16,17,21,24] (by decide +kernel)
    (branch2585 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2587 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,14,17,20,24,28,31],[3,6,8,11,14,18,25,29],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,6,8,11,14,18,25,29],[2,6,9,13,16,19,22,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,8,14,17,20,24,28,31],[3,6,8,11,14,18,25,29],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,8,14,17,20,24,28,31],[3,6,8,11,14,18,25,29],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,8,14,17,20,24,28,31],[3,6,8,11,14,18,25,29],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2588 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,11,14,18,25,29],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [4,6,9,11,13,16,21,25] [0,8,14,17,20,24,28,31] [1,3,12,15,18,22,27,30] [2,5,7,10,19,23,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[4,6,9,11,13,16,21,25],[3,6,8,11,14,18,25,29],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch2587 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2589 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,15,17,21,24,26,30],[2,5,7,12,16,22,27,30],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[0,10,15,17,21,24,26,30],[2,5,7,12,16,22,27,30],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2590 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,16,20,25,27,31],[2,5,7,12,16,22,27,30],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,15,22,24,25,28,31],[1,4,8,16,20,25,27,31],[2,5,7,12,16,22,27,30],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2591 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,12,16,22,27,30],[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,15,17,21,24,26,30] [3,5,6,12,14,19,22,29] [2,7,9,11,13,18,23,28] [1,4,8,16,20,25,27,31] (by decide +kernel)
    (branch2589 sh nf)
    (fun h => discard sh (shrink h [[3,5,6,12,14,19,22,29],[2,5,7,12,16,22,27,30],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,11,13,18,23,28],[2,5,7,12,16,22,27,30],[2,6,9,13,16,19,22,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch2590 sh nf)

theorem branch2592 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,13,16,19,22,27],[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,13,17,20,23,28,31] [1,4,10,15,19,21,24,26] [3,6,8,11,14,18,25,29] [2,5,7,12,16,22,27,30] (by decide +kernel)
    (branch2584 sh nf)
    (branch2586 sh nf)
    (branch2588 sh nf)
    (branch2591 sh nf)

theorem branch2610 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,10,12,15,19,24,28],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,14,17,21,24,26,29] [1,4,7,12,18,25,28,31] [2,6,9,13,16,19,22,27] [3,5,8,11,15,20,23,30] (by decide +kernel)
    (branch2559 sh nf)
    (branch2576 sh nf)
    (branch2592 sh nf)
    (branch2609 sh nf)

end Tree37
end EMC.General
