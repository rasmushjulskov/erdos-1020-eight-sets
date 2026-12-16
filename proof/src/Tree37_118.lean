import Strict
import Tree37_101
import Tree37_102
import Tree37_103
import Tree37_104
import Tree37_105
import Tree37_108
import Tree37_109
import Tree37_110
import Tree37_113
import Tree37_114
import Tree37_115
import Tree37_116
import Tree37_117

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2612 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,6,12,16,26,30,31],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,11,12,16,20,26,31] [0,6,8,13,18,21,27,30] [2,7,10,15,19,22,24,28] [1,4,9,14,17,23,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,5,11,12,16,20,26,31],[0,3,6,12,16,26,30,31],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,8,13,18,21,27,30],[0,3,6,12,16,26,30,31],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,10,15,19,22,24,28],[0,3,6,12,16,26,30,31],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,14,17,23,25,29],[0,3,6,12,16,26,30,31],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2613 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,5,18,22,25,28,31],[2,5,9,14,18,22,25,28],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[0,2,5,18,22,25,28,31],[2,5,9,14,18,22,25,28],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[0,2,5,18,22,25,28,31],[2,5,9,14,18,22,25,28],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,15,18,20,26,31],[0,2,5,18,22,25,28,31],[2,5,9,14,18,22,25,28],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[0,2,5,18,22,25,28,31],[2,5,9,14,18,22,25,28],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2614 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,14,18,22,25,28],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,2,5,18,22,25,28,31] [1,8,11,14,17,21,23,27] [3,6,9,13,15,19,26,30] [4,7,10,12,16,20,24,29] (by decide +kernel)
    (branch2613 sh nf)
    (fun h => discard sh (shrink h [[1,8,11,14,17,21,23,27],[2,5,9,14,18,22,25,28],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,13,15,19,26,30],[2,5,9,14,18,22,25,28],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[4,7,10,12,16,20,24,29],[2,5,9,14,18,22,25,28],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2615 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,9,12,15,21,24,28],[1,7,11,15,19,21,23,27],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[4,8,9,12,15,21,24,28],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[4,8,9,12,15,21,24,28],[1,7,11,15,19,21,23,27],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[4,8,9,12,15,21,24,28],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[4,8,9,12,15,21,24,28],[1,7,11,15,19,21,23,27],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2616 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,1,5,18,22,26,27,31],[1,7,11,15,19,21,23,27],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,11,12,16,23,26,31] [1,6,10,14,18,22,24,28] [3,7,9,15,17,20,27,30] [0,4,8,13,19,21,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,11,12,16,23,26,31],[0,1,5,18,22,26,27,31],[1,7,11,15,19,21,23,27],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,10,14,18,22,24,28],[0,1,5,18,22,26,27,31],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,7,9,15,17,20,27,30],[0,1,5,18,22,26,27,31],[1,7,11,15,19,21,23,27],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,8,13,19,21,25,29],[0,1,5,18,22,26,27,31],[1,7,11,15,19,21,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch2617 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,15,19,21,23,27],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [4,8,9,12,15,21,24,28] [2,6,11,14,17,19,23,30] [3,7,10,13,16,20,25,29] [0,1,5,18,22,26,27,31] (by decide +kernel)
    (branch2615 sh nf)
    (fun h => discard sh (shrink h [[2,6,11,14,17,19,23,30],[1,7,11,15,19,21,23,27],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,7,10,13,16,20,25,29],[1,7,11,15,19,21,23,27],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch2616 sh nf)

theorem branch2618 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,10,15,22,29,31],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,15,19,21,26,29] [3,6,8,12,16,22,25,30] [2,7,10,14,17,23,24,28] [1,4,9,13,18,20,27,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,11,15,19,21,26,29],[3,5,8,10,15,22,29,31],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,12,16,22,25,30],[3,5,8,10,15,22,29,31],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,10,14,17,23,24,28],[3,5,8,10,15,22,29,31],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,13,18,20,27,31],[3,5,8,10,15,22,29,31],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2619 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,12,14,18,20,25,28],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,11,17,18,21,24,25] [1,4,9,14,20,22,23,29] [2,7,10,13,15,19,26,30] [3,5,6,12,16,27,28,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,11,17,18,21,24,25],[1,6,12,14,18,20,25,28],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,14,20,22,23,29],[1,6,12,14,18,20,25,28],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,10,13,15,19,26,30],[1,6,12,14,18,20,25,28],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,6,12,16,27,28,31],[1,6,12,14,18,20,25,28],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2620 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,13,19,21,24,28],[0,7,13,17,19,21,23,26],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,8,13,19,21,24,28],[0,7,13,17,19,21,23,26],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[3,5,8,13,19,21,24,28],[0,7,13,17,19,21,23,26],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,5,8,13,19,21,24,28],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[3,5,8,13,19,21,24,28],[0,7,13,17,19,21,23,26],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2621 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,13,17,19,21,23,26],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,13,19,21,24,28] [2,7,10,12,16,23,25,30] [1,6,9,14,17,22,27,29] [0,4,11,15,18,20,26,31] (by decide +kernel)
    (branch2620 sh nf)
    (fun h => discard sh (shrink h [[2,7,10,12,16,23,25,30],[0,7,13,17,19,21,23,26],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,14,17,22,27,29],[0,7,13,17,19,21,23,26],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,11,15,18,20,26,31],[0,7,13,17,19,21,23,26],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2622 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,11,16,24,27,30],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,13,16,20,27,31] [3,5,8,14,19,21,26,28] [2,4,10,15,18,22,25,29] [1,6,9,12,17,23,24,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,13,16,20,27,31],[2,4,9,11,16,24,27,30],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,14,19,21,26,28],[2,4,9,11,16,24,27,30],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,10,15,18,22,25,29],[2,4,9,11,16,24,27,30],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,12,17,23,24,30],[2,4,9,11,16,24,27,30],[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2623 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,10,13,17,20,24,29],[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,10,15,22,29,31] [1,6,12,14,18,20,25,28] [0,7,13,17,19,21,23,26] [2,4,9,11,16,24,27,30] (by decide +kernel)
    (branch2618 sh nf)
    (branch2619 sh nf)
    (branch2621 sh nf)
    (branch2622 sh nf)

theorem branch2624 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,8,13,19,23,26,30],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,6,12,16,26,30,31] [2,5,9,14,18,22,25,28] [1,7,11,15,19,21,23,27] [4,8,10,13,17,20,24,29] (by decide +kernel)
    (branch2612 sh nf)
    (branch2614 sh nf)
    (branch2617 sh nf)
    (branch2623 sh nf)

theorem branch2743 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,12,17,23,27,31],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,12,15,17,19,23,27] [1,6,10,14,18,22,25,29] [3,5,8,11,16,21,26,31] [2,4,7,13,20,24,28,30] (by decide +kernel)
    (branch2653 sh nf)
    (branch2685 sh nf)
    (branch2702 sh nf)
    (branch2742 sh nf)

theorem branch2883 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,9,12,17,23,27,31] [0,5,11,14,18,21,24,28] [2,7,10,13,16,20,25,30] [1,4,8,15,19,22,26,29] (by decide +kernel)
    (branch2743 sh nf)
    (branch2762 sh nf)
    (branch2845 sh nf)
    (branch2882 sh nf)

theorem branch3010 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,7,14,22,25,29,31] [4,8,11,13,17,19,23,27] [2,6,10,12,16,20,26,30] [1,5,9,15,18,21,24,28] (by decide +kernel)
    (branch2907 sh nf)
    (branch2972 sh nf)
    (branch2992 sh nf)
    (branch3009 sh nf)

theorem branch3048 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,13,17,20,27,30],[0,2,6,12,21,26,30,31],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,5,9,13,17,20,27,30],[0,2,6,12,21,26,30,31],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,5,9,13,17,20,27,30],[0,2,6,12,21,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,5,9,13,17,20,27,30],[0,2,6,12,21,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,5,9,13,17,20,27,30],[0,2,6,12,21,26,30,31],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3049 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,15,19,23,25,28],[0,2,6,12,21,26,30,31],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,10,15,19,20,25,28] [3,4,8,12,18,21,26,31] [1,5,9,14,16,22,27,29] [0,7,11,13,17,23,24,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,6,10,15,19,20,25,28],[0,2,6,12,21,26,30,31],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3050 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,14,18,22,24,29],[0,2,6,12,21,26,30,31],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[3,7,11,14,18,22,24,29],[0,2,6,12,21,26,30,31],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3051 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,6,12,21,26,30,31],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,8,12,16,21,26,31] [0,5,9,13,17,20,27,30] [2,6,10,15,19,23,25,28] [3,7,11,14,18,22,24,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,8,12,16,21,26,31],[0,2,6,12,21,26,30,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (branch3048 sh nf)
    (branch3049 sh nf)
    (branch3050 sh nf)

theorem branch3052 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,9,10,13,16,18,22,26],[1,5,9,14,18,22,25,29],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,6,13,18,25,26,28] [0,2,7,19,21,29,30,31] [5,8,10,12,15,16,22,24] [1,9,11,14,17,20,23,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[5,8,10,12,15,16,22,24],[1,5,9,14,18,22,25,29],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3053 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,12,15,17,19,23,27],[1,5,9,14,18,22,25,29],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,5,17,23,27,29,30] [2,8,10,14,16,19,21,28] [6,9,11,12,13,15,20,26] [1,3,7,18,22,24,25,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3054 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,6,14,21,24,29,30],[1,5,9,14,18,22,25,29],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,6,7,12,19,22,26,29] [0,4,8,11,21,27,30,31] [3,10,13,14,17,20,24,28] [2,5,9,15,16,18,23,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,9,15,16,18,23,25],[1,3,6,14,21,24,29,30],[1,5,9,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3055 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,9,14,18,22,25,29],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [5,9,10,13,16,18,22,26] [2,8,12,15,17,19,23,27] [0,4,7,11,20,25,28,31] [1,3,6,14,21,24,29,30] (by decide +kernel)
    (branch3052 sh nf)
    (branch3053 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch3054 sh nf)

theorem branch3056 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,7,10,15,17,20,24,28] [4,8,11,13,16,19,23,27] [0,2,6,12,21,26,30,31] [1,5,9,14,18,22,25,29] (by decide +kernel)
    (branch3028 sh nf)
    (branch3047 sh nf)
    (branch3051 sh nf)
    (branch3055 sh nf)

theorem branch3057 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,8,13,19,23,26,30] [3,7,11,15,17,20,24,28] [1,6,10,14,18,22,25,29] [2,5,9,12,16,21,27,31] (by decide +kernel)
    (branch2624 sh nf)
    (branch2883 sh nf)
    (branch3010 sh nf)
    (branch3056 sh nf)

end Tree37
end EMC.General
