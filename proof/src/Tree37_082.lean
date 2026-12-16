import Strict
import Tree37_081

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2103 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,11,15,18,20,23,27],[1,4,7,13,18,23,27,30],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,13,18,22,25,30] [2,7,9,14,17,20,26,31] [1,6,11,15,16,23,24,29] [3,4,8,12,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,13,18,22,25,30],[2,8,11,15,18,20,23,27],[1,4,7,13,18,23,27,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,14,17,20,26,31],[2,8,11,15,18,20,23,27],[1,4,7,13,18,23,27,30],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2104 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,10,12,17,21,25,28],[1,4,7,13,18,23,27,30],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[4,6,10,12,17,21,25,28],[1,4,7,13,18,23,27,30],[0,6,12,15,19,22,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[4,6,10,12,17,21,25,28],[1,4,7,13,18,23,27,30],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2105 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,13,18,23,27,30],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,1,7,13,22,24,29,31] [2,8,11,15,18,20,23,27] [3,5,9,14,16,19,26,30] [4,6,10,12,17,21,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,1,7,13,22,24,29,31],[1,4,7,13,18,23,27,30],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch2103 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2104 sh nf)

theorem branch2106 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,13,16,22,25,29],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,7,10,15,17,20,24,28] [0,4,9,14,19,22,27,31] [2,6,8,12,18,23,26,29] [1,5,11,13,16,21,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,7,10,15,17,20,24,28],[2,6,10,13,16,22,25,29],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,9,14,19,22,27,31],[2,6,10,13,16,22,25,29],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,12,18,23,26,29],[2,6,10,13,16,22,25,29],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,13,16,21,25,30],[2,6,10,13,16,22,25,29],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2107 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,14,16,20,27,31],[3,8,11,15,17,20,23,26],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,7,11,14,16,20,27,31],[3,8,11,15,17,20,23,26],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,7,11,14,16,20,27,31],[3,8,11,15,17,20,23,26],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,8,11,15,17,20,23,26],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,7,11,14,16,20,27,31],[3,8,11,15,17,20,23,26],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2108 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,8,11,15,17,20,23,26],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,14,16,20,27,31] [1,6,10,13,17,22,25,30] [2,4,8,15,18,21,26,28] [3,5,9,12,19,23,24,29] (by decide +kernel)
    (branch2107 sh nf)
    (fun h => discard sh (shrink h [[1,6,10,13,17,22,25,30],[3,8,11,15,17,20,23,26],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,8,15,18,21,26,28],[3,8,11,15,17,20,23,26],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,9,12,19,23,24,29],[3,8,11,15,17,20,23,26],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2109 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,14,19,21,27,30],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,7,9,14,17,21,26,29] [0,4,11,13,18,23,24,31] [2,6,8,12,19,22,27,28] [3,5,10,15,16,20,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,7,9,14,17,21,26,29],[1,4,7,14,19,21,27,30],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,11,13,18,23,24,31],[1,4,7,14,19,21,27,30],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,12,19,22,27,28],[1,4,7,14,19,21,27,30],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,10,15,16,20,25,30],[1,4,7,14,19,21,27,30],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2110 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,11,13,15,18,26,31],[0,5,9,12,18,24,28,31],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[5,7,11,13,15,18,26,31],[0,5,9,12,18,24,28,31],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[5,7,11,13,15,18,26,31],[0,5,9,12,18,24,28,31],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,5,9,12,18,24,28,31],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[5,7,11,13,15,18,26,31],[0,5,9,12,18,24,28,31],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2111 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,12,18,24,28,31],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [5,7,11,13,15,18,26,31] [1,3,8,10,22,23,24,30] [2,4,6,16,19,21,27,29] [0,9,12,14,17,20,25,28] (by decide +kernel)
    (branch2110 sh nf)
    (fun h => discard sh (shrink h [[1,3,8,10,22,23,24,30],[0,5,9,12,18,24,28,31],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,6,16,19,21,27,29],[0,5,9,12,18,24,28,31],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,9,12,14,17,20,25,28],[0,5,9,12,18,24,28,31],[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2112 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,8,15,21,24,28,31],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,10,13,16,22,25,29] [3,8,11,15,17,20,23,26] [1,4,7,14,19,21,27,30] [0,5,9,12,18,24,28,31] (by decide +kernel)
    (branch2106 sh nf)
    (branch2108 sh nf)
    (branch2109 sh nf)
    (branch2111 sh nf)

theorem branch2113 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,13,15,17,18,22,25],[3,6,7,12,15,23,28,30],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,6,13,15,17,18,22,25],[3,6,7,12,15,23,28,30],[3,6,10,12,17,20,25,29],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,6,13,15,17,18,22,25],[3,6,7,12,15,23,28,30],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2114 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,7,12,15,23,28,30],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,8,12,20,24,28,31] [1,4,7,11,21,26,29,30] [2,9,10,14,16,19,23,27] [3,6,13,15,17,18,22,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2113 sh nf)

theorem branch2115 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,10,13,20,25,29,31],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,6,18,21,25,26,27] [1,8,9,12,14,19,30,31] [2,10,13,15,16,17,22,23] [3,5,7,11,20,24,28,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,6,18,21,25,26,27],[0,2,10,13,20,25,29,31],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2116 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,10,15,18,21,24,27],[5,8,11,14,16,18,22,26],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,11,12,16,20,27,30] [0,5,10,14,18,21,24,31] [3,6,9,13,19,23,25,28] [2,7,8,15,17,22,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,11,12,16,20,27,30],[2,4,10,15,18,21,24,27],[5,8,11,14,16,18,22,26],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,10,14,18,21,24,31],[2,4,10,15,18,21,24,27],[5,8,11,14,16,18,22,26],[3,6,10,12,17,20,25,29],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2117 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,12,19,23,26,30],[5,8,11,14,16,18,22,26],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,13,18,23,27,29] [3,5,8,15,16,20,24,31] [2,4,11,14,17,22,26,28] [1,7,9,12,19,21,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2118 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,13,17,22,28,31],[5,8,11,14,16,18,22,26],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,13,16,20,27,31] [3,5,8,14,19,21,26,28] [2,4,10,15,18,22,25,29] [1,6,9,12,17,23,24,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2119 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,14,16,20,25,29],[5,8,11,14,16,18,22,26],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[0,7,11,14,16,20,25,29],[5,8,11,14,16,18,22,26],[3,6,10,12,17,20,25,29],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2120 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,11,14,16,18,22,26],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,24,27] [3,5,8,12,19,23,26,30] [1,6,9,13,17,22,28,31] [0,7,11,14,16,20,25,29] (by decide +kernel)
    (branch2116 sh nf)
    (branch2117 sh nf)
    (branch2118 sh nf)
    (branch2119 sh nf)

theorem branch2121 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,6,17,21,24,27,30],[1,4,9,17,19,21,24,27],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,4,6,17,21,24,27,30],[1,4,9,17,19,21,24,27],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,4,6,17,21,24,27,30],[1,4,9,17,19,21,24,27],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2122 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,9,17,19,21,24,27],[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,6,17,21,24,27,30] [1,8,9,13,15,20,26,31] [2,10,12,14,16,18,22,25] [3,5,7,11,19,23,28,29] (by decide +kernel)
    (branch2121 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2123 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,10,12,17,20,25,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,7,12,15,23,28,30] [0,2,10,13,20,25,29,31] [5,8,11,14,16,18,22,26] [1,4,9,17,19,21,24,27] (by decide +kernel)
    (branch2114 sh nf)
    (branch2115 sh nf)
    (branch2120 sh nf)
    (branch2122 sh nf)

theorem branch2151 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,7,13,18,23,27,30] [0,2,8,15,21,24,28,31] [3,6,10,12,17,20,25,29] [5,9,11,14,16,19,22,26] (by decide +kernel)
    (branch2105 sh nf)
    (branch2112 sh nf)
    (branch2123 sh nf)
    (branch2150 sh nf)

end Tree37
end EMC.General
