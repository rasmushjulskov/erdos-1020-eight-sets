import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2124 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,11,13,16,19,25,29],[3,6,11,13,16,21,23,27],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,8,11,13,16,19,25,29],[3,6,11,13,16,21,23,27],[3,6,9,12,18,22,26,29],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,6,11,13,16,21,23,27],[3,6,9,12,18,22,26,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2125 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,14,21,22,26,30],[3,6,11,13,16,21,23,27],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[3,4,7,14,21,22,26,30],[3,6,11,13,16,21,23,27],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,12,17,22,24,30],[3,4,7,14,21,22,26,30],[3,6,11,13,16,21,23,27],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2126 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,11,13,16,21,23,27],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,8,11,13,16,19,25,29] [2,5,9,15,18,20,24,27] [3,4,7,14,21,22,26,30] [0,6,10,12,17,23,28,31] (by decide +kernel)
    (branch2124 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2125 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch2127 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,10,14,17,22,28,31],[2,7,10,14,17,20,22,29],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,7,10,14,17,20,22,29],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,5,10,14,17,22,28,31],[2,7,10,14,17,20,22,29],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,5,10,14,17,22,28,31],[2,7,10,14,17,20,22,29],[3,6,9,12,18,22,26,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2128 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,7,12,18,21,25,30],[2,7,10,14,17,20,22,29],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,6,7,12,18,21,25,30],[2,7,10,14,17,20,22,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[3,6,7,12,18,21,25,30],[2,7,10,14,17,20,22,29],[3,6,9,12,18,22,26,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[3,6,7,12,18,21,25,30],[2,7,10,14,17,20,22,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2129 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,11,13,16,20,24,26],[2,7,10,14,17,20,22,29],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,9,11,13,16,20,24,26],[2,7,10,14,17,20,22,29],[3,6,9,12,18,22,26,29],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,9,11,13,16,20,24,26],[2,7,10,14,17,20,22,29],[3,6,9,12,18,22,26,29],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2130 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,10,14,17,20,22,29],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,28,31] [3,6,7,12,18,21,25,30] [2,4,8,15,19,23,27,29] [1,9,11,13,16,20,24,26] (by decide +kernel)
    (branch2127 sh nf)
    (branch2128 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2129 sh nf)

theorem branch2131 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,10,15,17,20,24,30],[1,4,8,15,19,24,26,30],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[2,7,10,15,17,20,24,30],[1,4,8,15,19,24,26,30],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[1,4,8,15,19,24,26,30],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2132 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,14,19,23,27,29],[1,4,8,15,19,24,26,30],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[0,5,9,14,19,23,27,29],[1,4,8,15,19,24,26,30],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[0,5,9,14,19,23,27,29],[1,4,8,15,19,24,26,30],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2133 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,15,19,24,26,30],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,10,15,17,20,24,30] [0,5,9,14,19,23,27,29] [3,6,8,12,16,22,25,31] [1,4,11,13,18,21,26,28] (by decide +kernel)
    (branch2131 sh nf)
    (branch2132 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2134 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,12,18,25,28,31],[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,8,15,17,22,27,29] [0,4,9,14,21,23,26,30] [2,7,10,12,18,20,24,28] [3,6,11,13,16,19,25,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2135 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,12,18,22,26,29],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,11,13,16,21,23,27] [2,7,10,14,17,20,22,29] [1,4,8,15,19,24,26,30] [0,5,9,12,18,25,28,31] (by decide +kernel)
    (branch2126 sh nf)
    (branch2130 sh nf)
    (branch2133 sh nf)
    (branch2134 sh nf)

theorem branch2136 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,10,13,17,21,25,30],[2,7,11,13,16,20,24,28],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,8,14,19,20,25,29] [0,4,11,15,18,22,27,30] [1,7,9,13,16,23,26,28] [3,5,10,12,17,21,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2137 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,14,19,22,26,29],[2,7,11,13,16,20,24,28],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,7,12,20,22,27,31] [1,6,9,13,17,23,26,30] [0,8,11,14,16,19,24,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2138 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,11,15,24,28,31],[2,7,11,13,16,20,24,28],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2139 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,16,18,20,23,27],[2,7,11,13,16,20,24,28],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,9,12,18,21,26,31] [1,7,10,13,17,20,24,28] [0,5,11,14,16,22,27,30] [2,6,8,15,19,23,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,4,9,12,18,21,26,31],[1,4,12,16,18,20,23,27],[2,7,11,13,16,20,24,28],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2140 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,11,13,16,20,24,28],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,10,13,17,21,25,30] [2,5,8,14,19,22,26,29] [3,6,9,11,15,24,28,31] [1,4,12,16,18,20,23,27] (by decide +kernel)
    (branch2136 sh nf)
    (branch2137 sh nf)
    (branch2138 sh nf)
    (branch2139 sh nf)

theorem branch2141 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,12,17,22,26,31],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,12,18,21,24,29],[3,6,9,12,17,22,26,31],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[3,6,9,12,17,22,26,31],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2142 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,11,16,20,24,27,30],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[0,2,11,16,20,24,27,30],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[0,2,11,16,20,24,27,30],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[0,2,11,16,20,24,27,30],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2143 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,10,13,15,19,23,28],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[4,7,10,13,15,19,23,28],[0,5,10,14,17,21,25,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[4,7,10,13,15,19,23,28],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,15,18,20,26,31],[4,7,10,13,15,19,23,28],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[4,7,10,13,15,19,23,28],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2144 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,9,12,17,22,26,31] [0,2,11,16,20,24,27,30] [4,7,10,13,15,19,23,28] [1,5,8,14,18,21,25,29] (by decide +kernel)
    (branch2141 sh nf)
    (branch2142 sh nf)
    (branch2143 sh nf)
    (fun h => discard sh (shrink h [[1,5,8,14,18,21,25,29],[0,5,10,14,17,21,25,31],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2145 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,12,19,24,28,31],[1,4,8,15,19,23,27,30],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,7,8,12,18,21,25,28] [1,6,9,13,16,23,27,30] [0,4,11,15,19,22,24,29] [2,5,10,14,17,20,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2146 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,11,15,18,21,25,29],[1,4,8,15,19,23,27,30],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,10,14,19,20,24,28] [0,7,9,15,16,21,25,29] [3,4,8,13,18,23,27,31] [2,6,11,12,17,22,26,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2147 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,13,16,22,26,30],[1,4,8,15,19,23,27,30],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,9,12,18,26,28,31] [1,4,8,11,21,24,29,30] [3,7,10,13,17,19,25,27] [2,5,14,15,16,20,22,23] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2148 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,10,14,17,20,23,27],[1,4,8,15,19,23,27,30],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,14,16,21,26,29] [0,4,10,15,19,20,24,28] [2,6,9,13,17,23,27,31] [1,7,11,12,18,22,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,5,8,14,16,21,26,29],[1,8,10,14,17,20,23,27],[1,4,8,15,19,23,27,30],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,10,15,19,20,24,28],[1,8,10,14,17,20,23,27],[1,4,8,15,19,23,27,30],[5,9,11,14,16,19,22,26],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2149 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,15,19,23,27,30],[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,7,12,19,24,28,31] [0,4,11,15,18,21,25,29] [3,6,9,13,16,22,26,30] [1,8,10,14,17,20,23,27] (by decide +kernel)
    (branch2145 sh nf)
    (branch2146 sh nf)
    (branch2147 sh nf)
    (branch2148 sh nf)

theorem branch2150 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,9,11,14,16,19,22,26],[0,6,12,15,19,22,24,28],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,9,12,18,22,26,29] [2,7,11,13,16,20,24,28] [0,5,10,14,17,21,25,31] [1,4,8,15,19,23,27,30] (by decide +kernel)
    (branch2135 sh nf)
    (branch2140 sh nf)
    (branch2144 sh nf)
    (branch2149 sh nf)

end Tree37
end EMC.General
