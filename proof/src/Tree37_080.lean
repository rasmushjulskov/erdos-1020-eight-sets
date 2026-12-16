import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2077 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,13,17,21,23,29],[1,3,6,10,16,26,30,31],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[3,7,10,13,17,21,23,29],[1,3,6,10,16,26,30,31],[2,5,8,13,16,21,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[1,3,6,10,16,26,30,31],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2078 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,12,20,24,28,31],[1,3,6,10,16,26,30,31],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,10,15,17,21,25,28] [1,6,8,13,16,20,24,30] [0,4,9,12,18,23,27,31] [3,5,11,14,19,22,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,7,10,15,17,21,25,28],[0,5,9,12,20,24,28,31],[1,3,6,10,16,26,30,31],[2,5,8,13,16,21,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,8,13,16,20,24,30],[0,5,9,12,20,24,28,31],[1,3,6,10,16,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,9,12,18,23,27,31],[1,3,6,10,16,26,30,31],[2,5,8,13,16,21,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2079 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,11,15,18,22,25,27],[1,3,6,10,16,26,30,31],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,3,9,15,18,22,28,29] [1,4,6,13,16,21,25,26] [0,12,14,17,20,23,24,27] [5,7,8,10,11,19,30,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,6,13,16,21,25,26],[1,3,6,10,16,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2080 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,6,10,16,26,30,31],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,8,14,16,19,26,30] [3,7,10,13,17,21,23,29] [0,5,9,12,20,24,28,31] [2,6,11,15,18,22,25,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,8,14,16,19,26,30],[1,3,6,10,16,26,30,31],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (branch2077 sh nf)
    (branch2078 sh nf)
    (branch2079 sh nf)

theorem branch2081 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,13,20,24,28,30],[2,7,9,12,18,21,24,28],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,10,12,20,23,25,28] [0,3,5,11,26,29,30,31] [2,9,13,15,17,19,24,27] [6,7,8,14,16,18,21,22] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,10,12,20,23,25,28],[0,5,9,13,20,24,28,30],[2,7,9,12,18,21,24,28],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[6,7,8,14,16,18,21,22],[0,5,9,13,20,24,28,30],[2,7,9,12,18,21,24,28],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2082 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,7,11,21,25,29,31],[2,7,9,12,18,21,24,28],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,2,4,20,21,22,26,31] [3,6,10,14,15,16,23,28] [5,8,12,13,17,18,19,29] [0,7,9,11,24,25,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,10,14,15,16,23,28],[1,3,7,11,21,25,29,31],[2,7,9,12,18,21,24,28],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2083 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,12,15,17,19,23,26],[2,7,9,12,18,21,24,28],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,9,16,20,24,27,29] [1,4,13,14,15,21,25,30] [2,6,10,12,17,18,22,31] [3,5,7,11,19,23,26,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2084 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,10,14,16,18,22,27],[2,7,9,12,18,21,24,28],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,9,16,20,24,27,29] [1,4,13,14,15,21,25,30] [2,6,10,12,17,18,22,31] [3,5,7,11,19,23,26,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2085 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,9,12,18,21,24,28],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,9,13,20,24,28,30] [1,3,7,11,21,25,29,31] [2,6,12,15,17,19,23,26] [4,8,10,14,16,18,22,27] (by decide +kernel)
    (branch2081 sh nf)
    (branch2082 sh nf)
    (branch2083 sh nf)
    (branch2084 sh nf)

theorem branch2086 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,9,11,14,16,18,21,26],[0,5,13,15,19,22,25,29],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,10,13,16,23,26,29] [3,6,11,14,17,20,24,28] [2,4,8,15,18,21,25,30] [1,5,9,12,19,22,27,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,10,13,16,23,26,29],[5,9,11,14,16,18,21,26],[0,5,13,15,19,22,25,29],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2087 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,10,15,17,19,22,27],[0,5,13,15,19,22,25,29],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,7,12,13,24,29,30] [0,2,11,15,21,25,28,31] [5,8,10,14,16,18,19,23] [1,4,9,17,20,22,26,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,2,11,15,21,25,28,31],[4,8,10,15,17,19,22,27],[0,5,13,15,19,22,25,29],[2,5,8,13,16,21,26,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2088 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,7,12,20,24,29,30],[0,5,13,15,19,22,25,29],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[1,3,7,12,20,24,29,30],[0,5,13,15,19,22,25,29],[2,5,8,13,16,21,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,12,17,22,24,30],[1,3,7,12,20,24,29,30],[0,5,13,15,19,22,25,29],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,14,19,23,27,28],[1,3,7,12,20,24,29,30],[0,5,13,15,19,22,25,29],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2089 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,13,15,19,22,25,29],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [5,9,11,14,16,18,21,26] [4,8,10,15,17,19,22,27] [0,2,6,13,23,25,28,31] [1,3,7,12,20,24,29,30] (by decide +kernel)
    (branch2086 sh nf)
    (branch2087 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2088 sh nf)

theorem branch2090 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,7,11,14,22,29,31],[0,8,13,15,18,22,24,30],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[3,6,7,11,14,22,29,31],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,14,19,23,27,28],[3,6,7,11,14,22,29,31],[0,8,13,15,18,22,24,30],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2091 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,12,17,20,24,27,30],[0,8,13,15,18,22,24,30],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[0,2,12,17,20,24,27,30],[0,8,13,15,18,22,24,30],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,2,12,17,20,24,27,30],[0,8,13,15,18,22,24,30],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2092 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,13,15,18,21,26],[0,8,13,15,18,22,24,30],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[5,8,10,13,15,18,21,26],[0,8,13,15,18,22,24,30],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,12,18,21,24,29],[5,8,10,13,15,18,21,26],[0,8,13,15,18,22,24,30],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[5,8,10,13,15,18,21,26],[0,8,13,15,18,22,24,30],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2093 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,9,16,19,23,25,28],[0,8,13,15,18,22,24,30],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,4,9,16,19,23,25,28],[0,8,13,15,18,22,24,30],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[1,4,9,16,19,23,25,28],[0,8,13,15,18,22,24,30],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[1,4,9,16,19,23,25,28],[0,8,13,15,18,22,24,30],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2094 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,15,18,22,24,30],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,7,11,14,22,29,31] [0,2,12,17,20,24,27,30] [5,8,10,13,15,18,21,26] [1,4,9,16,19,23,25,28] (by decide +kernel)
    (branch2090 sh nf)
    (branch2091 sh nf)
    (branch2092 sh nf)
    (branch2093 sh nf)

theorem branch2095 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,10,17,21,24,28,30],[1,4,7,11,21,26,29,31],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[0,4,10,17,21,24,28,30],[1,4,7,11,21,26,29,31],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2096 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,13,16,18,20,22,26],[1,4,7,11,21,26,29,31],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,3,9,15,18,22,28,29] [1,4,6,13,16,21,25,26] [0,12,14,17,20,23,24,27] [5,7,8,10,11,19,30,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,6,13,16,21,25,26],[1,7,13,16,18,20,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2097 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,11,21,26,29,31],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,10,17,21,24,28,30] [1,7,13,16,18,20,22,26] [2,6,9,12,14,19,27,31] [3,5,8,11,15,23,25,29] (by decide +kernel)
    (branch2095 sh nf)
    (branch2096 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2098 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,12,17,20,25,28],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,14,15,19,22,23,30] [1,4,6,17,21,24,26,29] [2,5,7,9,18,25,27,31] [3,10,11,12,13,16,20,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2099 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,16,20,24,27,29],[3,5,10,14,16,19,23,27],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,19,23,27,30],[0,8,11,16,20,24,27,29],[3,5,10,14,16,19,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[3,5,10,14,16,19,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,12,18,21,24,29],[0,8,11,16,20,24,27,29],[3,5,10,14,16,19,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[0,8,11,16,20,24,27,29],[3,5,10,14,16,19,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2100 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,10,14,16,19,23,27],[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,11,16,20,24,27,29] [1,4,13,14,15,21,25,28] [2,6,10,12,17,18,22,31] [3,5,7,9,19,23,26,30] (by decide +kernel)
    (branch2099 sh nf)
    (fun h => discard sh (shrink h [[1,4,13,14,15,21,25,28],[3,5,10,14,16,19,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,10,12,17,18,22,31],[3,5,10,14,16,19,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,9,19,23,26,30],[3,5,10,14,16,19,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2101 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,11,14,17,20,23,27],[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,13,15,18,22,24,30] [1,4,7,11,21,26,29,31] [2,6,9,12,17,20,25,28] [3,5,10,14,16,19,23,27] (by decide +kernel)
    (branch2094 sh nf)
    (branch2097 sh nf)
    (branch2098 sh nf)
    (branch2100 sh nf)

theorem branch2102 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,13,16,21,26,30],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,3,6,10,16,26,30,31] [2,7,9,12,18,21,24,28] [0,5,13,15,19,22,25,29] [4,8,11,14,17,20,23,27] (by decide +kernel)
    (branch2080 sh nf)
    (branch2085 sh nf)
    (branch2089 sh nf)
    (branch2101 sh nf)

end Tree37
end EMC.General
