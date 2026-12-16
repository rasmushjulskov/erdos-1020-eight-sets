import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2053 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,12,18,21,25,28],[4,6,9,12,15,18,26,30],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,11,12,15,21,22,25,27] [1,4,6,16,19,24,30,31] [2,7,9,10,13,23,26,28] [3,5,8,14,17,18,20,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,14,17,18,20,29],[3,5,7,12,18,21,25,28],[4,6,9,12,15,18,26,30],[2,5,8,11,18,23,27,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2054 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,15,19,22,26,30],[4,6,9,12,15,18,26,30],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,11,13,17,22,26,31] [3,5,8,15,18,21,24,28] [1,7,9,14,19,20,25,29] [2,4,10,12,16,23,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,11,13,17,22,26,31],[4,6,9,12,15,18,26,30],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2055 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,14,16,20,24,29],[4,6,9,12,15,18,26,30],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,9,16,20,24,27,29] [1,4,13,14,15,21,25,30] [2,6,10,12,17,18,22,31] [3,5,7,11,19,23,26,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2056 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,9,13,17,23,27,31],[4,6,9,12,15,18,26,30],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,15,19,23,26,31] [3,7,9,14,16,21,24,28] [2,5,11,13,17,22,25,29] [1,4,8,12,18,20,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,15,19,23,26,31],[1,4,9,13,17,23,27,31],[4,6,9,12,15,18,26,30],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,8,12,18,20,27,30],[1,4,9,13,17,23,27,31],[4,6,9,12,15,18,26,30],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2057 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,9,12,15,18,26,30],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,7,12,18,21,25,28] [0,8,11,15,19,22,26,30] [2,6,10,14,16,20,24,29] [1,4,9,13,17,23,27,31] (by decide +kernel)
    (branch2053 sh nf)
    (branch2054 sh nf)
    (branch2055 sh nf)
    (branch2056 sh nf)

theorem branch2058 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,13,18,21,24,30],[1,3,7,14,20,23,27,31],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[1,4,10,13,18,21,24,30],[1,3,7,14,20,23,27,31],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[1,4,10,13,18,21,24,30],[1,3,7,14,20,23,27,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,24,25,26],[1,4,10,13,18,21,24,30],[1,3,7,14,20,23,27,31],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[1,4,10,13,18,21,24,30],[1,3,7,14,20,23,27,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2059 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,14,16,22,25,28],[1,3,7,14,20,23,27,31],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,17,20,27,28] [0,6,10,14,19,23,25,31] [3,5,8,12,16,22,26,29] [1,4,9,15,18,21,24,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,10,14,19,23,25,31],[3,5,8,14,16,22,25,28],[1,3,7,14,20,23,27,31],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,15,18,21,24,30],[3,5,8,14,16,22,25,28],[1,3,7,14,20,23,27,31],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2060 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,15,20,23,27,29],[1,3,7,14,20,23,27,31],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,9,13,16,22,27,30] [1,7,10,15,18,21,24,29] [2,5,8,12,17,20,26,28] [0,4,11,14,19,23,25,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,8,12,17,20,26,28],[0,7,11,15,20,23,27,29],[1,3,7,14,20,23,27,31],[3,9,11,14,17,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,11,14,19,23,25,31],[0,7,11,15,20,23,27,29],[1,3,7,14,20,23,27,31],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2061 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,12,17,19,26,31],[1,3,7,14,20,23,27,31],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,12,17,20,27,30] [1,5,9,15,19,21,24,31] [3,4,8,14,18,22,26,28] [2,7,11,13,16,23,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,12,17,20,27,30],[2,6,9,12,17,19,26,31],[1,3,7,14,20,23,27,31],[3,9,11,14,17,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2062 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,7,14,20,23,27,31],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,10,13,18,21,24,30] [3,5,8,14,16,22,25,28] [0,7,11,15,20,23,27,29] [2,6,9,12,17,19,26,31] (by decide +kernel)
    (branch2058 sh nf)
    (branch2059 sh nf)
    (branch2060 sh nf)
    (branch2061 sh nf)

theorem branch2063 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,11,13,16,21,24,28],[0,8,11,16,19,22,25,29],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,7,12,13,22,29,30] [0,2,11,15,21,25,28,31] [5,8,10,14,16,18,19,23] [1,4,9,17,20,24,26,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,2,11,15,21,25,28,31],[2,6,11,13,16,21,24,28],[0,8,11,16,19,22,25,29],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[5,8,10,14,16,18,19,23],[2,6,11,13,16,21,24,28],[0,8,11,16,19,22,25,29],[2,5,8,11,18,23,27,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2064 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,10,12,17,20,25,29],[5,8,10,12,15,18,22,30],[0,8,11,16,19,22,25,29],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[2,7,10,12,17,20,25,29],[5,8,10,12,15,18,22,30],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[2,7,10,12,17,20,25,29],[5,8,10,12,15,18,22,30],[0,8,11,16,19,22,25,29],[2,5,8,11,18,23,27,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2065 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,15,18,22,30],[0,8,11,16,19,22,25,29],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,11,13,16,21,24,26] [2,7,10,12,17,20,25,29] [1,4,8,15,19,22,27,30] [0,5,9,14,18,23,28,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch2064 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2066 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,7,17,20,23,26,29],[0,8,11,16,19,22,25,29],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,14,16,23,27,28] [3,5,8,12,17,22,26,29] [1,6,9,15,18,20,24,31] [0,7,11,13,19,21,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2067 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,10,14,16,21,25,31],[0,4,9,14,19,25,27,31],[0,8,11,16,19,22,25,29],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,10,14,16,21,25,31],[0,4,9,14,19,25,27,31],[0,8,11,16,19,22,25,29],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,4,9,14,19,25,27,31],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2068 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,14,19,25,27,31],[0,8,11,16,19,22,25,29],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,10,14,16,21,25,31] [1,7,9,13,19,22,24,28] [2,4,8,12,18,23,26,29] [0,6,11,15,17,20,27,30] (by decide +kernel)
    (branch2067 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2069 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,16,19,22,25,29],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,11,13,16,21,24,28] [5,8,10,12,15,18,22,30] [1,3,7,17,20,23,26,29] [0,4,9,14,19,25,27,31] (by decide +kernel)
    (branch2063 sh nf)
    (branch2065 sh nf)
    (branch2066 sh nf)
    (branch2068 sh nf)

theorem branch2070 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,11,17,21,23,26,29],[2,5,10,13,17,21,24,28],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,2,15,17,19,24,28,30] [5,6,9,10,12,22,26,31] [1,3,4,18,20,21,27,29] [7,8,11,13,14,16,23,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,3,4,18,20,21,27,29],[0,5,11,17,21,23,26,29],[2,5,10,13,17,21,24,28],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2071 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,10,12,14,20,28,31],[2,5,10,13,17,21,24,28],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,11,12,15,21,22,25,27] [1,4,6,16,19,24,30,31] [2,7,9,10,13,23,26,28] [3,5,8,14,17,18,20,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,14,17,18,20,29],[1,7,10,12,14,20,28,31],[2,5,10,13,17,21,24,28],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2072 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,3,8,16,19,22,24,27],[2,5,10,13,17,21,24,28],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,13,14,18,20,27,28] [1,8,9,12,17,21,22,31] [2,4,5,7,24,25,26,30] [3,6,11,15,16,19,23,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2073 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,9,13,15,18,25,30],[2,5,10,13,17,21,24,28],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,11,12,15,21,22,25,27] [1,4,6,16,19,24,30,31] [2,7,9,10,13,23,26,28] [3,5,8,14,17,18,20,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,14,17,18,20,29],[4,6,9,13,15,18,25,30],[2,5,10,13,17,21,24,28],[2,5,8,11,18,23,27,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2074 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,13,17,21,24,28],[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,17,21,23,26,29] [1,7,10,12,14,20,28,31] [2,3,8,16,19,22,24,27] [4,6,9,13,15,18,25,30] (by decide +kernel)
    (branch2070 sh nf)
    (branch2071 sh nf)
    (branch2072 sh nf)
    (branch2073 sh nf)

theorem branch2075 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,11,18,23,27,31],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [4,6,9,12,15,18,26,30] [1,3,7,14,20,23,27,31] [0,8,11,16,19,22,25,29] [2,5,10,13,17,21,24,28] (by decide +kernel)
    (branch2057 sh nf)
    (branch2062 sh nf)
    (branch2069 sh nf)
    (branch2074 sh nf)

end Tree37
end EMC.General
