import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2213 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,14,18,23,27,31],[0,5,11,14,19,23,28,31],[0,2,14,19,22,24,28,31],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,13,16,21,25,31] [1,4,10,14,18,22,27,28] [2,7,11,12,19,23,24,29] [0,6,9,15,17,20,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,5,8,13,16,21,25,31],[0,5,11,14,19,23,28,31],[0,2,14,19,22,24,28,31],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,15,17,20,26,30],[2,5,7,14,18,23,27,31],[0,5,11,14,19,23,28,31],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch2214 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,11,14,19,23,28,31],[0,2,14,19,22,24,28,31],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,8,10,12,15,21,26,29] [4,6,9,11,17,20,25,30] [2,5,7,14,18,23,27,31] [0,3,13,16,19,22,24,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2213 sh nf)
    (fun h => discard sh (shrink h [[0,3,13,16,19,22,24,28],[0,5,11,14,19,23,28,31],[0,2,14,19,22,24,28,31],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2215 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,7,16,20,24,27,29],[0,2,14,19,22,24,28,31],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,15,17,23,27,29] [1,5,8,14,18,21,25,31] [2,4,9,13,19,20,24,30] [3,6,10,12,16,22,26,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,15,17,23,27,29],[1,3,7,16,20,24,27,29],[0,2,14,19,22,24,28,31],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,8,14,18,21,25,31],[1,3,7,16,20,24,27,29],[0,2,14,19,22,24,28,31],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2216 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,12,17,22,26,30],[0,2,14,19,22,24,28,31],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,12,13,15,27,29,30] [1,5,11,16,18,20,23,26] [2,4,7,14,17,24,28,31] [3,8,9,10,19,21,22,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2217 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,9,10,13,15,18,21,25],[0,2,14,19,22,24,28,31],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,14,19,21,25,29] [0,7,11,15,18,22,27,30] [3,6,9,12,16,20,26,31] [1,4,10,13,17,23,24,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2218 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,14,19,22,24,28,31],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,14,19,23,28,31] [1,3,7,16,20,24,27,29] [2,6,8,12,17,22,26,30] [4,9,10,13,15,18,21,25] (by decide +kernel)
    (branch2214 sh nf)
    (branch2215 sh nf)
    (branch2216 sh nf)
    (branch2217 sh nf)

theorem branch2219 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,10,14,17,19,22,25],[3,5,7,11,17,23,27,30],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[1,8,10,14,17,19,22,25],[3,5,7,11,17,23,27,30],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2220 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,12,16,24,27,30],[3,5,7,11,17,23,27,30],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,16,18,19,21,23],[2,4,6,12,16,24,27,30],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[2,4,6,12,16,24,27,30],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch2221 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,9,13,15,18,21,28],[3,5,7,11,17,23,27,30],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,14,23,28,30,31] [1,9,12,13,16,22,24,26] [2,7,8,10,15,17,25,27] [3,4,6,18,19,20,21,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,10,15,17,25,27],[5,7,9,13,15,18,21,28],[3,5,7,11,17,23,27,30],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2222 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,11,20,23,26,29,31],[3,5,7,11,17,23,27,30],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,14,19,21,25,29] [0,7,10,15,18,22,27,30] [3,6,9,12,16,20,26,31] [1,4,11,13,17,23,24,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,10,15,18,22,27,30],[0,3,11,20,23,26,29,31],[3,5,7,11,17,23,27,30],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2223 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,11,17,23,27,30],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,8,10,14,17,19,22,25] [2,4,6,12,16,24,27,30] [5,7,9,13,15,18,21,28] [0,3,11,20,23,26,29,31] (by decide +kernel)
    (branch2219 sh nf)
    (branch2220 sh nf)
    (branch2221 sh nf)
    (branch2222 sh nf)

theorem branch2224 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,2,9,15,20,23,27,30],[1,6,8,13,16,20,26,29],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,13,14,16,24,29] [1,4,9,18,21,23,27,28] [2,7,8,12,22,26,30,31] [3,5,11,15,17,19,20,25] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,13,14,16,24,29],[1,2,9,15,20,23,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,11,15,17,19,20,25],[1,2,9,15,20,23,27,30],[1,6,8,13,16,20,26,29],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch2225 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,8,13,16,20,26,29],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [5,6,8,11,12,19,26,28] [1,2,9,15,20,23,27,30] [0,3,13,18,22,25,29,31] [4,7,10,14,16,17,21,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch2224 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2226 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,14,18,21,25,29],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [5,6,8,11,14,19,26,31] [3,7,10,12,13,21,24,27] [0,4,15,16,18,23,25,29] [1,2,9,17,20,22,28,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,15,16,18,23,25,29],[2,5,8,14,18,21,25,29],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2227 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,11,16,19,23,27,30],[0,7,12,15,19,23,27,31],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,5,11,16,19,23,27,30],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,5,11,16,19,23,27,30],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2228 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,14,17,21,26,28],[0,7,12,15,19,23,27,31],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[3,6,8,14,17,21,26,28],[0,7,12,15,19,23,27,31],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[3,6,8,14,17,21,26,28],[0,7,12,15,19,23,27,31],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,6,8,14,17,21,26,28],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[3,6,8,14,17,21,26,28],[0,7,12,15,19,23,27,31],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2229 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,12,15,19,23,27,31],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,13,15,22,25,29] [0,5,11,16,19,23,27,30] [1,7,9,12,18,20,24,31] [3,6,8,14,17,21,26,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch2227 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2228 sh nf)

theorem branch2230 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,11,16,20,26,30],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,16,20,22,26,31] [1,5,11,15,17,19,24,28] [2,6,8,9,18,23,27,30] [3,4,10,12,14,21,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2231 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,13,17,22,24,28],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,13,14,18,25,28,29] [1,7,10,12,15,19,23,27] [2,8,9,11,16,22,24,30] [3,4,6,17,20,21,26,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,13,14,18,25,28,29],[1,4,10,13,17,22,24,28],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,10,12,15,19,23,27],[1,4,10,13,17,22,24,28],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,9,11,16,22,24,30],[1,4,10,13,17,22,24,28],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,17,20,21,26,31],[1,4,10,13,17,22,24,28],[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch2232 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,9,10,12,15,18,21,25],[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,14,18,21,25,29] [0,7,12,15,19,23,27,31] [3,6,9,11,16,20,26,30] [1,4,10,13,17,22,24,28] (by decide +kernel)
    (branch2226 sh nf)
    (branch2229 sh nf)
    (branch2230 sh nf)
    (branch2231 sh nf)

theorem branch2233 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,9,13,19,23,28,31],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,2,14,19,22,24,28,31] [3,5,7,11,17,23,27,30] [1,6,8,13,16,20,26,29] [4,9,10,12,15,18,21,25] (by decide +kernel)
    (branch2218 sh nf)
    (branch2223 sh nf)
    (branch2225 sh nf)
    (branch2232 sh nf)

end Tree37
end EMC.General
