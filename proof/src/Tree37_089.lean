import Strict
import Tree37_086
import Tree37_087
import Tree37_088

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2234 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,11,17,21,25,29,31],[1,3,9,16,20,24,28,31],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,6,18,19,25,26,27] [1,8,9,12,14,21,30,31] [2,10,13,15,16,17,22,23] [3,5,7,11,20,24,28,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,6,18,19,25,26,27],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2235 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,12,20,24,27,30],[1,3,9,16,20,24,28,31],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,2,4,20,21,22,26,31] [3,6,10,14,15,16,23,28] [5,8,12,13,17,18,19,29] [0,7,9,11,24,25,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,9,11,24,25,27,30],[2,4,6,12,20,24,27,30],[1,3,9,16,20,24,28,31],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2236 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,9,16,20,24,28,31],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,17,21,25,29,31] [1,8,10,14,16,19,22,26] [3,7,9,13,15,18,23,28] [2,4,6,12,20,24,27,30] (by decide +kernel)
    (branch2234 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2235 sh nf)

theorem branch2237 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,11,14,16,17,21,24],[2,4,7,13,19,23,26,29],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,10,11,16,17,27,29],[4,8,11,14,16,17,21,24],[2,4,7,13,19,23,26,29],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[4,8,11,14,16,17,21,24],[2,4,7,13,19,23,26,29],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch2238 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,12,19,23,27,30,31],[2,4,7,13,19,23,26,29],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,10,12,19,20,25,28] [2,4,11,13,16,22,27,30] [3,5,8,14,18,21,24,31] [1,6,9,15,17,23,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,10,12,19,20,25,28],[2,4,7,13,19,23,26,29],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2239 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,13,19,23,26,29],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,7,10,13,18,20,22,26] [2,5,6,9,15,25,28,29] [4,8,11,14,16,17,21,24] [0,3,12,19,23,27,30,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2237 sh nf)
    (branch2238 sh nf)

theorem branch2240 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,9,11,12,13,18,20,25],[0,6,11,15,18,22,27,30],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,12,16,22,27,31] [1,7,10,13,17,20,26,28] [0,6,9,14,19,21,25,29] [2,4,11,15,18,23,24,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,5,8,12,16,22,27,31],[5,9,11,12,13,18,20,25],[0,6,11,15,18,22,27,30],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,10,13,17,20,26,28],[5,9,11,12,13,18,20,25],[0,6,11,15,18,22,27,30],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,14,19,21,25,29],[5,9,11,12,13,18,20,25],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,11,15,18,23,24,30],[5,9,11,12,13,18,20,25],[0,6,11,15,18,22,27,30],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2241 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,3,7,16,22,24,26,30],[0,6,11,15,18,22,27,30],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[2,3,7,16,22,24,26,30],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,12,18,21,24,29],[2,3,7,16,22,24,26,30],[0,6,11,15,18,22,27,30],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[2,3,7,16,22,24,26,30],[0,6,11,15,18,22,27,30],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch2242 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,11,15,18,22,27,30],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,6,17,23,27,29,31] [1,8,10,14,15,19,21,28] [5,9,11,12,13,18,20,25] [2,3,7,16,22,24,26,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2240 sh nf)
    (branch2241 sh nf)

theorem branch2243 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,15,20,24,27,30],[5,8,10,12,14,17,21,25],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,12,16,22,27,31] [1,7,10,13,17,20,26,28] [0,6,9,14,19,21,25,29] [2,4,11,15,18,23,24,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,10,13,17,20,26,28],[0,7,11,15,20,24,27,30],[5,8,10,12,14,17,21,25],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,14,19,21,25,29],[5,8,10,12,14,17,21,25],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,11,15,18,23,24,30],[0,7,11,15,20,24,27,30],[5,8,10,12,14,17,21,25],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2244 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,2,12,17,21,25,28,31],[5,8,10,12,14,17,21,25],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,9,15,16,23,24,30] [2,5,10,12,19,20,25,28] [1,6,8,13,18,21,26,31] [0,7,11,14,17,22,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,14,17,22,27,29],[5,8,10,12,14,17,21,25],[2,6,8,11,17,22,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2245 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,14,17,21,25],[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,15,20,24,27,30] [1,2,12,17,21,25,28,31] [4,6,8,10,14,18,23,29] [3,5,9,13,16,19,22,26] (by decide +kernel)
    (branch2243 sh nf)
    (branch2244 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2246 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,11,17,22,26,30],[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,3,9,16,20,24,28,31] [2,4,7,13,19,23,26,29] [0,6,11,15,18,22,27,30] [5,8,10,12,14,17,21,25] (by decide +kernel)
    (branch2236 sh nf)
    (branch2239 sh nf)
    (branch2242 sh nf)
    (branch2245 sh nf)

theorem branch2330 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,14,17,20,23,25,29],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,9,13,19,23,28,31] [2,6,8,11,17,22,26,30] [0,3,14,16,20,24,27,29] [5,7,10,12,15,18,21,25] (by decide +kernel)
    (branch2233 sh nf)
    (branch2246 sh nf)
    (branch2284 sh nf)
    (branch2329 sh nf)

theorem branch2331 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,13,16,20,23,25,29],[4,7,9,13,15,19,25,29],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,18,21,25,28],[0,7,13,16,20,23,25,29],[4,7,9,13,15,19,25,29],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,12,19,22,27,29],[0,7,13,16,20,23,25,29],[4,7,9,13,15,19,25,29],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,13,17,23,26,30],[0,7,13,16,20,23,25,29],[4,7,9,13,15,19,25,29],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,14,16,20,24,31],[4,7,9,13,15,19,25,29],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch2332 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,12,14,21,26,31],[4,7,9,13,15,19,25,29],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,5,9,12,14,21,26,31],[4,7,9,13,15,19,25,29],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2333 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,9,13,15,19,25,29],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,16,20,23,25,29] [1,4,11,15,17,19,24,28] [2,6,8,10,18,22,27,30] [3,5,9,12,14,21,26,31] (by decide +kernel)
    (branch2331 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2332 sh nf)

theorem branch2334 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,10,13,21,27,30,31],[2,3,10,12,17,22,26,31],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2335 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,3,10,12,17,22,26,31],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,13,21,27,30,31] [1,4,11,12,16,23,25,28] [2,5,8,14,18,20,24,29] [3,7,9,15,17,19,22,26] (by decide +kernel)
    (branch2334 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2336 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,12,20,22,25,26,28],[0,6,11,16,20,23,27,30],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,2,12,20,22,25,26,28],[0,6,11,16,20,23,27,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,2,12,20,22,25,26,28],[0,6,11,16,20,23,27,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,2,12,20,22,25,26,28],[0,6,11,16,20,23,27,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2337 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,11,16,20,23,27,30],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,8,14,16,18,23,30] [4,7,10,11,17,19,24,27] [1,5,9,13,15,21,29,31] [0,2,12,20,22,25,26,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,6,8,14,16,18,23,30],[0,6,11,16,20,23,27,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[4,7,10,11,17,19,24,27],[0,6,11,16,20,23,27,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,9,13,15,21,29,31],[0,6,11,16,20,23,27,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch2336 sh nf)

theorem branch2338 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,14,18,21,24,28],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [4,9,10,13,14,15,22,31] [5,6,8,11,17,20,25,28] [1,3,7,16,21,23,24,30] [0,2,12,18,19,26,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[4,9,10,13,14,15,22,31],[1,5,8,14,18,21,24,28],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[5,6,8,11,17,20,25,28],[1,5,8,14,18,21,24,28],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,3,7,16,21,23,24,30],[1,5,8,14,18,21,24,28],[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,2,12,18,19,26,27,29],[1,5,8,14,18,21,24,28],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch2339 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,14,18,22,25,27,31],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [4,7,9,13,15,19,25,29] [2,3,10,12,17,22,26,31] [0,6,11,16,20,23,27,30] [1,5,8,14,18,21,24,28] (by decide +kernel)
    (branch2333 sh nf)
    (branch2335 sh nf)
    (branch2337 sh nf)
    (branch2338 sh nf)

theorem branch2340 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,12,16,20,24,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,13,17,21,24,26,29] [1,8,12,14,16,18,20,25] [2,4,7,9,19,23,27,30] [3,5,6,11,15,22,28,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,10,13,17,21,24,26,29],[1,5,10,12,16,20,24,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,12,14,16,18,20,25],[1,5,10,12,16,20,24,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,7,9,19,23,27,30],[1,5,10,12,16,20,24,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,6,11,15,22,28,31],[1,5,10,12,16,20,24,30],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch2341 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,11,13,17,21,24,26,29],[2,4,8,13,15,21,26,29],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[0,11,13,17,21,24,26,29],[2,4,8,13,15,21,26,29],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[0,11,13,17,21,24,26,29],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch2342 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,13,15,21,26,29],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,11,13,17,21,24,26,29] [1,8,12,15,16,18,20,25] [2,4,7,9,19,22,27,30] [3,5,6,10,14,23,28,31] (by decide +kernel)
    (branch2341 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2343 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,11,15,17,20,24,25,29],[3,6,9,11,17,19,23,28],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[0,11,15,17,20,24,25,29],[3,6,9,11,17,19,23,28],[1,4,7,13,19,24,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2344 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,11,17,19,23,28],[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,11,15,17,20,24,25,29] [1,8,12,13,16,18,21,26] [2,4,6,9,19,23,27,30] [3,5,7,10,14,22,28,31] (by decide +kernel)
    (branch2343 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2345 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,13,19,24,27,31],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,14,18,22,25,27,31] [1,5,10,12,16,20,24,30] [2,4,8,13,15,21,26,29] [3,6,9,11,17,19,23,28] (by decide +kernel)
    (branch2339 sh nf)
    (branch2340 sh nf)
    (branch2342 sh nf)
    (branch2344 sh nf)

theorem branch2346 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,14,16,21,25,27,30],[5,7,10,11,14,17,21,26],[2,5,8,11,16,21,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,10,15,21,24,26,28] [1,6,9,12,18,22,23,25] [2,4,11,16,17,27,30,31] [3,5,7,13,14,19,20,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,10,15,21,24,26,28],[5,7,10,11,14,17,21,26],[2,5,8,11,16,21,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,12,18,22,23,25],[0,10,14,16,21,25,27,30],[5,7,10,11,14,17,21,26],[2,5,8,11,16,21,26,30],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,13,14,19,20,29],[0,10,14,16,21,25,27,30],[5,7,10,11,14,17,21,26],[2,5,8,11,16,21,26,30],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2347 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,11,14,17,21,26],[2,5,8,11,16,21,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,14,16,21,25,27,30] [3,5,6,12,15,19,24,31] [2,7,9,11,13,18,23,28] [1,4,8,17,20,22,26,29] (by decide +kernel)
    (branch2346 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2348 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,16,20,24,27,30],[2,5,8,11,16,21,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,18,23,25,29,31] [1,8,10,13,16,19,22,28] [5,6,11,12,14,17,20,26] [2,3,7,15,21,24,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2349 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,6,15,19,23,28,31],[2,5,8,11,16,21,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,16,21,23,26,28,31] [2,5,7,11,18,19,24,29] [1,6,8,13,14,20,27,30] [4,9,10,12,15,17,22,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2350 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,16,21,23,26,30,31],[2,3,9,13,18,22,25,29],[2,5,8,11,16,21,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,2,4,20,21,22,26,31] [3,6,10,14,15,16,23,28] [5,8,12,13,17,18,19,29] [0,7,9,11,24,25,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,9,11,24,25,27,30],[2,3,9,13,18,22,25,29],[2,5,8,11,16,21,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2351 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,3,9,13,18,22,25,29],[2,5,8,11,16,21,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,16,21,23,26,30,31] [2,5,7,11,18,19,24,29] [1,6,8,13,15,20,27,28] [4,9,10,12,14,17,22,25] (by decide +kernel)
    (branch2350 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2352 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,11,16,21,26,30],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [5,7,10,11,14,17,21,26] [0,8,12,16,20,24,27,30] [1,4,6,15,19,23,28,31] [2,3,9,13,18,22,25,29] (by decide +kernel)
    (branch2347 sh nf)
    (branch2348 sh nf)
    (branch2349 sh nf)
    (branch2351 sh nf)

theorem branch2353 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,12,15,19,20,25,26],[0,9,12,14,17,21,24,28],[0,9,13,17,20,24,28,31],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,12,15,19,20,25,26],[3,6,9,12,15,18,22,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[2,4,12,15,19,20,25,26],[0,9,12,14,17,21,24,28],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,4,12,15,19,20,25,26],[0,9,12,14,17,21,24,28],[3,6,9,12,15,18,22,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[2,4,12,15,19,20,25,26],[0,9,12,14,17,21,24,28],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2354 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,14,17,21,24,28],[0,9,13,17,20,24,28,31],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,17,22,24,28,31] [3,6,8,9,16,23,27,29] [2,4,12,15,19,20,25,26] [1,7,11,13,14,18,21,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,17,22,24,28,31],[0,9,12,14,17,21,24,28],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,9,16,23,27,29],[0,9,12,14,17,21,24,28],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch2353 sh nf)
    (fun h => discard sh (shrink h [[1,7,11,13,14,18,21,30],[0,9,12,14,17,21,24,28],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2355 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,8,11,19,23,27,30],[0,9,13,17,20,24,28,31],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,10,16,18,24,27,31] [1,4,12,13,20,26,28,30] [2,6,9,11,15,19,23,29] [3,5,7,14,17,21,22,25] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,10,16,18,24,27,31],[1,6,8,11,19,23,27,30],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,14,17,21,22,25],[1,6,8,11,19,23,27,30],[0,9,13,17,20,24,28,31],[3,6,9,12,15,18,22,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2356 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,15,19,21,25,29],[2,4,7,15,22,26,29,31],[0,9,13,17,20,24,28,31],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,4,12,15,19,21,25,29],[3,6,9,12,15,18,22,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,4,12,15,19,21,25,29],[2,4,7,15,22,26,29,31],[0,9,13,17,20,24,28,31],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2357 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,15,22,26,29,31],[0,9,13,17,20,24,28,31],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,11,16,20,24,28,30] [1,4,12,15,19,21,25,29] [2,5,7,13,18,22,27,31] [3,8,9,10,14,17,23,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,11,16,20,24,28,30],[2,4,7,15,22,26,29,31],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch2356 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2358 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,10,13,16,18,20,25],[0,9,13,17,20,24,28,31],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,12,14,18,19,22,23] [1,4,8,17,21,27,28,31] [2,6,9,11,15,20,26,29] [3,5,7,13,16,24,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,10,12,14,18,19,22,23],[3,5,10,13,16,18,20,25],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2359 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,13,17,20,24,28,31],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,12,14,17,21,24,28] [1,6,8,11,19,23,27,30] [2,4,7,15,22,26,29,31] [3,5,10,13,16,18,20,25] (by decide +kernel)
    (branch2354 sh nf)
    (branch2355 sh nf)
    (branch2357 sh nf)
    (branch2358 sh nf)

theorem branch2360 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,15,18,19,23,25],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,6,8,12,18,22,27,29] [2,5,9,11,15,20,26,31] [3,4,7,13,17,23,24,30] [0,10,14,16,19,21,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2361 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,11,14,21,26,30],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,13,18,22,26,29,30] [5,7,8,11,12,15,20,24] [1,4,10,16,19,21,25,28] [2,3,9,14,17,23,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2362 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,15,18,20,24,26,31],[3,5,7,10,16,22,27,29],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,5,7,10,16,22,27,29],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2363 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,17,22,25,27,29],[3,5,7,10,16,22,27,29],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[1,4,8,17,22,25,27,29],[3,5,7,10,16,22,27,29],[3,6,9,12,15,18,22,28],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch2364 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,10,16,22,27,29],[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,15,18,20,24,26,31] [3,5,6,12,14,19,21,28] [2,7,9,11,13,16,23,30] [1,4,8,17,22,25,27,29] (by decide +kernel)
    (branch2362 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2363 sh nf)

theorem branch2365 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,12,15,18,22,28],[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,13,17,20,24,28,31] [1,4,12,15,18,19,23,25] [2,6,8,11,14,21,26,30] [3,5,7,10,16,22,27,29] (by decide +kernel)
    (branch2359 sh nf)
    (branch2360 sh nf)
    (branch2361 sh nf)
    (branch2364 sh nf)

theorem branch2366 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,11,14,16,20,23,27],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,14,17,20,23,25,29] [1,4,7,13,19,24,27,31] [2,5,8,11,16,21,26,30] [3,6,9,12,15,18,22,28] (by decide +kernel)
    (branch2330 sh nf)
    (branch2345 sh nf)
    (branch2352 sh nf)
    (branch2365 sh nf)

end Tree37
end EMC.General
