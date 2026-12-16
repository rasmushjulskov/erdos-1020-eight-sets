import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch268 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,7,19,23,27,30,31],[2,7,12,15,17,19,22,27],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,3,7,19,23,27,30,31],[2,7,12,15,17,19,22,27],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[0,3,7,19,23,27,30,31],[2,7,12,15,17,19,22,27],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch269 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[6,8,10,12,15,17,20,24],[2,7,12,15,17,19,22,27],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,13,19,22,27,31] [3,4,8,12,17,23,24,29] [1,6,9,14,16,21,26,30] [2,5,10,15,18,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,13,19,22,27,31],[6,8,10,12,15,17,20,24],[2,7,12,15,17,19,22,27],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,14,16,21,26,30],[6,8,10,12,15,17,20,24],[2,7,12,15,17,19,22,27],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch270 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,11,13,16,21,25,28],[2,7,12,15,17,19,22,27],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,2,14,17,25,26,29,31] [6,9,10,11,15,19,20,27] [3,4,7,8,18,21,28,30] [1,5,12,13,16,22,23,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,12,13,16,22,23,24],[2,4,11,13,16,21,25,28],[2,7,12,15,17,19,22,27],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch271 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,12,15,17,19,22,27],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,7,19,23,27,30,31] [6,8,10,12,15,17,20,24] [2,4,11,13,16,21,25,28] [1,5,9,14,18,22,26,29] (by decide +kernel)
    (branch268 sh nf)
    (branch269 sh nf)
    (branch270 sh nf)
    (fun h => discard sh (shrink h [[1,5,9,14,18,22,26,29],[2,7,12,15,17,19,22,27],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch272 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,7,19,23,27,29,30],[4,6,9,11,14,18,24,30],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,13,19,22,27,31] [3,4,8,12,17,23,24,29] [1,6,9,14,16,21,26,30] [2,5,10,15,18,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,13,19,22,27,31],[0,3,7,19,23,27,29,30],[4,6,9,11,14,18,24,30],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,14,16,21,26,30],[0,3,7,19,23,27,29,30],[4,6,9,11,14,18,24,30],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch273 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[6,8,10,12,15,17,20,24],[4,6,9,11,14,18,24,30],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,13,19,22,27,31] [3,4,8,12,17,23,24,29] [1,6,9,14,16,21,26,30] [2,5,10,15,18,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,14,16,21,26,30],[6,8,10,12,15,17,20,24],[4,6,9,11,14,18,24,30],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch274 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,11,14,16,21,25,28],[4,6,9,11,14,18,24,30],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[2,4,11,14,16,21,25,28],[4,6,9,11,14,18,24,30],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch275 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,9,11,14,18,24,30],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,7,19,23,27,29,30] [6,8,10,12,15,17,20,24] [2,4,11,14,16,21,25,28] [1,5,9,13,18,22,26,31] (by decide +kernel)
    (branch272 sh nf)
    (branch273 sh nf)
    (branch274 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch276 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,7,16,23,28,30,31],[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[0,3,7,16,23,28,30,31],[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[0,3,7,16,23,28,30,31],[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,3,7,16,23,28,30,31],[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,3,7,16,23,28,30,31],[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch277 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,13,15,19,22,24],[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[5,8,10,13,15,19,22,24],[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[5,8,10,13,15,19,22,24],[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch278 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,6,11,18,25,26,29] [0,3,7,16,23,28,30,31] [5,8,10,13,15,19,22,24] [1,9,12,14,17,20,21,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,6,11,18,25,26,29],[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (branch276 sh nf)
    (branch277 sh nf)
    (fun h => discard sh (shrink h [[1,9,12,14,17,20,21,27],[0,5,10,16,20,23,25,29],[2,4,7,13,20,24,28,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch279 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,11,17,20,24,25,29],[1,3,8,13,21,26,28,31],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,3,8,13,21,26,28,31],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,4,11,17,20,24,25,29],[1,3,8,13,21,26,28,31],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch280 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,13,16,18,21,23,26],[1,3,8,13,21,26,28,31],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,13,19,22,27,31] [3,4,8,12,17,23,24,29] [1,6,9,14,16,21,26,30] [2,5,10,15,18,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,13,19,22,27,31],[1,8,13,16,18,21,23,26],[1,3,8,13,21,26,28,31],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,14,16,21,26,30],[1,8,13,16,18,21,23,26],[1,3,8,13,21,26,28,31],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch281 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,12,14,19,28,30],[1,3,8,13,21,26,28,31],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[2,6,9,12,14,19,28,30],[1,3,8,13,21,26,28,31],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[2,6,9,12,14,19,28,30],[1,3,8,13,21,26,28,31],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch282 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,10,15,22,27,31],[1,3,8,13,21,26,28,31],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,5,7,10,15,22,27,31],[1,3,8,13,21,26,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[3,5,7,10,15,22,27,31],[1,3,8,13,21,26,28,31],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch283 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,8,13,21,26,28,31],[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,17,20,24,25,29] [1,8,13,16,18,21,23,26] [2,6,9,12,14,19,28,30] [3,5,7,10,15,22,27,31] (by decide +kernel)
    (branch279 sh nf)
    (branch280 sh nf)
    (branch281 sh nf)
    (branch282 sh nf)

theorem branch284 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,13,20,24,28,30],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,12,15,17,19,22,27] [4,6,9,11,14,18,24,30] [0,5,10,16,20,23,25,29] [1,3,8,13,21,26,28,31] (by decide +kernel)
    (branch271 sh nf)
    (branch275 sh nf)
    (branch278 sh nf)
    (branch283 sh nf)

end Tree37
end EMC.General
