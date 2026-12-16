import Eight05

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch270 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,12,18,21,26,29,31],[2,5,6,13,18,21,27,30],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,5,6,13,18,21,27,30],[3,4,7,11,15,21,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[0,6,12,18,21,26,29,31],[2,5,6,13,18,21,27,30],[3,4,7,11,15,21,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch271 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,15,19,23,28,30],[2,5,6,13,18,21,27,30],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[1,4,8,15,19,23,28,30],[2,5,6,13,18,21,27,30],[3,4,7,11,15,21,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[1,4,8,15,19,23,28,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,24,25,26],[1,4,8,15,19,23,28,30],[2,5,6,13,18,21,27,30],[3,4,7,11,15,21,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[1,4,8,15,19,23,28,30],[2,5,6,13,18,21,27,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch272 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,6,13,18,21,27,30],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [5,7,10,11,13,17,20,25] [0,6,12,18,21,26,29,31] [1,4,8,15,19,23,28,30] [2,3,9,14,16,22,24,27] (by decide +kernel)
    (branch269 sh nf)
    (branch270 sh nf)
    (branch271 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch273 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,11,14,16,19,22,25,29],[3,8,10,12,14,17,20,24],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[0,11,14,16,19,22,25,29],[3,8,10,12,14,17,20,24],[3,4,7,11,15,21,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[0,11,14,16,19,22,25,29],[3,8,10,12,14,17,20,24],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch274 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,7,10,12,18,23,27],[3,8,10,12,14,17,20,24],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,10,13,14,16,24,29] [1,4,9,18,21,23,27,28] [2,7,8,12,22,26,30,31] [3,5,11,15,17,19,20,25] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,13,14,16,24,29],[3,6,7,10,12,18,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,18,21,23,27,28],[3,6,7,10,12,18,23,27],[3,8,10,12,14,17,20,24],[3,4,7,11,15,21,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch275 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,8,10,12,14,17,20,24],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,11,14,16,19,22,25,29] [1,4,9,15,20,24,28,30] [2,5,8,13,17,21,26,31] [3,6,7,10,12,18,23,27] (by decide +kernel)
    (branch273 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch274 sh nf)

theorem branch276 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,9,16,22,25,28,31] [1,4,11,15,19,23,26,29] [2,5,6,13,18,21,27,30] [3,8,10,12,14,17,20,24] (by decide +kernel)
    (branch265 sh nf)
    (branch268 sh nf)
    (branch272 sh nf)
    (branch275 sh nf)

theorem branch277 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,12,16,20,24,26,29] [1,5,9,14,18,23,25,30] [2,6,10,13,17,19,22,27] [3,4,7,11,15,21,28,31] (by decide +kernel)
    (branch241 sh nf)
    (branch248 sh nf)
    (branch262 sh nf)
    (branch276 sh nf)

theorem branch278 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,6,10,13,19,23,29],[3,5,7,12,14,18,22,27],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,20,21,22,24,29,31],[3,4,6,10,13,19,23,29],[3,5,7,12,14,18,22,27],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,9,12,13,15,19,28,30],[3,4,6,10,13,19,23,29],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,14,16,17,25,27],[3,4,6,10,13,19,23,29],[3,5,7,12,14,18,22,27],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch279 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,12,14,18,22,27],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,14,18,22,25,28,30] [1,5,12,16,21,24,27,31] [2,7,8,11,15,17,20,26] [3,4,6,10,13,19,23,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,14,18,22,25,28,30],[3,5,7,12,14,18,22,27],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,12,16,21,24,27,31],[3,5,7,12,14,18,22,27],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,11,15,17,20,26],[3,5,7,12,14,18,22,27],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))
    (branch278 sh nf)

theorem branch280 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,11,13,18,20,25,26,29],[2,6,9,11,15,19,23,26],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,15,22,24,25,28,31],[0,11,13,18,20,25,26,29],[2,6,9,11,15,19,23,26],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[2,6,9,11,15,19,23,26],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[0,11,13,18,20,25,26,29],[2,6,9,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))

theorem branch281 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,12,16,19,23,27,30],[2,6,9,11,15,19,23,26],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,20,21,22,24,29,31],[1,7,12,16,19,23,27,30],[2,6,9,11,15,19,23,26],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,14,16,17,25,27],[1,7,12,16,19,23,27,30],[2,6,9,11,15,19,23,26],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[1,7,12,16,19,23,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch282 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,11,15,19,23,26],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,11,13,18,20,25,26,29] [1,7,12,16,19,23,27,30] [2,4,6,9,14,22,28,31] [3,5,8,10,15,17,21,24] (by decide +kernel)
    (branch280 sh nf)
    (branch281 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,10,15,17,21,24],[2,6,9,11,15,19,23,26],[2,4,8,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch283 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,16,24,27,28,31],[0,8,13,17,21,25,29,31],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,13,16,17,24,29,31] [1,9,12,14,15,21,26,30] [2,6,8,11,18,20,25,28] [3,5,7,10,19,22,23,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,13,16,17,24,29,31],[0,4,9,16,24,27,28,31],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch284 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,12,14,20,22,25,30],[0,8,13,17,21,25,29,31],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,20,23,24,29,31] [1,6,13,16,17,19,21,27] [2,8,10,14,15,18,22,30] [3,5,7,11,12,25,26,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch285 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,11,17,19,23,29],[0,8,13,17,21,25,29,31],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,6,13,18,25,26,28] [0,3,7,19,21,29,30,31] [5,8,10,12,15,16,22,24] [1,9,11,14,17,20,23,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch286 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,13,15,18,21,26],[0,8,13,17,21,25,29,31],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,13,16,17,24,29,31] [1,9,12,14,15,21,26,30] [2,6,8,11,18,20,25,28] [3,5,7,10,19,22,23,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,13,16,17,24,29,31],[3,7,10,13,15,18,21,26],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch287 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,17,21,25,29,31],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,24,27,28,31] [1,5,12,14,20,22,25,30] [2,6,8,11,17,19,23,29] [3,7,10,13,15,18,21,26] (by decide +kernel)
    (branch283 sh nf)
    (branch284 sh nf)
    (branch285 sh nf)
    (branch286 sh nf)

theorem branch288 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,12,17,21,25,29,31],[1,4,10,16,20,24,28,30],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,6,13,18,25,26,28] [0,3,7,19,21,29,30,31] [5,8,10,12,15,16,22,24] [1,9,11,14,17,20,23,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch289 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,11,15,18,20,23,27],[1,4,10,16,20,24,28,30],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,15,22,24,25,28,31],[1,5,11,15,18,20,23,27],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[1,5,11,15,18,20,23,27],[1,4,10,16,20,24,28,30]] (by decide +kernel)) (by decide +kernel))

theorem branch290 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,10,13,16,19,22,26],[1,4,10,16,20,24,28,30],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,12,15,17,21,23,24,31] [1,6,8,9,20,22,27,29] [2,5,7,13,16,19,26,30] [3,4,10,11,14,18,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,8,9,20,22,27,29],[2,8,10,13,16,19,22,26],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch291 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,6,9,14,24,28,30],[1,4,10,16,20,24,28,30],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[3,4,6,9,14,24,28,30],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch292 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,16,20,24,28,30],[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,12,17,21,25,29,31] [1,5,11,15,18,20,23,27] [2,8,10,13,16,19,22,26] [3,4,6,9,14,24,28,30] (by decide +kernel)
    (branch288 sh nf)
    (branch289 sh nf)
    (branch290 sh nf)
    (branch291 sh nf)

theorem branch293 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,13,18,22,27,30],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,7,12,14,18,22,27] [2,6,9,11,15,19,23,26] [0,8,13,17,21,25,29,31] [1,4,10,16,20,24,28,30] (by decide +kernel)
    (branch279 sh nf)
    (branch282 sh nf)
    (branch287 sh nf)
    (branch292 sh nf)

theorem branch294 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,17,21,25,28,31],[3,5,7,10,14,17,21,25],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,16,19,22,25,29] [1,8,11,13,17,21,26,28] [2,6,10,12,20,23,27,30] [3,4,7,9,14,18,24,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,15,16,19,22,25,29],[3,5,7,10,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,11,13,17,21,26,28],[3,5,7,10,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,10,12,20,23,27,30],[0,8,13,17,21,25,28,31],[3,5,7,10,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,7,9,14,18,24,31],[0,8,13,17,21,25,28,31],[3,5,7,10,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch295 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,12,16,20,24,27,30],[3,5,7,10,14,17,21,25],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,11,21,22,23,28,29] [1,9,10,15,16,18,20,27] [2,5,12,13,17,19,25,31] [3,4,6,8,14,24,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,21,22,23,28,29],[1,7,12,16,20,24,27,30],[3,5,7,10,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,9,10,15,16,18,20,27],[1,7,12,16,20,24,27,30],[3,5,7,10,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,12,13,17,19,25,31],[1,7,12,16,20,24,27,30],[3,5,7,10,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,8,14,24,26,30],[1,7,12,16,20,24,27,30],[3,5,7,10,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch296 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,14,18,22,26,29],[3,5,7,10,14,17,21,25],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,11,12,17,21,24,27,29] [1,6,13,18,22,26,28,31] [2,4,8,14,16,23,25,30] [3,5,7,9,10,15,19,20] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,11,12,17,21,24,27,29],[2,5,10,14,18,22,26,29],[3,5,7,10,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,13,18,22,26,28,31],[2,5,10,14,18,22,26,29],[3,5,7,10,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,8,14,16,23,25,30],[2,5,10,14,18,22,26,29],[3,5,7,10,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,9,10,15,19,20],[2,5,10,14,18,22,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch297 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F) (fe : F [3,4,5,6,7,8,9,10] = true)
    (h : Exclusions 8 F [[3,4,5,6,7,9,10,14],[3,4,6,9,11,15,19,23],[3,5,7,10,14,17,21,25],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,4,5,6,7,8,9,10] [2,15,16,18,23,24,25,27] [0,12,13,19,21,22,29,31] [1,11,14,17,20,26,28,30] (by decide +kernel)
    (force fe)
    (fun h => discard sh (shrink h [[2,15,16,18,23,24,25,27],[3,4,5,6,7,9,10,14]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,12,13,19,21,22,29,31],[3,4,5,6,7,9,10,14]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,11,14,17,20,26,28,30],[3,4,5,6,7,9,10,14]] (by decide +kernel)) (by decide +kernel))

theorem branch298 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F) (fe : F [3,4,5,6,7,8,9,10] = true)
    (h : Exclusions 8 F [[3,4,6,9,11,15,19,23],[3,5,7,10,14,17,21,25],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,11,16,21,23,26,29,30] [1,12,15,17,19,22,25,31] [2,8,13,18,20,24,27,28] [3,4,5,6,7,9,10,14] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,11,16,21,23,26,29,30],[3,4,6,9,11,15,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,12,15,17,19,22,25,31],[3,4,6,9,11,15,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,13,18,20,24,27,28],[3,4,6,9,11,15,19,23]] (by decide +kernel)) (by decide +kernel))
    (branch297 sh nf fe)

theorem branch299 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F) (fe : F [3,4,5,6,7,8,9,10] = true)
    (h : Exclusions 8 F [[3,5,7,10,14,17,21,25],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,13,17,21,25,28,31] [1,7,12,16,20,24,27,30] [2,5,10,14,18,22,26,29] [3,4,6,9,11,15,19,23] (by decide +kernel)
    (branch294 sh nf)
    (branch295 sh nf)
    (branch296 sh nf)
    (branch298 sh nf fe)

theorem branch300 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F) (fe : F [3,4,5,6,7,8,9,10] = true)
    (h : Exclusions 8 F [[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,12,16,20,23,26,29] [1,6,11,15,19,24,28,31] [2,4,8,13,18,22,27,30] [3,5,7,10,14,17,21,25] (by decide +kernel)
    (branch220 sh nf)
    (branch277 sh nf)
    (branch293 sh nf)
    (branch299 sh nf fe)

theorem branch301 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,8,15,19,22,25,29],[1,4,10,14,19,23,28,31],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,4,8,15,19,22,25,29],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[3,4,8,15,19,22,25,29],[1,4,10,14,19,23,28,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,4,10,14,19,23,28,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[3,4,8,15,19,22,25,29],[1,4,10,14,19,23,28,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch302 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,9,12,17,23,27,31],[1,4,10,14,19,23,28,31],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,7,9,12,17,23,27,31],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[1,7,9,12,17,23,27,31],[1,4,10,14,19,23,28,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,4,10,14,19,23,28,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[1,7,9,12,17,23,27,31],[1,4,10,14,19,23,28,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch303 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,14,19,23,28,31],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,10,14,18,21,26,30] [2,5,11,13,16,20,24,28] [3,4,8,15,19,22,25,29] [1,7,9,12,17,23,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch301 sh nf)
    (branch302 sh nf)

theorem branch304 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,13,16,18,26,29,31],[3,5,8,13,18,22,27,30],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,8,13,18,22,27,30],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,4,13,16,18,26,29,31],[3,5,8,13,18,22,27,30],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch305 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,13,18,22,27,30],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,13,16,18,26,29,31] [1,5,10,15,20,22,24,27] [2,6,8,12,19,21,23,28] [3,7,9,11,14,17,25,30] (by decide +kernel)
    (branch304 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch306 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,12,15,17,20,24,26],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,5,11,14,16,22,24,30] [0,7,10,12,17,20,25,31] [3,6,8,13,19,23,27,28] [2,4,9,15,18,21,26,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,10,12,17,20,25,31],[0,6,12,15,17,20,24,26],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,9,15,18,21,26,29],[0,6,12,15,17,20,24,26],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch307 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,11,14,17,21,23,28],[2,7,9,11,16,21,25,29],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,11,14,17,21,23,28],[2,7,9,11,16,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,4,11,14,17,21,23,28],[2,7,9,11,16,21,25,29],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[2,4,11,14,17,21,23,28],[2,7,9,11,16,21,25,29],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch308 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,8,15,19,25,27,31],[2,7,9,11,16,21,25,29],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,6,8,15,19,25,27,31],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,6,8,15,19,25,27,31],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch309 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,12,16,22,26,29],[2,7,9,11,16,21,25,29],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,12,16,22,26,29],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,5,9,12,16,22,26,29],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch310 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,10,13,18,20,24,30],[2,7,9,11,16,21,25,29],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,7,10,13,18,20,24,30],[2,7,9,11,16,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,7,10,13,18,20,24,30],[2,7,9,11,16,21,25,29],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,7,10,13,18,20,24,30],[2,7,9,11,16,21,25,29],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,7,10,13,18,20,24,30],[2,7,9,11,16,21,25,29],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch311 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,9,11,16,21,25,29],[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,11,14,17,21,23,28] [1,6,8,15,19,25,27,31] [3,5,9,12,16,22,26,29] [0,7,10,13,18,20,24,30] (by decide +kernel)
    (branch307 sh nf)
    (branch308 sh nf)
    (branch309 sh nf)
    (branch310 sh nf)

theorem branch312 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,10,16,19,23,26,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,10,14,19,23,28,31] [3,5,8,13,18,22,27,30] [0,6,12,15,17,20,24,26] [2,7,9,11,16,21,25,29] (by decide +kernel)
    (branch303 sh nf)
    (branch305 sh nf)
    (branch306 sh nf)
    (branch311 sh nf)

theorem branch313 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,16,19,23,26,29],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,8,15,17,22,25,30] [2,4,9,14,20,23,27,28] [1,5,10,13,18,19,26,29] [0,7,11,12,16,21,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,18,19,26,29],[1,4,10,16,19,23,26,29],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch314 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,11,16,18,21,24,28],[3,5,8,13,18,22,27,30],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,11,16,18,21,24,28],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,4,11,16,18,21,24,28],[3,5,8,13,18,22,27,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

end EightTree
end EMC.General
