import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch329 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,17,20,24,28,30],[0,3,13,20,24,27,29,31],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,12,15,17,21,22,27] [4,6,9,11,13,18,28,30] [0,5,10,16,19,20,24,31] [1,3,8,14,23,25,26,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,10,16,19,20,24,31],[0,5,9,17,20,24,28,30],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch330 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,6,12,21,25,29,31],[0,3,13,20,24,27,29,31],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,10,17,20,26,27,31] [1,4,9,12,18,21,28,29] [5,6,8,11,15,19,23,30] [2,3,13,14,16,22,24,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,12,18,21,28,29],[1,3,6,12,21,25,29,31],[0,3,13,20,24,27,29,31],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch331 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,17,20,24,26,31],[2,8,11,14,16,19,23,26],[0,3,13,20,24,27,29,31],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,14,23,28,30,31] [1,9,12,13,16,22,24,26] [2,7,8,10,15,17,25,27] [3,4,6,18,19,20,21,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,10,15,17,25,27],[0,8,12,17,20,24,26,31],[2,8,11,14,16,19,23,26],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch332 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,11,14,16,19,23,26],[0,3,13,20,24,27,29,31],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,12,17,20,24,26,31] [1,4,11,15,19,21,25,28] [2,6,9,13,16,18,22,29] [3,5,7,10,14,23,27,30] (by decide +kernel)
    (branch331 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch333 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,17,22,25,27,29],[4,7,10,13,15,18,22,27],[0,3,13,20,24,27,29,31],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[0,7,11,17,22,25,27,29],[4,7,10,13,15,18,22,27],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch334 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,10,13,15,18,22,27],[0,3,13,20,24,27,29,31],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,17,22,25,27,29] [1,5,12,16,19,21,24,26] [2,6,9,13,15,18,23,30] [3,4,8,10,14,20,28,31] (by decide +kernel)
    (branch333 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch335 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,13,20,24,27,29,31],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,9,17,20,24,28,30] [1,3,6,12,21,25,29,31] [2,8,11,14,16,19,23,26] [4,7,10,13,15,18,22,27] (by decide +kernel)
    (branch329 sh nf)
    (branch330 sh nf)
    (branch332 sh nf)
    (branch334 sh nf)

theorem branch336 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,13,15,17,18,20,24],[0,3,16,20,23,25,28,31],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,4,12,16,17,21,23,28],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,6,13,15,17,18,20,24],[0,3,16,20,23,25,28,31],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch337 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,16,20,23,25,28,31],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,10,11,23,26,27,30] [1,4,5,12,22,25,29,31] [2,8,9,14,16,19,21,28] [3,6,13,15,17,18,20,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch336 sh nf)

theorem branch338 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,11,17,19,24,29],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,16,18,19,21,23],[2,5,8,11,17,19,24,29],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[2,5,8,11,17,19,24,29],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch339 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,12,14,21,27,30],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,10,11,16,17,27,29],[1,6,9,12,14,21,27,30],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,12,22,23,28,30,31],[1,6,9,12,14,21,27,30],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,14,18,19,21,25],[1,6,9,12,14,21,27,30],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[1,6,9,12,14,21,27,30],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch340 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,10,13,15,18,22,26],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,12,15,17,21,23,24,31] [1,6,8,9,20,22,27,29] [2,5,7,13,16,19,26,30] [3,4,10,11,14,18,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,8,9,20,22,27,29],[4,7,10,13,15,18,22,26],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,11,14,18,25,28],[4,7,10,13,15,18,22,26],[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch341 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,16,17,21,23,28],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,16,20,23,25,28,31] [2,5,8,11,17,19,24,29] [1,6,9,12,14,21,27,30] [4,7,10,13,15,18,22,26] (by decide +kernel)
    (branch337 sh nf)
    (branch338 sh nf)
    (branch339 sh nf)
    (branch340 sh nf)

theorem branch342 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,12,20,24,28,29,31],[2,6,8,10,15,19,25,30],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[2,6,8,10,15,19,25,30],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[0,3,12,20,24,28,29,31],[2,6,8,10,15,19,25,30],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch343 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,11,14,17,19,22,26],[2,6,8,10,15,19,25,30],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,10,17,22,25,27,29] [1,5,12,15,19,21,24,26] [2,6,9,13,16,18,20,31] [3,4,7,11,14,23,28,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,10,17,22,25,27,29],[2,7,11,14,17,19,22,26],[2,6,8,10,15,19,25,30],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,12,15,19,21,24,26],[2,7,11,14,17,19,22,26],[2,6,8,10,15,19,25,30],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch344 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,10,15,19,25,30],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,12,20,24,28,29,31] [1,5,8,10,16,23,27,30] [2,7,11,14,17,19,22,26] [4,6,9,13,15,18,21,25] (by decide +kernel)
    (branch342 sh nf)
    (fun h => discard sh (shrink h [[1,5,8,10,16,23,27,30],[2,6,8,10,15,19,25,30],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (branch343 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch345 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,13,18,22,25,29,31],[5,7,9,11,14,18,22,26],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,18,22,27,30,31] [1,5,12,14,16,23,26,28] [2,6,8,11,17,21,25,29] [3,7,10,13,15,19,20,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch346 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,11,16,19,21,24,28],[5,7,9,11,14,18,22,26],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[1,4,11,16,19,21,24,28],[5,7,9,11,14,18,22,26],[2,4,7,13,18,22,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[1,4,11,16,19,21,24,28],[5,7,9,11,14,18,22,26],[2,4,7,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch347 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,12,15,20,23,27],[5,7,9,11,14,18,22,26],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,10,18,24,26,29,30] [1,4,12,17,20,23,25,31] [2,6,7,11,13,15,22,28] [3,5,9,14,16,19,21,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,10,18,24,26,29,30],[2,6,9,12,15,20,23,27],[5,7,9,11,14,18,22,26],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,7,11,13,15,22,28],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch348 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,10,14,17,26,30],[5,7,9,11,14,18,22,26],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[3,5,8,10,14,17,26,30],[2,4,7,13,18,22,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch349 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,9,11,14,18,22,26],[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,18,22,25,29,31] [1,4,11,16,19,21,24,28] [2,6,9,12,15,20,23,27] [3,5,8,10,14,17,26,30] (by decide +kernel)
    (branch345 sh nf)
    (branch346 sh nf)
    (branch347 sh nf)
    (branch348 sh nf)

theorem branch350 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,13,18,22,27,30],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,13,20,24,27,29,31] [1,4,12,16,17,21,23,28] [2,6,8,10,15,19,25,30] [5,7,9,11,14,18,22,26] (by decide +kernel)
    (branch335 sh nf)
    (branch341 sh nf)
    (branch344 sh nf)
    (branch349 sh nf)

end Tree37
end EMC.General
