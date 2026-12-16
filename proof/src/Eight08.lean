import Eight07

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch360 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,12,17,22,25,30],[1,3,8,15,21,25,28,30],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,5,17,18,23,27,30] [0,3,11,12,21,25,28,31] [2,8,10,14,19,20,22,26] [6,7,9,13,15,16,24,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch361 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,8,15,21,25,28,30],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,8,10,13,18,20,23,27] [0,4,7,15,19,24,29,31] [1,5,11,14,16,21,26,28] [2,6,9,12,17,22,25,30] (by decide +kernel)
    (branch357 sh nf)
    (branch358 sh nf)
    (branch359 sh nf)
    (branch360 sh nf)

theorem branch362 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,13,17,24,28,30],[0,5,9,12,18,24,29,31],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[2,4,7,13,17,24,28,30],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[2,4,7,13,17,24,28,30],[0,5,9,12,18,24,29,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch363 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,6,18,21,25,29,31],[0,5,9,12,18,24,29,31],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,3,6,18,21,25,29,31],[0,5,9,12,18,24,29,31],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,3,6,18,21,25,29,31],[0,5,9,12,18,24,29,31],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch364 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,15,19,22,27],[0,5,9,12,18,24,29,31],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[5,8,10,12,15,19,22,27],[0,5,9,12,18,24,29,31],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[5,8,10,12,15,19,22,27],[0,5,9,12,18,24,29,31],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch365 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,11,14,16,20,23,26],[0,5,9,12,18,24,29,31],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,9,11,14,16,20,23,26],[0,5,9,12,18,24,29,31],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,9,11,14,16,20,23,26],[0,5,9,12,18,24,29,31],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch366 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,12,18,24,29,31],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,7,13,17,24,28,30] [0,3,6,18,21,25,29,31] [5,8,10,12,15,19,22,27] [1,9,11,14,16,20,23,26] (by decide +kernel)
    (branch362 sh nf)
    (branch363 sh nf)
    (branch364 sh nf)
    (branch365 sh nf)

theorem branch367 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [4,7,10,14,16,19,22,26] [2,6,11,13,17,20,23,27] [1,3,8,15,21,25,28,30] [0,5,9,12,18,24,29,31] (by decide +kernel)
    (branch349 sh nf)
    (branch354 sh nf)
    (branch361 sh nf)
    (branch366 sh nf)

theorem branch368 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,8,12,18,23,28,31],[3,6,8,12,16,21,25,30],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,11,12,14,17,25,30] [1,6,7,9,20,22,23,27] [2,8,10,15,16,18,24,29] [3,4,13,19,21,26,28,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,11,12,14,17,25,30],[0,6,8,12,18,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,9,20,22,23,27],[0,6,8,12,18,23,28,31],[3,6,8,12,16,21,25,30],[1,6,11,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch369 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,14,19,22,26,29],[3,6,8,12,16,21,25,30],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[1,5,10,14,19,22,26,29],[3,6,8,12,16,21,25,30],[1,6,11,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch370 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,16,20,24,27,30],[3,6,8,12,16,21,25,30],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,6,8,12,16,21,25,30],[1,6,11,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch371 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,13,15,17,21,25],[3,6,8,12,16,21,25,30],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,7,11,13,15,17,21,25],[3,6,8,12,16,21,25,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch372 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,12,16,21,25,30],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,8,12,18,23,28,31] [1,5,10,14,19,22,26,29] [2,4,9,16,20,24,27,30] [3,7,11,13,15,17,21,25] (by decide +kernel)
    (branch368 sh nf)
    (branch369 sh nf)
    (branch370 sh nf)
    (branch371 sh nf)

theorem branch373 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,15,18,23,27,31],[0,4,11,15,20,24,28,31],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,5,15,23,27,29,30] [2,8,10,14,16,19,21,28] [6,9,11,12,13,17,20,24] [1,3,7,18,22,25,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch374 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,12,19,22,26,30],[0,4,11,15,20,24,28,31],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,7,12,13,22,29,30] [0,2,11,15,21,25,28,31] [5,8,10,14,16,18,19,23] [1,4,9,17,20,24,26,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,6,7,12,13,22,29,30],[2,5,10,12,19,22,26,30],[0,4,11,15,20,24,28,31],[1,6,11,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch375 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,11,14,16,20,25,28],[0,4,11,15,20,24,28,31],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,10,13,14,16,24,29] [1,4,9,18,21,23,27,28] [2,7,8,12,22,26,30,31] [3,5,11,15,17,19,20,25] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,13,14,16,24,29],[0,4,11,14,16,20,25,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,18,21,23,27,28],[0,4,11,14,16,20,25,28],[1,6,11,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,12,22,26,30,31],[0,4,11,14,16,20,25,28],[1,6,11,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,11,15,17,19,20,25],[0,4,11,14,16,20,25,28],[1,6,11,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch376 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,8,13,17,21,24,29],[0,4,11,15,20,24,28,31],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,11,13,15,21,22,31] [1,5,7,17,19,25,28,30] [2,4,9,14,20,23,27,29] [3,6,10,12,16,18,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,10,12,16,18,24,26],[3,7,8,13,17,21,24,29],[0,4,11,15,20,24,28,31],[1,6,11,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch377 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,11,15,20,24,28,31],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,6,9,15,18,23,27,31] [2,5,10,12,19,22,26,30] [0,4,11,14,16,20,25,28] [3,7,8,13,17,21,24,29] (by decide +kernel)
    (branch373 sh nf)
    (branch374 sh nf)
    (branch375 sh nf)
    (branch376 sh nf)

theorem branch378 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,13,17,20,23,27,31],[2,7,9,13,17,19,22,27],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,4,13,17,20,23,27,31],[2,7,9,13,17,19,22,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch379 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,15,19,22,25,29],[2,7,9,13,17,19,22,27],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,9,12,17,21,27,30] [1,4,10,14,19,23,24,31] [0,7,11,13,16,20,26,28] [2,6,8,15,18,22,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,14,19,23,24,31],[2,7,9,13,17,19,22,27],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,13,16,20,26,28],[1,5,10,15,19,22,25,29],[2,7,9,13,17,19,22,27],[1,6,11,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch380 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,12,16,21,26,30],[2,7,9,13,17,19,22,27],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,7,16,21,22,24,28] [1,10,11,13,14,15,23,26] [2,6,8,9,19,20,25,29] [3,4,12,17,18,27,30,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,7,16,21,22,24,28],[2,6,8,12,16,21,26,30],[2,7,9,13,17,19,22,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch381 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,11,14,18,24,28],[2,7,9,13,17,19,22,27],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,7,9,11,14,18,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch382 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,9,13,17,19,22,27],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,13,17,20,23,27,31] [1,5,10,15,19,22,25,29] [2,6,8,12,16,21,26,30] [3,7,9,11,14,18,24,28] (by decide +kernel)
    (branch378 sh nf)
    (branch379 sh nf)
    (branch380 sh nf)
    (branch381 sh nf)

theorem branch383 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,12,16,22,26,29],[1,5,10,14,18,23,26,29],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch384 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,11,18,21,25,28,31],[1,5,10,14,18,23,26,29],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,11,12,16,20,27,30] [0,5,10,14,18,21,24,31] [3,6,9,13,19,23,25,28] [2,7,8,15,17,22,26,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,10,14,18,21,24,31],[0,2,11,18,21,25,28,31],[1,6,11,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch385 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,13,15,17,20,24],[1,5,10,14,18,23,26,29],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,10,12,19,20,25,28] [2,4,11,13,16,22,27,30] [3,5,8,14,18,21,24,31] [1,6,9,15,17,23,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,10,12,19,20,25,28],[5,7,10,13,15,17,20,24],[1,5,10,14,18,23,26,29],[1,6,11,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch386 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,9,14,19,23,27,30],[1,5,10,14,18,23,26,29],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[1,4,9,14,19,23,27,30],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[1,4,9,14,19,23,27,30],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch387 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,14,18,23,26,29],[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,8,12,16,22,26,29] [0,2,11,18,21,25,28,31] [5,7,10,13,15,17,20,24] [1,4,9,14,19,23,27,30] (by decide +kernel)
    (branch383 sh nf)
    (branch384 sh nf)
    (branch385 sh nf)
    (branch386 sh nf)

theorem branch388 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,13,17,20,24,28],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,8,12,16,21,25,30] [0,4,11,15,20,24,28,31] [2,7,9,13,17,19,22,27] [1,5,10,14,18,23,26,29] (by decide +kernel)
    (branch372 sh nf)
    (branch377 sh nf)
    (branch382 sh nf)
    (branch387 sh nf)

theorem branch389 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,13,16,20,26,31],[0,4,8,14,19,23,26,31],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,8,13,16,21,25,31] [1,4,10,14,18,22,27,28] [2,7,11,12,19,23,24,29] [0,6,9,15,17,20,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,5,8,13,16,21,25,31],[0,4,8,14,19,23,26,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,14,18,22,27,28],[3,7,11,13,16,20,26,31],[0,4,8,14,19,23,26,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,11,12,19,23,24,29],[3,7,11,13,16,20,26,31],[0,4,8,14,19,23,26,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,15,17,20,26,30],[0,4,8,14,19,23,26,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch390 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,12,19,22,27,28],[0,4,8,14,19,23,26,31],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,11,12,16,23,26,31] [1,6,10,14,18,22,24,28] [3,7,9,15,17,20,27,30] [0,4,8,13,19,21,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,11,12,16,23,26,31],[2,4,8,12,19,22,27,28],[0,4,8,14,19,23,26,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,10,14,18,22,24,28],[2,4,8,12,19,22,27,28],[0,4,8,14,19,23,26,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,7,9,15,17,20,27,30],[2,4,8,12,19,22,27,28],[0,4,8,14,19,23,26,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,8,13,19,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch391 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,15,18,21,24,29],[0,4,8,14,19,23,26,31],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,7,11,13,19,22,26,30] [1,4,8,14,16,21,25,29] [0,5,9,12,18,23,27,28] [3,6,10,15,17,20,24,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,7,11,13,19,22,26,30],[1,5,10,15,18,21,24,29],[0,4,8,14,19,23,26,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,8,14,16,21,25,29],[0,4,8,14,19,23,26,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,12,18,23,27,28],[1,5,10,15,18,21,24,29],[0,4,8,14,19,23,26,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,10,15,17,20,24,31],[1,5,10,15,18,21,24,29],[0,4,8,14,19,23,26,31]] (by decide +kernel)) (by decide +kernel))

theorem branch392 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,9,14,17,23,25,30],[0,4,8,14,19,23,26,31],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,6,11,15,17,21,25,28] [0,4,8,12,18,22,26,30] [3,5,10,13,19,23,27,29] [1,7,9,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,6,11,15,17,21,25,28],[0,6,9,14,17,23,25,30],[0,4,8,14,19,23,26,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,8,12,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,10,13,19,23,27,29],[0,6,9,14,17,23,25,30],[0,4,8,14,19,23,26,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,14,16,20,24,31],[0,6,9,14,17,23,25,30],[0,4,8,14,19,23,26,31]] (by decide +kernel)) (by decide +kernel))

theorem branch393 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,8,14,19,23,26,31],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,7,11,13,16,20,26,31] [2,4,8,12,19,22,27,28] [1,5,10,15,18,21,24,29] [0,6,9,14,17,23,25,30] (by decide +kernel)
    (branch389 sh nf)
    (branch390 sh nf)
    (branch391 sh nf)
    (branch392 sh nf)

theorem branch394 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,14,19,23,27,30],[2,7,11,13,16,20,25,29],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,9,12,18,26,28,31] [1,4,8,11,21,24,29,30] [2,7,10,13,17,19,25,27] [3,5,14,15,16,20,22,23] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch395 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,13,18,22,26,31],[2,7,11,13,16,20,25,29],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,9,12,18,26,28,31] [1,4,8,11,21,24,29,30] [2,7,10,13,17,19,25,27] [3,5,14,15,16,20,22,23] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch396 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,11,15,16,20,24,29],[2,7,11,13,16,20,25,29],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,10,14,18,21,26,31] [2,5,11,12,16,20,25,29] [3,4,8,15,19,23,24,28] [1,7,9,13,17,22,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,14,18,21,26,31],[0,6,11,15,16,20,24,29],[2,7,11,13,16,20,25,29],[0,4,8,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,11,12,16,20,25,29],[0,6,11,15,16,20,24,29],[0,4,8,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,15,19,23,24,28],[0,6,11,15,16,20,24,29],[2,7,11,13,16,20,25,29],[0,4,8,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,17,22,27,30],[0,6,11,15,16,20,24,29],[2,7,11,13,16,20,25,29],[0,4,8,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch397 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,9,12,17,21,25,28],[2,7,11,13,16,20,25,29],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch398 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,11,13,16,20,25,29],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,10,14,19,23,27,30] [3,5,8,13,18,22,26,31] [0,6,11,15,16,20,24,29] [2,7,9,12,17,21,25,28] (by decide +kernel)
    (branch394 sh nf)
    (branch395 sh nf)
    (branch396 sh nf)
    (branch397 sh nf)

theorem branch399 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,11,15,17,20,24,29],[1,5,10,15,18,21,24,28],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,9,14,19,21,27,28] [0,5,8,15,17,20,24,30] [2,7,10,12,16,22,26,29] [1,4,11,13,18,23,25,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,6,9,14,19,21,27,28],[0,4,11,15,17,20,24,29],[1,5,10,15,18,21,24,28],[0,4,8,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,8,15,17,20,24,30],[0,4,11,15,17,20,24,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,10,12,16,22,26,29],[0,4,11,15,17,20,24,29],[1,5,10,15,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,11,13,18,23,25,31],[0,4,11,15,17,20,24,29],[1,5,10,15,18,21,24,28],[0,4,8,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch400 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,10,14,16,21,25,27],[1,5,10,15,18,21,24,28],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[1,5,10,15,18,21,24,28],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[2,7,10,14,16,21,25,27],[1,5,10,15,18,21,24,28],[0,4,8,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch401 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,12,19,23,26,30],[1,5,10,15,18,21,24,28],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[3,5,8,12,19,23,26,30],[1,5,10,15,18,21,24,28],[0,4,8,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,12,17,22,24,30],[1,5,10,15,18,21,24,28],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch402 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,13,18,22,28,31],[1,5,10,15,18,21,24,28],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,9,13,19,22,27,28] [3,4,10,14,16,23,25,30] [2,5,11,12,18,21,24,29] [1,7,8,15,17,20,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch403 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,15,18,21,24,28],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,11,15,17,20,24,29] [2,7,10,14,16,21,25,27] [3,5,8,12,19,23,26,30] [1,6,9,13,18,22,28,31] (by decide +kernel)
    (branch399 sh nf)
    (branch400 sh nf)
    (branch401 sh nf)
    (branch402 sh nf)

theorem branch404 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,10,13,16,22,26,30],[3,6,9,12,17,22,27,30],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,11,13,16,21,24,28] [2,7,10,12,17,20,25,29] [1,4,8,15,18,22,26,30] [0,5,9,14,19,23,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,8,15,18,22,26,30],[0,7,10,13,16,22,26,30],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

end EightTree
end EMC.General
