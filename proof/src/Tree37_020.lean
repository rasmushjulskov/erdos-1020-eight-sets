import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch473 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,12,16,19,23,25,29],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,10,12,18,19,28,31] [1,7,13,15,16,21,23,24] [2,5,8,14,20,25,27,30] [3,4,6,11,17,22,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,10,12,18,19,28,31],[1,6,12,16,19,23,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,13,15,16,21,23,24],[1,6,12,16,19,23,25,29],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,8,14,20,25,27,30],[1,6,12,16,19,23,25,29],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,11,17,22,26,29],[1,6,12,16,19,23,25,29],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch474 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,14,18,22,27,30],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,12,16,18,22,24,31] [1,7,11,13,19,20,26,30] [2,6,8,10,14,21,27,29] [3,4,5,15,17,23,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,12,16,18,22,24,31],[2,5,10,14,18,22,27,30],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,11,13,19,20,26,30],[2,5,10,14,18,22,27,30],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,10,14,21,27,29],[2,5,10,14,18,22,27,30],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,15,17,23,25,28],[2,5,10,14,18,22,27,30],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch475 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,9,13,20,24,31],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,13,16,20,25,27,28] [1,6,12,14,22,24,29,31] [2,7,8,17,19,21,26,30] [3,4,9,10,11,15,18,23] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,13,16,20,25,27,28],[3,4,7,9,13,20,24,31],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,12,14,22,24,29,31],[3,4,7,9,13,20,24,31],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,17,19,21,26,30],[3,4,7,9,13,20,24,31],[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,9,10,11,15,18,23],[3,4,7,9,13,20,24,31],[0,8,13,17,21,24,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch476 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,17,21,24,28,31],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,6,12,16,19,23,25,29] [0,8,11,15,17,21,26,28] [2,5,10,14,18,22,27,30] [3,4,7,9,13,20,24,31] (by decide +kernel)
    (branch473 sh nf)
    (fun h => discard sh (shrink h [[0,8,11,15,17,21,26,28],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (branch474 sh nf)
    (branch475 sh nf)

theorem branch477 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,16,20,23,27,31],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,12,13,16,20,26,28] [1,8,11,14,17,21,22,25] [2,4,7,19,23,27,29,31] [3,5,6,9,15,18,24,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,10,12,13,16,20,26,28],[0,8,12,16,20,23,27,31],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,11,14,17,21,22,25],[0,8,12,16,20,23,27,31],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,7,19,23,27,29,31],[0,8,12,16,20,23,27,31],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,6,9,15,18,24,30],[0,8,12,16,20,23,27,31],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch478 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,14,18,21,24,28],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,10,15,21,24,26,28] [1,6,9,12,18,22,23,25] [2,4,11,16,17,27,30,31] [3,5,7,13,14,19,20,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,10,15,21,24,26,28],[1,6,11,14,18,21,24,28],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,12,18,22,23,25],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,11,16,17,27,30,31],[1,6,11,14,18,21,24,28],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,13,14,19,20,29],[1,6,11,14,18,21,24,28],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch479 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,13,17,22,26,29],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,16,18,19,25,29,30] [1,5,8,13,23,24,27,31] [2,4,9,14,17,21,26,28] [3,7,10,11,12,15,20,22] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,16,18,19,25,29,30],[2,5,9,13,17,22,26,29],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,8,13,23,24,27,31],[2,5,9,13,17,22,26,29],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,9,14,17,21,26,28],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,7,10,11,12,15,20,22],[2,5,9,13,17,22,26,29],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch480 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,10,15,19,25,30],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,19,24,29,30,31] [1,4,14,15,18,23,25,28] [2,5,12,16,17,20,26,27] [3,6,8,10,11,13,21,22] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,19,24,29,30,31],[3,4,7,10,15,19,25,30],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,14,15,18,23,25,28],[3,4,7,10,15,19,25,30],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,12,16,17,20,26,27],[3,4,7,10,15,19,25,30],[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,10,11,13,21,22],[3,4,7,10,15,19,25,30],[1,7,11,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch481 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,15,19,23,27,30],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,12,16,20,23,27,31] [1,6,11,14,18,21,24,28] [2,5,9,13,17,22,26,29] [3,4,7,10,15,19,25,30] (by decide +kernel)
    (branch477 sh nf)
    (branch478 sh nf)
    (branch479 sh nf)
    (branch480 sh nf)

theorem branch482 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,14,17,21,24,27,31],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,13,15,18,23,24,31] [1,5,11,17,21,25,28,29] [2,6,9,12,14,16,20,30] [3,4,7,10,19,22,26,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,13,15,18,23,24,31],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,17,21,25,28,29],[0,9,14,17,21,24,27,31],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,9,12,14,16,20,30],[0,9,14,17,21,24,27,31],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,7,10,19,22,26,27],[0,9,14,17,21,24,27,31],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch483 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,14,17,20,24,27,30],[1,8,12,15,18,22,26,30],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,9,14,17,20,24,27,30],[1,8,12,15,18,22,26,30],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,9,14,17,20,24,27,30],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,9,14,17,20,24,27,30],[1,8,12,15,18,22,26,30],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch484 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,12,15,18,22,26,30],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,14,17,20,24,27,30] [1,6,11,12,16,23,25,31] [2,4,8,15,19,21,26,28] [3,5,7,10,13,18,22,29] (by decide +kernel)
    (branch483 sh nf)
    (fun h => discard sh (shrink h [[1,6,11,12,16,23,25,31],[1,8,12,15,18,22,26,30],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,8,15,19,21,26,28],[1,8,12,15,18,22,26,30],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,10,13,18,22,29],[1,8,12,15,18,22,26,30],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch485 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,11,16,19,23,28],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,13,14,20,21,24,27,31] [1,10,16,17,18,19,23,25] [2,5,6,11,12,15,28,29] [3,4,7,8,9,22,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,13,14,20,21,24,27,31],[2,5,7,11,16,19,23,28],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,10,16,17,18,19,23,25],[2,5,7,11,16,19,23,28],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,6,11,12,15,28,29],[2,5,7,11,16,19,23,28],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,7,8,9,22,26,30],[2,5,7,11,16,19,23,28],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch486 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,6,10,13,20,25,29],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,20,23,26,30,31] [1,9,13,17,21,25,27,28] [2,6,8,12,16,18,24,29] [3,5,7,10,14,15,19,22] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,20,23,26,30,31],[3,4,6,10,13,20,25,29],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,9,13,17,21,25,27,28],[3,4,6,10,13,20,25,29],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,12,16,18,24,29],[3,4,6,10,13,20,25,29],[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,10,14,15,19,22],[3,4,6,10,13,20,25,29],[2,5,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch487 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,14,18,22,25,29],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,14,17,21,24,27,31] [1,8,12,15,18,22,26,30] [2,5,7,11,16,19,23,28] [3,4,6,10,13,20,25,29] (by decide +kernel)
    (branch482 sh nf)
    (branch484 sh nf)
    (branch485 sh nf)
    (branch486 sh nf)

theorem branch488 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F) (fe : F [3,4,5,6,7,8,9,10] = true)
    (h : Exclusions 8 F [[3,4,5,8,10,12,16,21],[3,4,6,9,12,16,20,26],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,5,6,7,8,9,10] [0,12,15,17,20,23,27,30] [1,11,16,24,25,26,28,31] [2,13,14,18,19,21,22,29] (by decide +kernel)
    (force fe)
    (fun h => discard sh (shrink h [[0,12,15,17,20,23,27,30],[3,4,5,8,10,12,16,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,11,16,24,25,26,28,31],[3,4,5,8,10,12,16,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,13,14,18,19,21,22,29],[3,4,5,8,10,12,16,21]] (by decide +kernel)) (by decide +kernel))

theorem branch489 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F) (fe : F [3,4,5,6,7,8,9,10] = true)
    (h : Exclusions 8 F [[3,4,6,9,12,16,20,26],[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,14,19,22,25,27,31] [1,7,13,18,20,24,29,30] [2,6,11,15,17,23,26,28] [3,4,5,8,10,12,16,21] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,14,19,22,25,27,31],[3,4,6,9,12,16,20,26],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,13,18,20,24,29,30],[3,4,6,9,12,16,20,26],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,11,15,17,23,26,28],[3,4,6,9,12,16,20,26],[3,5,8,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (branch488 sh nf fe)

theorem branch490 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F) (fe : F [3,4,5,6,7,8,9,10] = true)
    (h : Exclusions 8 F [[3,5,8,11,14,17,21,25],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,13,17,21,24,28,31] [1,7,11,15,19,23,27,30] [2,5,10,14,18,22,25,29] [3,4,6,9,12,16,20,26] (by decide +kernel)
    (branch476 sh nf)
    (branch481 sh nf)
    (branch487 sh nf)
    (branch489 sh nf fe)

end Tree37
end EMC.General
