import Eight09

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch450 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,16,20,25,28,30],[2,6,9,11,14,18,23,29],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,14,16,17,25,27],[1,6,11,16,20,25,28,30],[2,6,9,11,14,18,23,29],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[1,6,11,16,20,25,28,30]] (by decide +kernel)) (by decide +kernel))

theorem branch451 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,11,14,18,23,29],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,13,18,23,27,29,31] [1,6,11,16,20,25,28,30] [2,5,7,12,15,19,22,26] [3,4,9,10,14,17,21,24] (by decide +kernel)
    (branch449 sh nf)
    (branch450 sh nf)
    (fun h => discard sh (shrink h [[2,5,7,12,15,19,22,26],[2,6,9,11,14,18,23,29],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch452 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,19,23,27,29,31],[3,5,8,10,15,19,24,28],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[3,5,8,10,15,19,24,28],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch453 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,16,22,25,28,30],[3,5,8,10,15,19,24,28],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[1,6,10,16,22,25,28,30]] (by decide +kernel)) (by decide +kernel))

theorem branch454 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,10,15,19,24,28],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,12,19,23,27,29,31] [1,6,10,16,22,25,28,30] [2,5,7,13,15,18,21,26] [3,4,9,11,14,17,20,24] (by decide +kernel)
    (branch452 sh nf)
    (branch453 sh nf)
    (fun h => discard sh (shrink h [[2,5,7,13,15,18,21,26],[3,5,8,10,15,19,24,28],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch455 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,13,17,21,25,27,31] [1,4,12,16,20,22,26,30] [2,6,9,11,14,18,23,29] [3,5,8,10,15,19,24,28] (by decide +kernel)
    (branch439 sh nf)
    (branch448 sh nf)
    (branch451 sh nf)
    (branch454 sh nf)

theorem branch456 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,12,20,24,28,30],[0,3,11,17,22,26,30,31],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,8,13,16,21,25,31] [1,4,10,14,18,22,27,28] [2,7,11,12,19,23,24,29] [0,6,9,15,17,20,26,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,15,17,20,26,30],[0,5,9,12,20,24,28,30],[0,3,11,17,22,26,30,31],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch457 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,6,11,21,25,29,31],[0,3,11,17,22,26,30,31],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,8,13,16,21,25,31] [1,4,10,14,18,22,27,28] [2,7,11,12,19,23,24,29] [0,6,9,15,17,20,26,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,15,17,20,26,30],[1,3,6,11,21,25,29,31],[1,5,11,15,18,21,25,30]] (by decide +kernel)) (by decide +kernel))

theorem branch458 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,10,14,16,19,23,27],[0,3,11,17,22,26,30,31],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,6,8,15,17,22,26,29] [3,7,10,12,16,21,24,30] [2,4,9,14,18,20,25,28] [0,5,11,13,19,23,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch459 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,13,15,17,18,22,26],[0,3,11,17,22,26,30,31],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,9,13,19,21,24,28] [3,6,10,14,16,20,25,29] [1,4,8,12,18,23,27,30] [0,7,11,15,17,22,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,8,12,18,23,27,30],[2,7,13,15,17,18,22,26],[0,3,11,17,22,26,30,31],[1,5,11,15,18,21,25,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch460 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,11,17,22,26,30,31],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,9,12,20,24,28,30] [1,3,6,11,21,25,29,31] [4,8,10,14,16,19,23,27] [2,7,13,15,17,18,22,26] (by decide +kernel)
    (branch456 sh nf)
    (branch457 sh nf)
    (branch458 sh nf)
    (branch459 sh nf)

theorem branch461 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,11,13,16,18,22,26],[1,5,8,12,18,21,25,29],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[4,8,11,13,16,18,22,26],[1,5,8,12,18,21,25,29],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[4,8,11,13,16,18,22,26],[1,5,8,12,18,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,24,25,26],[4,8,11,13,16,18,22,26],[1,5,8,12,18,21,25,29],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[4,8,11,13,16,18,22,26],[1,5,8,12,18,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch462 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,12,20,23,25,28,31],[1,5,8,12,18,21,25,29],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[0,3,12,20,23,25,28,31],[1,5,8,12,18,21,25,29],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[0,3,12,20,23,25,28,31],[1,5,8,12,18,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,24,25,26],[0,3,12,20,23,25,28,31],[1,5,8,12,18,21,25,29],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[0,3,12,20,23,25,28,31],[1,5,8,12,18,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch463 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,12,18,21,25,29],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,7,10,14,17,19,21,27] [1,5,6,9,15,24,29,30] [4,8,11,13,16,18,22,26] [0,3,12,20,23,25,28,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,7,10,14,17,19,21,27],[1,5,8,12,18,21,25,29],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,6,9,15,24,29,30],[1,5,8,12,18,21,25,29],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (branch461 sh nf)
    (branch462 sh nf)

theorem branch464 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,14,16,20,23,27,29],[2,6,10,14,16,20,23,28],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,7,10,13,18,21,22,25] [2,5,6,11,15,26,29,30] [4,8,9,12,16,19,20,27] [0,3,14,17,23,24,28,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch465 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,12,18,25,30,31],[2,6,10,14,16,20,23,28],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[1,4,7,12,18,25,30,31],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch466 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,13,15,21,22,26],[2,6,10,14,16,20,23,28],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,12,15,17,21,23,24,31] [1,6,8,9,20,22,27,29] [2,5,7,13,16,19,26,30] [3,4,10,11,14,18,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,8,9,20,22,27,29],[2,6,8,13,15,21,22,26],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,7,13,16,19,26,30],[2,6,8,13,15,21,22,26],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,11,14,18,25,28],[2,6,8,13,15,21,22,26],[2,6,10,14,16,20,23,28],[1,5,11,15,18,21,25,30]] (by decide +kernel)) (by decide +kernel))

theorem branch467 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,11,17,19,24,28],[2,6,10,14,16,20,23,28],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [5,6,8,14,16,18,19,24] [1,4,9,10,15,23,28,29] [0,3,17,21,25,26,30,31] [2,7,11,12,13,20,22,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,10,15,23,28,29],[3,5,9,11,17,19,24,28],[2,6,10,14,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,11,12,13,20,22,27],[3,5,9,11,17,19,24,28],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch468 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,14,16,20,23,28],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,10,14,16,20,23,27,29] [1,4,7,12,18,25,30,31] [2,6,8,13,15,21,22,26] [3,5,9,11,17,19,24,28] (by decide +kernel)
    (branch464 sh nf)
    (branch465 sh nf)
    (branch466 sh nf)
    (branch467 sh nf)

theorem branch469 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,17,21,24,27,29],[4,7,9,13,15,19,24,27],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [4,6,8,10,15,20,26,30] [0,5,13,17,18,23,25,28] [2,7,9,14,16,19,22,29] [1,3,11,12,21,24,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,13,17,18,23,25,28],[4,7,9,13,15,19,24,27],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch470 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,11,19,25,30,31],[4,7,9,13,15,19,24,27],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[1,4,7,11,19,25,30,31],[4,7,9,13,15,19,24,27],[1,5,11,15,18,21,25,30]] (by decide +kernel)) (by decide +kernel))

theorem branch471 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,14,16,18,22,26],[4,7,9,13,15,19,24,27],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,5,17,18,27,29,31] [2,8,10,12,13,16,23,25] [0,9,14,19,20,21,22,24] [3,6,7,11,15,26,28,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,12,13,16,23,25],[2,6,10,14,16,18,22,26],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,9,14,19,20,21,22,24],[2,6,10,14,16,18,22,26],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch472 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,12,15,20,23,28],[4,7,9,13,15,19,24,27],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[3,5,9,12,15,20,23,28],[4,7,9,13,15,19,24,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch473 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,9,13,15,19,24,27],[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,13,17,21,24,27,29] [1,4,7,11,19,25,30,31] [2,6,10,14,16,18,22,26] [3,5,9,12,15,20,23,28] (by decide +kernel)
    (branch469 sh nf)
    (branch470 sh nf)
    (branch471 sh nf)
    (branch472 sh nf)

theorem branch474 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,11,15,18,21,25,30],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,3,11,17,22,26,30,31] [1,5,8,12,18,21,25,29] [2,6,10,14,16,20,23,28] [4,7,9,13,15,19,24,27] (by decide +kernel)
    (branch460 sh nf)
    (branch463 sh nf)
    (branch468 sh nf)
    (branch473 sh nf)

theorem branch475 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,13,16,21,25,28],[2,6,10,14,18,22,24,28],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,9,16,20,24,27,29] [1,5,13,14,15,21,25,30] [2,6,10,12,17,18,22,31] [3,4,7,11,19,23,26,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,10,12,17,18,22,31],[2,5,10,13,16,21,25,28],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch476 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,15,19,22,26,30],[2,6,10,14,18,22,24,28],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,10,13,17,21,25,28] [1,7,8,12,16,22,26,30] [2,4,11,15,18,20,24,29] [0,6,9,14,19,23,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch477 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,11,14,18,23,27,31],[2,6,10,14,18,22,24,28],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,8,15,17,22,26,29] [3,7,10,14,16,20,25,31] [2,4,11,13,18,21,24,28] [1,5,9,12,19,23,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,8,15,17,22,26,29],[2,6,10,14,18,22,24,28],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch478 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,12,17,20,24,29],[2,6,10,14,18,22,24,28],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,6,7,12,13,22,29,30] [0,3,11,15,21,25,28,31] [5,8,10,14,16,18,19,23] [1,4,9,17,20,24,26,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch479 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,14,18,22,24,28],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,10,13,16,21,25,28] [1,4,8,15,19,22,26,30] [0,6,11,14,18,23,27,31] [3,7,9,12,17,20,24,29] (by decide +kernel)
    (branch475 sh nf)
    (branch476 sh nf)
    (branch477 sh nf)
    (branch478 sh nf)

theorem branch480 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,11,14,17,20,26,31],[0,4,9,15,19,23,26,30],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,7,10,15,17,21,25,28] [1,6,8,13,16,20,24,30] [0,4,9,12,18,23,27,31] [3,5,11,14,19,22,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,7,10,15,17,21,25,28],[1,5,11,14,17,20,26,31],[0,4,9,15,19,23,26,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,8,13,16,20,24,30],[0,4,9,15,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,9,12,18,23,27,31],[1,5,11,14,17,20,26,31],[0,4,9,15,19,23,26,30],[0,4,8,14,22,26,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch481 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,12,19,21,25,30],[0,4,9,15,19,23,26,30],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[2,6,9,12,19,21,25,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[2,6,9,12,19,21,25,30],[0,4,9,15,19,23,26,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[2,6,9,12,19,21,25,30],[0,4,9,15,19,23,26,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch482 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,15,18,22,24,28],[0,4,9,15,19,23,26,30],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[3,7,10,15,18,22,24,28],[0,4,9,15,19,23,26,30],[0,4,8,14,22,26,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[3,7,10,15,18,22,24,28],[0,4,9,15,19,23,26,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch483 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,15,19,23,26,30],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,5,11,14,17,20,26,31] [0,4,8,13,16,23,27,29] [2,6,9,12,19,21,25,30] [3,7,10,15,18,22,24,28] (by decide +kernel)
    (branch480 sh nf)
    (fun h => discard sh (shrink h [[0,4,8,13,16,23,27,29],[0,4,9,15,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch481 sh nf)
    (branch482 sh nf)

theorem branch484 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,12,16,23,27,31],[1,5,8,12,17,21,27,31],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,4,9,12,16,23,27,31],[1,5,8,12,17,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,4,9,12,16,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,4,9,12,16,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,4,9,12,16,23,27,31],[1,5,8,12,17,21,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch485 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,11,14,19,22,24,28],[1,5,8,12,17,21,27,31],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,6,11,14,19,22,24,28],[1,5,8,12,17,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,6,11,14,19,22,24,28],[1,5,8,12,17,21,27,31],[0,4,8,14,22,26,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch486 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,10,15,18,21,25,29],[1,5,8,12,17,21,27,31],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,8,13,16,21,25,31] [1,4,10,14,18,22,27,28] [2,7,11,12,19,23,24,29] [0,6,9,15,17,20,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,5,8,13,16,21,25,31],[1,8,10,15,18,21,25,29],[1,5,8,12,17,21,27,31],[0,4,8,14,22,26,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,14,18,22,27,28],[1,8,10,15,18,21,25,29],[1,5,8,12,17,21,27,31],[0,4,8,14,22,26,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,15,17,20,26,30],[1,5,8,12,17,21,27,31],[0,4,8,14,22,26,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch487 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,12,17,21,27,31],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,7,13,17,20,26,30] [0,4,9,12,16,23,27,31] [3,6,11,14,19,22,24,28] [1,8,10,15,18,21,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch484 sh nf)
    (branch485 sh nf)
    (branch486 sh nf)

theorem branch488 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,14,16,20,25,29],[3,7,11,13,16,20,25,29],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,9,16,20,24,27,29] [1,4,13,14,15,21,25,30] [2,6,10,12,17,18,22,31] [3,5,7,11,19,23,26,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,13,14,15,21,25,30],[2,4,9,14,16,20,25,29],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,10,12,17,18,22,31],[2,4,9,14,16,20,25,29],[3,7,11,13,16,20,25,29],[0,4,8,14,22,26,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,11,19,23,26,28],[2,4,9,14,16,20,25,29],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch489 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,13,15,19,22,26,30],[3,7,11,13,16,20,25,29],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [4,6,8,11,15,20,25,31] [0,5,13,17,18,22,24,28] [2,7,9,14,16,21,23,29] [1,3,10,12,19,26,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch490 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,12,17,21,24,28],[3,7,11,13,16,20,25,29],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,13,16,17,24,29,31] [1,9,12,14,15,21,26,30] [2,6,8,11,18,20,25,28] [3,5,7,10,19,22,23,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch491 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,11,18,23,27,31],[3,7,11,13,16,20,25,29],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,11,15,18,22,26,30] [1,4,9,13,16,23,27,29] [2,5,10,14,17,21,24,31] [3,6,8,12,19,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch492 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,13,16,20,25,29],[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,9,14,16,20,25,29] [0,7,13,15,19,22,26,30] [3,6,8,12,17,21,24,28] [1,5,10,11,18,23,27,31] (by decide +kernel)
    (branch488 sh nf)
    (branch489 sh nf)
    (branch490 sh nf)
    (branch491 sh nf)

theorem branch493 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,8,14,22,26,29,31],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,6,10,14,18,22,24,28] [0,4,9,15,19,23,26,30] [1,5,8,12,17,21,27,31] [3,7,11,13,16,20,25,29] (by decide +kernel)
    (branch479 sh nf)
    (branch483 sh nf)
    (branch487 sh nf)
    (branch492 sh nf)

theorem branch494 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,9,12,16,20,24,28] [2,7,10,13,17,19,23,27] [1,5,11,15,18,21,25,30] [0,4,8,14,22,26,29,31] (by decide +kernel)
    (branch431 sh nf)
    (branch455 sh nf)
    (branch474 sh nf)
    (branch493 sh nf)

end EightTree
end EMC.General
