import Eight08

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch405 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,11,14,17,20,24,27],[3,6,9,12,17,22,27,30],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,6,10,12,16,22,27,29] [3,4,8,13,19,21,24,28] [0,5,11,15,18,23,25,31] [1,7,9,14,17,20,26,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch406 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,15,18,21,25,29],[3,6,9,12,17,22,27,30],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,11,13,16,21,24,28] [2,7,10,12,17,20,25,29] [1,4,8,15,18,22,26,30] [0,5,9,14,19,23,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch407 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,12,19,23,28,31],[3,6,9,12,17,22,27,30],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,11,15,16,20,25,29] [0,7,10,12,17,23,27,28] [1,4,9,14,19,22,26,30] [2,6,8,13,18,21,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch408 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,12,17,22,27,30],[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,10,13,16,22,26,30] [3,6,11,14,17,20,24,27] [2,4,9,15,18,21,25,29] [1,5,8,12,19,23,28,31] (by decide +kernel)
    (branch404 sh nf)
    (branch405 sh nf)
    (branch406 sh nf)
    (branch407 sh nf)

theorem branch409 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,8,15,21,25,29,31],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,8,14,19,23,26,31] [2,7,11,13,16,20,25,29] [1,5,10,15,18,21,24,28] [3,6,9,12,17,22,27,30] (by decide +kernel)
    (branch393 sh nf)
    (branch398 sh nf)
    (branch403 sh nf)
    (branch408 sh nf)

theorem branch410 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,7,10,12,16,19,23,27] [2,5,9,14,18,22,26,30] [1,6,11,13,17,20,24,28] [0,4,8,15,21,25,29,31] (by decide +kernel)
    (branch331 sh nf)
    (branch367 sh nf)
    (branch388 sh nf)
    (branch409 sh nf)

theorem branch411 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,18,23,27,29,31],[3,5,8,10,14,19,23,27],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,15,22,24,25,28,31],[0,8,13,18,23,27,29,31],[3,5,8,10,14,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[0,8,13,18,23,27,29,31],[3,5,8,10,14,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,16,18,19,21,23],[0,8,13,18,23,27,29,31],[3,5,8,10,14,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[0,8,13,18,23,27,29,31],[3,5,8,10,14,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch412 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,17,21,25,28,30],[3,5,8,10,14,19,23,27],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,20,21,22,24,29,31],[1,6,10,17,21,25,28,30],[3,5,8,10,14,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,9,12,13,15,19,28,30],[1,6,10,17,21,25,28,30],[3,5,8,10,14,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,14,16,17,25,27],[1,6,10,17,21,25,28,30],[3,5,8,10,14,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[1,6,10,17,21,25,28,30]] (by decide +kernel)) (by decide +kernel))

theorem branch413 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,9,11,14,16,19,24],[3,5,8,10,14,19,23,27],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,20,21,22,24,29,31],[3,4,9,11,14,16,19,24],[3,5,8,10,14,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,9,12,13,15,19,28,30],[3,4,9,11,14,16,19,24],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,14,16,17,25,27],[3,4,9,11,14,16,19,24],[3,5,8,10,14,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch414 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,10,14,19,23,27],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,13,18,23,27,29,31] [1,6,10,17,21,25,28,30] [2,5,7,12,15,20,22,26] [3,4,9,11,14,16,19,24] (by decide +kernel)
    (branch411 sh nf)
    (branch412 sh nf)
    (fun h => discard sh (shrink h [[2,5,7,12,15,20,22,26],[3,5,8,10,14,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (branch413 sh nf)

theorem branch415 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,15,17,22,24,27,30],[2,6,9,12,15,18,22,26],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,3,9,15,18,22,28,29] [1,4,6,13,16,21,25,26] [0,12,14,17,20,23,24,27] [5,7,8,10,11,19,30,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,3,9,15,18,22,28,29],[0,9,15,17,22,24,27,30],[2,6,9,12,15,18,22,26],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,6,13,16,21,25,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,12,14,17,20,23,24,27],[0,9,15,17,22,24,27,30],[2,6,9,12,15,18,22,26],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[5,7,8,10,11,19,30,31],[0,9,15,17,22,24,27,30],[2,6,9,12,15,18,22,26],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch416 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,12,16,21,23,26,29],[2,6,9,12,15,18,22,26],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,20,21,22,24,29,31],[1,6,12,16,21,23,26,29],[2,6,9,12,15,18,22,26],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,9,12,13,15,19,28,30],[1,6,12,16,21,23,26,29],[2,6,9,12,15,18,22,26],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,14,16,17,25,27],[1,6,12,16,21,23,26,29],[2,6,9,12,15,18,22,26],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[1,6,12,16,21,23,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch417 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,12,15,18,22,26],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,15,17,22,24,27,30] [1,6,12,16,21,23,26,29] [2,4,7,10,14,19,28,31] [3,5,8,11,13,18,20,25] (by decide +kernel)
    (branch415 sh nf)
    (branch416 sh nf)
    (fun h => discard sh (shrink h [[2,4,7,10,14,19,28,31],[2,6,9,12,15,18,22,26],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,11,13,18,20,25],[2,6,9,12,15,18,22,26],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch418 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,9,16,24,27,30,31],[0,7,13,17,21,25,29,31],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,13,16,17,24,28,31] [1,9,12,14,15,21,26,30] [2,6,8,11,18,20,25,29] [3,5,7,10,19,22,23,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,13,16,17,24,28,31],[0,3,9,16,24,27,30,31],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch419 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,6,11,13,25,27,31],[1,5,12,15,19,22,26,29],[0,7,13,17,21,25,29,31],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,6,11,13,25,27,31],[3,6,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,5,6,11,13,25,27,31],[0,7,13,17,21,25,29,31],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch420 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,12,15,19,22,26,29],[0,7,13,17,21,25,29,31],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,20,21,24,29,30] [1,7,12,16,17,19,22,26] [2,8,10,14,15,18,23,28] [3,5,6,11,13,25,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch419 sh nf)

theorem branch421 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,11,17,20,23,28],[0,7,13,17,21,25,29,31],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,10,16,18,24,27,31] [1,4,12,13,20,26,28,30] [2,6,9,11,15,19,23,29] [3,5,7,14,17,21,22,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,9,11,15,19,23,29],[2,6,8,11,17,20,23,28],[0,7,13,17,21,25,29,31],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch422 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,10,13,14,18,21,25],[0,7,13,17,21,25,29,31],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,13,16,21,24,29,31] [1,9,12,14,15,19,23,30] [2,6,8,11,18,20,25,28] [3,5,7,10,17,22,26,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,13,16,21,24,29,31],[4,7,10,13,14,18,21,25],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch423 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,13,17,21,25,29,31],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,3,9,16,24,27,30,31] [1,5,12,15,19,22,26,29] [2,6,8,11,17,20,23,28] [4,7,10,13,14,18,21,25] (by decide +kernel)
    (branch418 sh nf)
    (branch420 sh nf)
    (branch421 sh nf)
    (branch422 sh nf)

theorem branch424 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,11,13,15,17,21,25],[0,8,12,17,22,24,27,30],[1,4,11,16,20,24,28,30],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[4,8,11,13,15,17,21,25],[3,6,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[4,8,11,13,15,17,21,25],[0,8,12,17,22,24,27,30],[1,4,11,16,20,24,28,30],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch425 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,17,22,24,27,30],[1,4,11,16,20,24,28,30],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,6,10,18,24,26,30] [0,3,7,19,23,28,29,31] [4,8,11,13,15,17,21,25] [1,9,12,14,16,20,22,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch424 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch426 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,9,15,18,21,25,29],[1,4,11,16,20,24,28,30],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,11,13,16,21,22,26,29] [1,8,12,15,17,18,20,25] [2,4,7,9,19,23,27,30] [3,5,6,10,14,24,28,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,7,9,19,23,27,30],[1,5,9,15,18,21,25,29],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch427 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,12,15,16,17,20,25],[2,6,11,13,16,19,23,26],[1,4,11,16,20,24,28,30],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[1,8,12,15,16,17,20,25],[1,4,11,16,20,24,28,30],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[2,6,11,13,16,19,23,26],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[1,8,12,15,16,17,20,25],[2,6,11,13,16,19,23,26],[1,4,11,16,20,24,28,30]] (by decide +kernel)) (by decide +kernel))

theorem branch428 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,11,13,16,19,23,26],[1,4,11,16,20,24,28,30],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,10,13,18,21,23,26,29] [1,8,12,15,16,17,20,25] [2,4,7,9,19,24,27,30] [3,5,6,11,14,22,28,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch427 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch429 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,10,14,20,28,31],[1,4,11,16,20,24,28,30],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [5,6,10,12,15,18,19,26] [0,8,11,20,21,24,27,28] [1,4,7,13,17,23,30,31] [2,3,9,14,16,22,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch430 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,11,16,20,24,28,30],[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,12,17,22,24,27,30] [1,5,9,15,18,21,25,29] [2,6,11,13,16,19,23,26] [3,4,7,10,14,20,28,31] (by decide +kernel)
    (branch425 sh nf)
    (branch426 sh nf)
    (branch428 sh nf)
    (branch429 sh nf)

theorem branch431 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,12,16,20,24,28],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,8,10,14,19,23,27] [2,6,9,12,15,18,22,26] [0,7,13,17,21,25,29,31] [1,4,11,16,20,24,28,30] (by decide +kernel)
    (branch414 sh nf)
    (branch417 sh nf)
    (branch423 sh nf)
    (branch430 sh nf)

theorem branch432 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,11,17,19,26,28],[2,4,9,13,16,21,25,29],[0,7,13,17,21,25,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[2,4,9,13,16,21,25,29],[0,7,13,17,21,25,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[2,6,8,11,17,19,26,28],[2,4,9,13,16,21,25,29],[0,7,13,17,21,25,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch433 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,13,16,21,25,29],[0,7,13,17,21,25,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,10,16,24,27,29,31] [1,5,13,14,20,21,23,25] [2,6,8,11,17,19,26,28] [3,7,9,12,15,18,22,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch432 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch434 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,14,19,23,27,31],[0,7,13,17,21,25,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,3,13,18,20,25,30,31] [1,4,10,15,19,24,27,29] [2,6,8,12,17,21,22,23] [5,7,9,11,14,16,26,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,3,13,18,20,25,30,31],[0,7,11,14,19,23,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,15,19,24,27,29],[0,7,11,14,19,23,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,12,17,21,22,23],[0,7,11,14,19,23,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[5,7,9,11,14,16,26,28],[0,7,11,14,19,23,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch435 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,10,19,23,26,28,31],[3,5,8,12,17,20,24,28],[0,7,13,17,21,25,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,8,12,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,4,10,19,23,26,28,31],[3,5,8,12,17,20,24,28],[2,7,10,13,17,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch436 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,12,13,14,18,22,25],[3,5,8,12,17,20,24,28],[0,7,13,17,21,25,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,8,12,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,5,12,13,14,18,22,25],[0,7,13,17,21,25,27,31],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch437 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,12,17,20,24,28],[0,7,13,17,21,25,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,10,19,23,26,28,31] [1,7,8,15,17,21,27,30] [2,6,9,11,16,20,24,29] [3,5,12,13,14,18,22,25] (by decide +kernel)
    (branch435 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch436 sh nf)

theorem branch438 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,15,18,22,26,30],[0,7,13,17,21,25,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [4,6,8,10,15,21,25,31] [0,5,13,17,18,22,26,28] [2,7,9,12,16,20,23,29] [1,3,11,14,19,24,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,13,17,18,22,26,28],[1,6,10,15,18,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch439 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,13,17,21,25,27,31],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,9,13,16,21,25,29] [0,7,11,14,19,23,27,31] [3,5,8,12,17,20,24,28] [1,6,10,15,18,22,26,30] (by decide +kernel)
    (branch433 sh nf)
    (branch434 sh nf)
    (branch437 sh nf)
    (branch438 sh nf)

theorem branch440 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,10,12,15,18,22,26],[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,12,19,23,25,28,31] [1,4,10,17,18,20,22,27] [2,7,9,11,14,15,26,30] [3,5,6,13,16,21,24,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch441 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,13,16,20,25,30],[0,8,11,17,21,25,28,31],[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,5,8,13,16,20,25,30],[2,7,10,13,17,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch442 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,14,19,23,27,31],[0,8,11,17,21,25,28,31],[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[0,7,11,14,19,23,27,31],[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,7,11,14,19,23,27,31],[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,7,11,14,19,23,27,31],[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch443 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,15,18,21,24,28],[0,8,11,17,21,25,28,31],[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,6,10,15,18,21,24,28],[2,7,10,13,17,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch444 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,12,17,22,26,29],[0,8,11,17,21,25,28,31],[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,4,9,12,17,22,26,29],[2,7,10,13,17,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch445 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,17,21,25,28,31],[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,8,13,16,20,25,30] [0,7,11,14,19,23,27,31] [1,6,10,15,18,21,24,28] [2,4,9,12,17,22,26,29] (by decide +kernel)
    (branch441 sh nf)
    (branch442 sh nf)
    (branch443 sh nf)
    (branch444 sh nf)

theorem branch446 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,7,13,19,23,27,29],[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,2,17,19,24,25,27,30] [1,4,10,14,16,21,23,31] [5,6,7,11,13,20,26,28] [3,8,9,12,15,18,22,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,14,16,21,23,31],[1,5,7,13,19,23,27,29],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch447 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,3,9,14,16,20,24,30],[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,16,19,23,24,27,30] [1,4,10,14,18,21,25,31] [2,6,7,11,13,20,26,28] [3,8,9,12,15,17,22,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,7,11,13,20,26,28],[2,3,9,14,16,20,24,30],[1,4,12,16,20,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch448 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,16,20,22,26,30],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [4,6,10,12,15,18,22,26] [0,8,11,17,21,25,28,31] [1,5,7,13,19,23,27,29] [2,3,9,14,16,20,24,30] (by decide +kernel)
    (branch440 sh nf)
    (branch445 sh nf)
    (branch446 sh nf)
    (branch447 sh nf)

theorem branch449 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,18,23,27,29,31],[2,6,9,11,14,18,23,29],[2,7,10,13,17,19,23,27],[2,4,8,13,17,23,27,31]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[2,6,9,11,14,18,23,29],[2,4,8,13,17,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[0,8,13,18,23,27,29,31],[2,6,9,11,14,18,23,29],[2,7,10,13,17,19,23,27]] (by decide +kernel)) (by decide +kernel))

end EightTree
end EMC.General
