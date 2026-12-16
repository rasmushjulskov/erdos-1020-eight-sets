import Eight06

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch315 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,8,12,23,26,30,31],[3,5,8,13,18,22,27,30],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,6,8,12,23,26,30,31],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,6,8,12,23,26,30,31],[3,5,8,13,18,22,27,30],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch316 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,13,18,22,27,30],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,10,13,15,20,22,27] [1,7,9,14,17,19,25,29] [2,4,11,16,18,21,24,28] [0,6,8,12,23,26,30,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch314 sh nf)
    (branch315 sh nf)

theorem branch317 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,11,14,17,20,24,28],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,8,14,19,20,27,30] [0,7,10,12,16,23,25,29] [2,5,9,13,17,21,24,28] [1,4,11,15,18,22,26,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,6,8,14,19,20,27,30],[0,6,11,14,17,20,24,28],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,10,12,16,23,25,29],[0,6,11,14,17,20,24,28],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,9,13,17,21,24,28],[0,6,11,14,17,20,24,28],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,11,15,18,22,26,31],[0,6,11,14,17,20,24,28],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch318 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,13,17,21,26,29],[2,7,9,12,15,21,25,31],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,13,17,21,26,29],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,5,9,13,17,21,26,29],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch319 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,8,14,19,23,27,31],[2,7,9,12,15,21,25,31],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,6,8,14,19,23,27,31],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,6,8,14,19,23,27,31],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch320 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,9,12,15,21,25,31],[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,10,12,16,22,24,30] [3,5,9,13,17,21,26,29] [1,6,8,14,19,23,27,31] [2,4,11,15,18,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch318 sh nf)
    (branch319 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch321 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,11,14,18,22,27,31],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,10,16,19,23,26,29] [3,5,8,13,18,22,27,30] [0,6,11,14,17,20,24,28] [2,7,9,12,15,21,25,31] (by decide +kernel)
    (branch313 sh nf)
    (branch316 sh nf)
    (branch317 sh nf)
    (branch320 sh nf)

theorem branch322 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,9,12,16,23,27,31],[3,6,8,12,15,21,25,29],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,6,11,14,17,21,24,31] [2,5,9,13,18,22,26,29] [0,7,8,12,16,20,25,30] [3,4,10,15,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,9,13,18,22,26,29],[0,7,9,12,16,23,27,31],[3,6,8,12,15,21,25,29],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,12,16,20,25,30],[3,6,8,12,15,21,25,29],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch323 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,8,15,19,21,24,28],[3,6,8,12,15,21,25,29],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,5,12,14,20,22,26,28] [0,6,9,18,19,24,27,29] [3,7,10,11,13,15,23,25] [2,4,8,16,17,21,30,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,7,10,11,13,15,23,25],[3,4,8,15,19,21,24,28],[3,6,8,12,15,21,25,29],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch324 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,14,17,20,25,30],[3,6,8,12,15,21,25,29],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,8,13,18,21,27,29] [2,5,10,14,19,23,25,31] [1,6,9,12,17,22,26,28] [3,4,11,15,16,20,24,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,8,13,18,21,27,29],[1,6,10,14,17,20,25,30],[3,6,8,12,15,21,25,29],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch325 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,11,13,18,22,26,29],[3,6,8,12,15,21,25,29],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,14,17,18,25,30,31] [1,5,10,15,19,24,27,29] [2,6,8,12,20,21,22,23] [3,7,9,11,13,16,26,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch326 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,12,15,21,25,29],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,9,12,16,23,27,31] [3,4,8,15,19,21,24,28] [1,6,10,14,17,20,25,30] [2,5,11,13,18,22,26,29] (by decide +kernel)
    (branch322 sh nf)
    (branch323 sh nf)
    (branch324 sh nf)
    (branch325 sh nf)

theorem branch327 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,10,14,18,22,26,29],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,19,23,27,30],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[0,6,10,14,18,22,26,29],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,12,18,21,24,29],[0,6,10,14,18,22,26,29],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch328 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,16,21,23,28,31],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,19,23,27,30],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[1,4,12,16,21,23,28,31],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,12,18,21,24,29],[1,4,12,16,21,23,28,31],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch329 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,11,13,17,19,25],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,19,23,27,30],[3,7,9,11,13,17,19,25],[0,7,9,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[3,7,9,11,13,17,19,25],[0,7,9,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,12,18,21,24,29],[3,7,9,11,13,17,19,25],[0,7,9,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[3,7,9,11,13,17,19,25],[0,7,9,13,17,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch330 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,10,14,18,22,26,29] [1,4,12,16,21,23,28,31] [3,7,9,11,13,17,19,25] [2,5,8,15,20,24,27,30] (by decide +kernel)
    (branch327 sh nf)
    (branch328 sh nf)
    (branch329 sh nf)
    (fun h => discard sh (shrink h [[2,5,8,15,20,24,27,30],[0,7,9,13,17,20,24,28],[3,7,10,12,16,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch331 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,12,16,19,23,27],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,16,19,23,26,30] [1,5,11,14,18,22,27,31] [3,6,8,12,15,21,25,29] [0,7,9,13,17,20,24,28] (by decide +kernel)
    (branch312 sh nf)
    (branch321 sh nf)
    (branch326 sh nf)
    (branch330 sh nf)

theorem branch332 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,11,13,16,19,22,30],[3,6,8,12,17,21,25,30],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[0,9,11,13,16,19,22,30],[3,6,8,12,17,21,25,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch333 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,7,17,21,25,27,31],[3,6,8,12,17,21,25,30],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,5,7,17,21,25,27,31],[3,6,8,12,17,21,25,30],[4,7,10,14,16,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch334 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,14,20,23,26,29],[3,6,8,12,17,21,25,30],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,4,8,14,20,23,26,29],[3,6,8,12,17,21,25,30],[4,7,10,14,16,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[2,4,8,14,20,23,26,29],[3,6,8,12,17,21,25,30],[4,7,10,14,16,19,22,26],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[2,4,8,14,20,23,26,29],[3,6,8,12,17,21,25,30],[4,7,10,14,16,19,22,26],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch335 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,10,12,15,18,24,28],[3,6,8,12,17,21,25,30],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,6,10,12,15,18,24,28],[3,6,8,12,17,21,25,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,6,10,12,15,18,24,28],[3,6,8,12,17,21,25,30],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch336 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,12,17,21,25,30],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,11,13,16,19,22,30] [1,5,7,17,21,25,27,31] [2,4,8,14,20,23,26,29] [3,6,10,12,15,18,24,28] (by decide +kernel)
    (branch332 sh nf)
    (branch333 sh nf)
    (branch334 sh nf)
    (branch335 sh nf)

theorem branch337 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,15,18,23,27,31],[0,5,11,14,18,22,26,29],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,4,10,15,18,23,27,31],[0,5,11,14,18,22,26,29],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[1,4,10,15,18,23,27,31],[0,5,11,14,18,22,26,29],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,4,10,15,18,23,27,31],[0,5,11,14,18,22,26,29],[4,7,10,14,16,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch338 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,11,14,18,22,26,29],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,7,11,13,16,20,22,26] [3,6,9,12,17,21,25,29] [0,5,8,14,19,24,28,30] [1,4,10,15,18,23,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch337 sh nf)

theorem branch339 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,17,21,25,28,31],[2,7,9,13,16,19,24,28],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,7,9,13,16,19,24,28],[4,7,10,14,16,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,5,9,17,21,25,28,31],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch340 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,11,16,24,27,29],[2,7,9,13,16,19,24,28],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[3,6,8,11,16,24,27,29],[2,7,9,13,16,19,24,28],[4,7,10,14,16,19,22,26],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,6,8,11,16,24,27,29],[2,7,9,13,16,19,24,28],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch341 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,12,14,18,20,23,26],[2,7,9,13,16,19,24,28],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,12,14,18,20,23,26],[2,7,9,13,16,19,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,4,12,14,18,20,23,26],[2,7,9,13,16,19,24,28],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch342 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,10,13,15,19,22,30],[2,7,9,13,16,19,24,28],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,19,23,27,30],[1,7,10,13,15,19,22,30],[2,7,9,13,16,19,24,28],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[1,7,10,13,15,19,22,30],[2,7,9,13,16,19,24,28],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,12,18,21,24,29],[1,7,10,13,15,19,22,30],[2,7,9,13,16,19,24,28],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[1,7,10,13,15,19,22,30],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch343 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,9,13,16,19,24,28],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,9,17,21,25,28,31] [3,6,8,11,16,24,27,29] [2,4,12,14,18,20,23,26] [1,7,10,13,15,19,22,30] (by decide +kernel)
    (branch339 sh nf)
    (branch340 sh nf)
    (branch341 sh nf)
    (branch342 sh nf)

theorem branch344 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,8,13,18,20,24,30],[1,4,10,15,20,23,27,31],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,7,8,13,18,20,24,30],[1,4,10,15,20,23,27,31],[4,7,10,14,16,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch345 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,10,16,19,23,27,29],[1,4,10,15,20,23,27,31],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,4,10,16,19,23,27,29],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,4,10,16,19,23,27,29],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,4,10,16,19,23,27,29],[4,7,10,14,16,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch346 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,11,14,15,21,26,28],[1,4,10,15,20,23,27,31],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,5,11,14,15,21,26,28],[1,4,10,15,20,23,27,31],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,5,11,14,15,21,26,28],[1,4,10,15,20,23,27,31],[4,7,10,14,16,19,22,26],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch347 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,12,17,22,25,31],[1,4,10,15,20,23,27,31],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[3,6,9,12,17,22,25,31],[1,4,10,15,20,23,27,31],[4,7,10,14,16,19,22,26],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch348 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,15,20,23,27,31],[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,7,8,13,18,20,24,30] [0,4,10,16,19,23,27,29] [1,5,11,14,15,21,26,28] [3,6,9,12,17,22,25,31] (by decide +kernel)
    (branch344 sh nf)
    (branch345 sh nf)
    (branch346 sh nf)
    (branch347 sh nf)

theorem branch349 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,10,14,16,19,22,26],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,8,12,17,21,25,30] [0,5,11,14,18,22,26,29] [2,7,9,13,16,19,24,28] [1,4,10,15,20,23,27,31] (by decide +kernel)
    (branch336 sh nf)
    (branch338 sh nf)
    (branch343 sh nf)
    (branch348 sh nf)

theorem branch350 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,11,15,20,27,30],[2,6,11,13,17,20,23,27],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,6,8,11,15,20,27,30],[2,6,11,13,17,20,23,27],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch351 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,13,17,22,25,28,31],[2,6,11,13,17,20,23,27],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,14,16,20,24,31],[0,2,13,17,22,25,28,31],[2,6,11,13,17,20,23,27],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch352 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,12,14,18,21,24],[2,6,11,13,17,20,23,27],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch353 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,9,16,19,23,26,29],[2,6,11,13,17,20,23,27],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[1,4,9,16,19,23,26,29],[2,6,11,13,17,20,23,27],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch354 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,11,13,17,20,23,27],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,8,11,15,20,27,30] [0,2,13,17,22,25,28,31] [5,7,10,12,14,18,21,24] [1,4,9,16,19,23,26,29] (by decide +kernel)
    (branch350 sh nf)
    (branch351 sh nf)
    (branch352 sh nf)
    (branch353 sh nf)

theorem branch355 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,8,12,17,23,26,30],[3,8,10,13,18,20,23,27],[1,3,8,15,21,25,28,30],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[3,8,10,13,18,20,23,27],[1,3,8,15,21,25,28,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[2,7,8,12,17,23,26,30],[3,8,10,13,18,20,23,27],[1,3,8,15,21,25,28,30],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch356 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,11,13,16,20,25,28],[3,8,10,13,18,20,23,27],[1,3,8,15,21,25,28,30],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,6,11,13,16,20,25,28],[1,3,8,15,21,25,28,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,6,11,13,16,20,25,28],[1,3,8,15,21,25,28,30],[0,7,11,15,19,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch357 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,8,10,13,18,20,23,27],[1,3,8,15,21,25,28,30],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,7,8,12,17,23,26,30] [3,6,11,13,16,20,25,28] [1,4,9,14,19,22,24,29] [0,5,10,15,18,21,27,31] (by decide +kernel)
    (branch355 sh nf)
    (branch356 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch358 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,7,15,19,24,29,31],[1,3,8,15,21,25,28,30],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,5,10,14,16,23,26,29] [3,6,8,13,17,21,27,30] [2,7,9,12,19,20,25,31] [0,4,11,15,18,22,24,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,11,15,18,22,24,28],[0,4,7,15,19,24,29,31],[1,3,8,15,21,25,28,30],[2,5,9,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch359 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,11,14,16,21,26,28],[1,3,8,15,21,25,28,30],[2,5,9,14,18,22,26,30],[0,7,11,15,19,21,25,29]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,3,5,17,18,23,27,30] [0,4,11,12,21,25,28,31] [2,8,10,14,19,20,22,26] [6,7,9,13,15,16,24,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

end EightTree
end EMC.General
