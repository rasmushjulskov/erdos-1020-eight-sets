import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch299 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,15,18,20,23,26],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,18,21,25,28],[0,9,12,15,18,20,23,26],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,12,19,22,27,29],[0,9,12,15,18,20,23,26],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,13,17,23,26,30],[0,9,12,15,18,20,23,26],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,14,16,20,24,31],[0,9,12,15,18,20,23,26],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch300 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,8,11,16,22,28,31],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,6,8,11,16,22,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[1,6,8,11,16,22,28,31],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[1,6,8,11,16,22,28,31],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[1,6,8,11,16,22,28,31],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch301 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,13,17,21,25,29],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[3,5,7,13,17,21,25,29],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[3,5,7,13,17,21,25,29],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,5,7,13,17,21,25,29],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[3,5,7,13,17,21,25,29],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch302 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,10,14,19,24,27,30],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,15,16,20,25,30] [1,4,6,18,23,28,29,31] [2,8,11,12,14,17,22,27] [3,5,9,10,19,21,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,13,15,16,20,25,30],[2,4,10,14,19,24,27,30],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,6,18,23,28,29,31],[2,4,10,14,19,24,27,30],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,11,12,14,17,22,27],[2,4,10,14,19,24,27,30],[1,6,10,14,16,20,25,29],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,9,10,19,21,24,26],[2,4,10,14,19,24,27,30],[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch303 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,14,16,20,25,29],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,12,15,18,20,23,26] [1,6,8,11,16,22,28,31] [3,5,7,13,17,21,25,29] [2,4,10,14,19,24,27,30] (by decide +kernel)
    (branch299 sh nf)
    (branch300 sh nf)
    (branch301 sh nf)
    (branch302 sh nf)

theorem branch304 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,10,12,15,19,23,27],[3,4,7,11,19,23,27,31],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,13,16,19,23,24,28] [1,7,11,12,17,21,26,31] [2,4,9,15,18,22,27,30] [3,5,8,10,14,20,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,10,14,20,25,29],[3,5,10,12,15,19,23,27],[3,4,7,11,19,23,27,31],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch305 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,9,14,17,22,25,30],[3,4,7,11,19,23,27,31],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,9,17,21,22,26,27] [3,5,8,13,15,19,25,29] [0,6,7,12,23,24,30,31] [1,10,11,14,16,18,20,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch306 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,11,16,18,21,24,28],[3,4,7,11,19,23,27,31],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,9,11,12,17,19,25,30] [2,5,6,13,18,22,27,31] [0,3,10,20,24,26,28,29] [4,7,8,14,15,16,21,23] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch307 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,8,13,20,26,29,31],[3,4,7,11,19,23,27,31],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,9,11,14,17,19,25,30] [2,5,6,13,18,22,27,31] [0,3,10,20,24,26,28,29] [4,7,8,12,15,16,21,23] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[4,7,8,12,15,16,21,23],[0,6,8,13,20,26,29,31],[3,4,7,11,19,23,27,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch308 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,11,19,23,27,31],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,10,12,15,19,23,27] [1,7,9,14,17,22,25,30] [2,4,11,16,18,21,24,28] [0,6,8,13,20,26,29,31] (by decide +kernel)
    (branch304 sh nf)
    (branch305 sh nf)
    (branch306 sh nf)
    (branch307 sh nf)

theorem branch309 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,13,17,20,24,27],[0,8,12,15,18,21,24,28],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,18,21,25,28],[1,6,11,13,17,20,24,27],[0,8,12,15,18,21,24,28],[5,8,10,12,15,18,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,13,17,23,26,30],[1,6,11,13,17,20,24,27],[0,8,12,15,18,21,24,28],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch310 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,14,18,21,25,30],[0,8,12,15,18,21,24,28],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,14,18,21,26,31] [2,5,11,12,16,20,25,29] [3,4,8,15,19,23,24,28] [1,7,9,13,17,22,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,14,18,21,26,31],[2,5,9,14,18,21,25,30],[0,8,12,15,18,21,24,28],[5,8,10,12,15,18,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch311 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,11,14,16,19,22,26],[3,4,8,15,19,23,26,29],[0,8,12,15,18,21,24,28],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,5,11,14,16,19,22,26],[0,8,12,15,18,21,24,28],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch312 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,8,15,19,23,26,29],[0,8,12,15,18,21,24,28],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,8,10,12,17,20,23,29] [0,4,9,18,21,25,30,31] [3,5,11,14,16,19,22,26] [2,6,7,13,15,24,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch311 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch313 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,10,12,16,22,28,31],[0,8,12,15,18,21,24,28],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,7,8,15,18,20,24,28] [3,4,11,14,19,21,25,29] [0,6,10,13,16,23,26,31] [2,5,9,12,17,22,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,9,12,17,22,27,30],[0,7,10,12,16,22,28,31],[0,8,12,15,18,21,24,28],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch314 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,15,18,21,24,28],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,6,11,13,17,20,24,27] [2,5,9,14,18,21,25,30] [3,4,8,15,19,23,26,29] [0,7,10,12,16,22,28,31] (by decide +kernel)
    (branch309 sh nf)
    (branch310 sh nf)
    (branch312 sh nf)
    (branch313 sh nf)

theorem branch315 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,15,17,21,25,29],[2,5,9,13,17,22,26,30],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,10,16,24,27,30,31] [1,5,13,14,20,21,23,25] [2,6,8,11,17,19,26,28] [3,7,9,12,15,18,22,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch316 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,8,11,18,23,26,30],[2,5,9,13,17,22,26,30],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,6,17,20,22,29,31] [1,8,11,16,19,21,25,27] [2,9,10,12,13,14,23,30] [3,4,7,15,18,24,26,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,6,17,20,22,29,31],[1,6,8,11,18,23,26,30],[2,5,9,13,17,22,26,30],[5,8,10,12,15,18,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,11,16,19,21,25,27],[1,6,8,11,18,23,26,30],[2,5,9,13,17,22,26,30],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,9,10,12,13,14,23,30],[1,6,8,11,18,23,26,30],[2,5,9,13,17,22,26,30],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,7,15,18,24,26,28],[1,6,8,11,18,23,26,30],[2,5,9,13,17,22,26,30],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch317 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,16,20,24,28,31],[2,5,9,13,17,22,26,30],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,10,13,15,19,22,27] [1,7,8,14,18,21,25,31] [2,4,12,16,17,20,23,28] [0,5,9,11,24,26,29,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch318 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,10,13,14,19,22,27],[2,5,9,13,17,22,26,30],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,9,16,17,23,29,30] [1,8,12,13,15,19,25,28] [2,4,10,14,18,22,27,31] [3,5,7,11,20,21,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch319 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,13,17,22,26,30],[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,12,15,17,21,25,29] [1,6,8,11,18,23,26,30] [2,4,7,16,20,24,28,31] [3,5,10,13,14,19,22,27] (by decide +kernel)
    (branch315 sh nf)
    (branch316 sh nf)
    (branch317 sh nf)
    (branch318 sh nf)

theorem branch320 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,15,18,21,25],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,6,10,14,16,20,25,29] [3,4,7,11,19,23,27,31] [0,8,12,15,18,21,24,28] [2,5,9,13,17,22,26,30] (by decide +kernel)
    (branch303 sh nf)
    (branch308 sh nf)
    (branch314 sh nf)
    (branch319 sh nf)

end Tree37
end EMC.General
