import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch43 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,15,20,25,29,31],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[0,5,9,15,20,25,29,31],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,6,15,17,28,29,30],[0,5,9,15,20,25,29,31],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,18,21,22,27],[0,5,9,15,20,25,29,31],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[0,5,9,15,20,25,29,31],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch44 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,13,17,22,26,28],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,11,15,16,19,24,26] [1,6,8,13,18,20,23,31] [3,5,7,14,17,21,28,30] [2,4,10,12,22,25,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,11,15,16,19,24,26],[1,6,10,13,17,22,26,28],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,8,13,18,20,23,31],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,14,17,21,28,30],[1,6,10,13,17,22,26,28],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,10,12,22,25,27,29],[1,6,10,13,17,22,26,28],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch45 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,12,14,16,18,21,24],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,14,18,21,26,31] [2,5,11,12,16,20,25,29] [3,4,8,15,19,23,24,28] [1,7,9,13,17,22,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,14,18,21,26,31],[2,7,12,14,16,18,21,24],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,11,12,16,20,25,29],[2,7,12,14,16,18,21,24],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,15,19,23,24,28],[2,7,12,14,16,18,21,24],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,17,22,27,30],[2,7,12,14,16,18,21,24],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch46 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,8,11,19,23,27,30],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[3,4,8,11,19,23,27,30],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,6,15,17,28,29,30],[3,4,8,11,19,23,27,30],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,18,21,22,27],[3,4,8,11,19,23,27,30],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[3,4,8,11,19,23,27,30],[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch47 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,12,15,18,21,25,29],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,9,15,20,25,29,31] [1,6,10,13,17,22,26,28] [2,7,12,14,16,18,21,24] [3,4,8,11,19,23,27,30] (by decide +kernel)
    (branch43 sh nf)
    (branch44 sh nf)
    (branch45 sh nf)
    (branch46 sh nf)

theorem branch48 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,15,18,22,27,30],[0,4,8,19,23,26,29,31],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,9,15,18,22,27,30],[0,4,8,19,23,26,29,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,4,9,15,18,22,27,30],[0,4,8,19,23,26,29,31],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch49 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,8,19,23,26,29,31],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,13,16,19,20,24,28] [1,7,11,12,17,21,26,31] [2,4,9,15,18,22,27,30] [3,5,8,10,14,23,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch48 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch50 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,9,15,22,26,29,30],[1,7,10,12,16,21,28,30],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,7,10,12,16,21,28,30],[3,4,7,11,19,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch51 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,10,12,16,21,28,30],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,10,13,14,19,24,27] [1,7,8,11,18,21,25,31] [2,4,12,16,17,20,23,28] [0,6,9,15,22,26,29,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch50 sh nf)

theorem branch52 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,10,19,23,27,28,31],[2,6,9,14,18,20,24,27],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,6,9,14,18,20,24,27],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch53 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,12,13,15,18,22,25],[2,6,9,14,18,20,24,27],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,5,12,13,15,18,22,25],[2,6,9,14,18,20,24,27],[3,4,7,11,19,24,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch54 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,14,18,20,24,27],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,10,19,23,27,28,31] [1,7,9,14,17,21,24,30] [2,6,8,11,16,20,26,29] [3,5,12,13,15,18,22,25] (by decide +kernel)
    (branch52 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch53 sh nf)

theorem branch55 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,11,13,15,17,22,25],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,12,16,19,23,24,28] [1,7,11,13,17,21,26,31] [2,4,9,15,18,22,27,30] [3,5,8,10,14,20,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,12,16,19,23,24,28],[3,5,11,13,15,17,22,25],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,10,14,20,25,29],[3,5,11,13,15,17,22,25],[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch56 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,11,19,24,28,31],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,8,19,23,26,29,31] [1,7,10,12,16,21,28,30] [2,6,9,14,18,20,24,27] [3,5,11,13,15,17,22,25] (by decide +kernel)
    (branch49 sh nf)
    (branch51 sh nf)
    (branch54 sh nf)
    (branch55 sh nf)

theorem branch57 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,15,18,22,24,28],[1,8,10,14,17,20,23,27],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,14,16,20,26,29] [0,6,11,13,19,23,24,30] [3,4,8,15,18,22,27,31] [1,7,9,12,17,21,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,10,14,16,20,26,29],[0,7,11,15,18,22,24,28],[1,8,10,14,17,20,23,27],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,13,19,23,24,30],[0,7,11,15,18,22,24,28],[1,8,10,14,17,20,23,27],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,15,18,22,27,31],[0,7,11,15,18,22,24,28],[1,8,10,14,17,20,23,27],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,12,17,21,25,28],[0,7,11,15,18,22,24,28],[1,8,10,14,17,20,23,27],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch58 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,13,16,20,25,30],[1,8,10,14,17,20,23,27],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,15,16,20,25,30] [1,4,6,19,23,28,29,31] [2,8,11,12,14,17,22,27] [3,5,9,10,18,21,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch59 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,10,13,16,18,22,26],[3,4,9,14,17,21,26,29],[1,8,10,14,17,20,23,27],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,10,13,16,18,22,26],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,5,10,13,16,18,22,26],[3,4,9,14,17,21,26,29],[1,8,10,14,17,20,23,27],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch60 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,9,14,17,21,26,29],[1,8,10,14,17,20,23,27],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,11,14,17,19,24,29] [1,6,8,12,20,23,27,30] [2,4,7,15,21,25,28,31] [3,5,10,13,16,18,22,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch59 sh nf)

theorem branch61 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,8,12,19,23,27,31],[1,8,10,14,17,20,23,27],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,15,16,20,25,30] [1,4,6,18,23,28,29,31] [2,8,11,12,14,17,22,27] [3,5,9,10,19,21,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch62 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,10,14,17,20,23,27],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,15,18,22,24,28] [2,5,10,13,16,20,25,30] [3,4,9,14,17,21,26,29] [1,6,8,12,19,23,27,31] (by decide +kernel)
    (branch57 sh nf)
    (branch58 sh nf)
    (branch60 sh nf)
    (branch61 sh nf)

theorem branch63 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,14,17,21,24,29],[2,5,9,13,16,22,26,30],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,10,14,15,19,22,27] [1,7,8,13,18,20,25,31] [2,4,12,16,17,21,23,28] [0,6,9,11,24,26,29,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch64 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,8,11,19,23,27,30],[2,5,9,13,16,22,26,30],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,9,16,17,23,29,30] [1,8,12,13,15,19,25,28] [2,4,10,14,18,22,27,31] [3,5,7,11,20,21,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,9,16,17,23,29,30],[1,6,8,11,19,23,27,30],[2,5,9,13,16,22,26,30],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch65 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,13,15,17,22,26],[2,4,7,16,20,25,28,31],[2,5,9,13,16,22,26,30],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,7,11,13,15,17,22,26],[2,4,7,16,20,25,28,31],[2,5,9,13,16,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch66 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,16,20,25,28,31],[2,5,9,13,16,22,26,30],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,7,11,13,15,17,22,26] [1,6,10,14,18,21,25,30] [2,4,8,16,19,20,23,28] [0,5,9,12,24,27,29,31] (by decide +kernel)
    (branch65 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch67 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,10,13,15,18,22,26],[2,5,9,13,16,22,26,30],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,9,16,17,23,29,30] [1,8,12,13,15,19,25,28] [2,4,10,14,18,22,27,31] [3,5,7,11,20,21,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,9,16,17,23,29,30],[3,5,10,13,15,18,22,26],[2,5,9,13,16,22,26,30],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch68 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,13,16,22,26,30],[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,12,14,17,21,24,29] [1,6,8,11,19,23,27,30] [2,4,7,16,20,25,28,31] [3,5,10,13,15,18,22,26] (by decide +kernel)
    (branch63 sh nf)
    (branch64 sh nf)
    (branch66 sh nf)
    (branch67 sh nf)

theorem branch69 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,15,18,21,25],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,12,15,18,21,25,29] [3,4,7,11,19,24,28,31] [1,8,10,14,17,20,23,27] [2,5,9,13,16,22,26,30] (by decide +kernel)
    (branch47 sh nf)
    (branch56 sh nf)
    (branch62 sh nf)
    (branch68 sh nf)

end Tree37
end EMC.General
