import Eight00

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch45 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,18,22,23,28,30],[1,3,10,16,19,23,28,31],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[1,3,10,16,19,23,28,31],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch46 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,7,12,19,26,29,31],[1,3,10,16,19,23,28,31],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[1,3,7,12,19,26,29,31],[1,3,10,16,19,23,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[1,3,7,12,19,26,29,31],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[1,3,7,12,19,26,29,31],[1,3,10,16,19,23,28,31],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch47 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,10,16,19,23,28,31],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [5,6,10,11,15,17,20,25] [0,8,13,18,22,23,28,30] [1,3,7,12,19,26,29,31] [2,4,9,14,16,21,24,27] (by decide +kernel)
    (branch44 sh nf)
    (branch45 sh nf)
    (branch46 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch48 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,6,10,11,13,15,21,26],[2,5,8,12,15,21,26,29],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[5,6,10,11,13,15,21,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[5,6,10,11,13,15,21,26],[2,5,8,12,15,21,26,29],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch49 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,12,15,21,26,29],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [5,6,10,11,13,15,21,26] [0,8,12,18,19,24,28,30] [1,4,7,17,20,23,27,31] [2,3,9,14,16,22,25,29] (by decide +kernel)
    (branch48 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch50 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,14,17,21,24,28,31],[4,7,9,11,14,18,22,25],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[0,7,14,17,21,24,28,31],[4,7,9,11,14,18,22,25],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,7,14,17,21,24,28,31],[4,7,9,11,14,18,22,25],[3,5,7,13,17,22,27,30],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[4,7,9,11,14,18,22,25],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch51 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,11,16,20,22,26,29],[4,7,9,11,14,18,22,25],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[1,4,11,16,20,22,26,29],[4,7,9,11,14,18,22,25],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch52 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,12,15,19,23,27],[4,7,9,11,14,18,22,25],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[2,6,9,12,15,19,23,27],[4,7,9,11,14,18,22,25],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[2,6,9,12,15,19,23,27],[4,7,9,11,14,18,22,25],[3,5,7,13,17,22,27,30],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[2,6,9,12,15,19,23,27],[4,7,9,11,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[2,6,9,12,15,19,23,27],[4,7,9,11,14,18,22,25],[3,5,7,13,17,22,27,30],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch53 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,10,13,18,25,30],[4,7,9,11,14,18,22,25],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,8,10,13,18,25,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,5,8,10,13,18,25,30],[4,7,9,11,14,18,22,25],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch54 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,9,11,14,18,22,25],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,14,17,21,24,28,31] [1,4,11,16,20,22,26,29] [2,6,9,12,15,19,23,27] [3,5,8,10,13,18,25,30] (by decide +kernel)
    (branch50 sh nf)
    (branch51 sh nf)
    (branch52 sh nf)
    (branch53 sh nf)

theorem branch55 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,13,17,20,24,27,30] [1,3,10,16,19,23,28,31] [2,5,8,12,15,21,26,29] [4,7,9,11,14,18,22,25] (by decide +kernel)
    (branch43 sh nf)
    (branch47 sh nf)
    (branch49 sh nf)
    (branch54 sh nf)

theorem branch56 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,10,12,15,18,20,23,26] [1,4,8,16,21,24,28,31] [2,6,9,11,14,19,25,29] [3,5,7,13,17,22,27,30] (by decide +kernel)
    (branch20 sh nf)
    (branch33 sh nf)
    (branch38 sh nf)
    (branch55 sh nf)

theorem branch57 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,15,18,22,25,28],[0,10,14,15,18,20,23,27],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,8,13,18,22,25,29] [2,5,9,14,17,23,26,31] [0,4,11,15,19,21,24,30] [1,7,10,12,16,20,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,6,8,13,18,22,25,29],[0,7,11,15,18,22,25,28],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,11,15,19,21,24,30],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,10,12,16,20,27,28],[0,7,11,15,18,22,25,28],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch58 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,13,17,21,24,29],[0,10,14,15,18,20,23,27],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,10,15,18,24,28,29] [1,4,7,17,19,22,25,31] [2,5,8,12,21,23,26,27] [3,9,11,13,14,16,20,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,15,18,24,28,29],[3,5,9,13,17,21,24,29],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,7,17,19,22,25,31],[3,5,9,13,17,21,24,29],[0,10,14,15,18,20,23,27],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,8,12,21,23,26,27],[3,5,9,13,17,21,24,29],[0,10,14,15,18,20,23,27],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch59 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,14,19,23,26,30],[0,10,14,15,18,20,23,27],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,11,15,17,23,27,29] [1,5,8,14,18,21,25,31] [2,4,9,13,19,20,24,30] [3,6,10,12,16,22,26,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,15,17,23,27,29],[2,4,8,14,19,23,26,30],[0,10,14,15,18,20,23,27],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,8,14,18,21,25,31],[2,4,8,14,19,23,26,30],[0,10,14,15,18,20,23,27],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,10,12,16,22,26,28],[2,4,8,14,19,23,26,30],[0,10,14,15,18,20,23,27],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch60 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,12,16,20,27,31],[0,10,14,15,18,20,23,27],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,5,10,12,16,20,24,28] [2,7,8,14,17,21,27,30] [3,4,9,15,18,23,25,29] [0,6,11,13,19,22,26,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,5,10,12,16,20,24,28],[0,10,14,15,18,20,23,27],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,13,19,22,26,31],[1,6,10,12,16,20,27,31],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch61 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,14,15,18,20,23,27],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,11,15,18,22,25,28] [3,5,9,13,17,21,24,29] [2,4,8,14,19,23,26,30] [1,6,10,12,16,20,27,31] (by decide +kernel)
    (branch57 sh nf)
    (branch58 sh nf)
    (branch59 sh nf)
    (branch60 sh nf)

theorem branch62 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,12,19,25,29,31],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,15,18,23,24,28,29] [1,8,11,12,13,19,21,31] [2,4,9,10,16,22,27,30] [3,5,6,14,17,20,25,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,9,10,16,22,27,30],[1,4,7,12,19,25,29,31],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch63 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,18,22,25,27,31],[2,6,8,13,16,21,26,30],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,6,8,13,16,21,26,30],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,8,13,18,22,25,27,31],[2,6,8,13,16,21,26,30],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch64 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,13,16,21,26,30],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [5,6,10,11,15,17,20,23] [0,8,13,18,22,25,27,31] [1,4,7,12,19,26,29,30] [2,3,9,14,16,21,24,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch63 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch65 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,13,18,20,24,27,30],[3,5,9,11,17,22,24,28],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,10,12,19,20,25,28] [2,4,11,13,16,22,27,30] [3,5,8,14,18,21,24,31] [1,6,9,15,17,23,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,10,12,19,20,25,28],[3,5,9,11,17,22,24,28],[1,4,10,14,18,23,27,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,14,18,21,24,31],[0,9,13,18,20,24,27,30],[3,5,9,11,17,22,24,28],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch66 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,14,16,22,26,31],[3,5,9,11,17,22,24,28],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[2,5,7,14,16,22,26,31],[3,5,9,11,17,22,24,28],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[2,5,7,14,16,22,26,31],[3,5,9,11,17,22,24,28],[1,4,10,14,18,23,27,29]] (by decide +kernel)) (by decide +kernel))

theorem branch67 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,11,17,22,24,28],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,13,18,20,24,27,30] [1,6,10,12,15,21,25,28] [2,5,7,14,16,22,26,31] [3,4,8,11,17,19,23,29] (by decide +kernel)
    (branch65 sh nf)
    (fun h => discard sh (shrink h [[1,6,10,12,15,21,25,28],[3,5,9,11,17,22,24,28],[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (branch66 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch68 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,14,18,23,27,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,10,14,15,18,20,23,27] [1,4,7,12,19,25,29,31] [2,6,8,13,16,21,26,30] [3,5,9,11,17,22,24,28] (by decide +kernel)
    (branch61 sh nf)
    (branch62 sh nf)
    (branch64 sh nf)
    (branch67 sh nf)

theorem branch69 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,13,17,21,25,30],[0,6,13,17,21,25,29,31],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,19,23,27,30],[0,8,11,13,17,21,25,30],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[0,8,11,13,17,21,25,30],[0,6,13,17,21,25,29,31],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch70 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,7,16,19,22,27,31],[0,6,13,17,21,25,29,31],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[1,5,7,16,19,22,27,31],[0,6,13,17,21,25,29,31],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[1,5,7,16,19,22,27,31],[0,6,13,17,21,25,29,31],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch71 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,14,20,23,26,29],[0,6,13,17,21,25,29,31],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,7,9,12,16,21,24,28] [2,4,8,13,18,22,27,29] [0,6,11,15,19,23,25,31] [1,5,10,14,17,20,26,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,8,13,18,22,27,29],[0,6,13,17,21,25,29,31],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,15,19,23,25,31],[2,4,9,14,20,23,26,29],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,14,17,20,26,30],[2,4,9,14,20,23,26,29],[0,6,13,17,21,25,29,31],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch72 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,10,12,15,18,24,28],[0,6,13,17,21,25,29,31],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,6,10,12,15,18,24,28],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch73 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,13,17,21,25,29,31],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,11,13,17,21,25,30] [1,5,7,16,19,22,27,31] [2,4,9,14,20,23,26,29] [3,6,10,12,15,18,24,28] (by decide +kernel)
    (branch69 sh nf)
    (branch70 sh nf)
    (branch71 sh nf)
    (branch72 sh nf)

theorem branch74 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,6,10,11,15,17,20,24],[1,4,10,12,20,24,28,30],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[5,6,10,11,15,17,20,24],[1,4,10,12,20,24,28,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[5,6,10,11,15,17,20,24],[1,4,10,12,20,24,28,30],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch75 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,18,22,26,27,31],[1,4,10,12,20,24,28,30],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,8,12,18,22,26,27,31],[1,4,10,12,20,24,28,30],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[1,4,10,12,20,24,28,30],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch76 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,12,20,24,28,30],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [5,6,10,11,15,17,20,24] [0,8,12,18,22,26,27,31] [1,4,7,13,19,23,28,30] [2,3,9,14,16,21,25,29] (by decide +kernel)
    (branch74 sh nf)
    (branch75 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch77 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,15,19,21,24,27],[2,5,8,14,16,19,23,27],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[2,5,8,14,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,12,18,21,24,29],[1,4,12,15,19,21,24,27],[2,5,8,14,16,19,23,27],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[1,4,12,15,19,21,24,27],[2,5,8,14,16,19,23,27],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch78 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,14,16,19,23,27],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,14,17,20,23,29,31] [1,4,12,15,19,21,24,27] [2,5,9,11,16,18,26,28] [3,6,8,10,13,22,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch77 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch79 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,12,18,20,24,26,28],[3,7,9,11,15,18,22,26],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[0,10,12,18,20,24,26,28],[3,7,9,11,15,18,22,26],[3,5,8,13,16,21,26,30],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,10,12,18,20,24,26,28],[3,7,9,11,15,18,22,26],[3,5,8,13,16,21,26,30],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,7,9,11,15,18,22,26],[3,5,8,13,16,21,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch80 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,11,15,18,22,26],[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,10,12,18,20,24,26,28] [1,4,9,17,19,25,27,30] [2,5,7,14,15,21,23,31] [3,6,8,11,13,16,22,29] (by decide +kernel)
    (branch79 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch81 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,13,16,21,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,13,17,21,25,29,31] [1,4,10,12,20,24,28,30] [2,5,8,14,16,19,23,27] [3,7,9,11,15,18,22,26] (by decide +kernel)
    (branch73 sh nf)
    (branch76 sh nf)
    (branch78 sh nf)
    (branch80 sh nf)

theorem branch82 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,15,19,23,25,29],[0,9,12,16,19,22,25,30],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,5,9,15,19,23,25,29],[2,6,9,11,15,20,25,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch83 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,14,17,20,24,31],[0,9,12,16,19,22,25,30],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,7,11,14,17,20,24,31],[2,6,9,11,15,20,25,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,7,11,14,17,20,24,31],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,7,11,14,17,20,24,31],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,7,11,14,17,20,24,31],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch84 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,10,12,18,22,27,30],[0,9,12,16,19,22,25,30],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,8,12,16,22,27,31] [1,7,10,13,17,20,26,28] [0,6,9,14,19,21,25,29] [2,4,11,15,18,23,24,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,14,19,21,25,29],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,11,15,18,23,24,30],[0,9,12,16,19,22,25,30],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch85 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,16,19,22,25,30],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,9,15,19,23,25,29] [0,7,11,14,17,20,24,31] [3,4,10,12,18,22,27,30] [1,6,8,13,16,21,26,28] (by decide +kernel)
    (branch82 sh nf)
    (branch83 sh nf)
    (branch84 sh nf)
    (fun h => discard sh (shrink h [[1,6,8,13,16,21,26,28],[0,9,12,16,19,22,25,30],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch86 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,13,17,21,26,29],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,13,17,20,24,29,31] [1,4,10,12,14,26,28,30] [2,5,6,16,19,21,22,25] [3,7,8,11,15,18,23,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,13,17,20,24,29,31],[1,5,10,13,17,21,26,29],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,12,14,26,28,30],[1,5,10,13,17,21,26,29],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,6,16,19,21,22,25],[1,5,10,13,17,21,26,29],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,7,8,11,15,18,23,27],[1,5,10,13,17,21,26,29],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch87 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,6,16,19,21,22,25],[2,4,8,14,20,24,28,31],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[2,5,6,16,19,21,22,25],[2,6,9,11,15,20,25,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[2,5,6,16,19,21,22,25],[2,4,8,14,20,24,28,31],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch88 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,14,20,24,28,31],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,14,17,20,24,29,31] [1,4,10,12,13,26,28,30] [2,5,6,16,19,21,22,25] [3,7,8,11,15,18,23,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch87 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch89 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,7,11,15,18,23,27],[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,16,18,19,25,29,30] [1,5,8,13,23,24,27,31] [2,4,9,14,17,21,26,28] [3,7,10,11,12,15,20,22] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,9,14,17,21,26,28],[3,6,7,11,15,18,23,27],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

end EightTree
end EMC.General
