import Eight04

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch225 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,13,20,24,28,30],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,6,13,18,23,27,29] [0,3,7,19,24,28,30,31] [5,8,10,11,15,17,21,25] [1,9,12,14,16,20,22,26] (by decide +kernel)
    (branch221 sh nf)
    (branch222 sh nf)
    (branch223 sh nf)
    (branch224 sh nf)

theorem branch226 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,9,15,18,22,29,31],[0,3,10,18,23,26,29,31],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,6,9,15,18,22,29,31],[0,3,10,18,23,26,29,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,6,9,15,18,22,29,31],[0,3,10,18,23,26,29,31],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch227 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,12,14,16,20,24,26],[0,3,10,18,23,26,29,31],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,8,12,14,16,20,24,26],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[1,8,12,14,16,20,24,26],[0,3,10,18,23,26,29,31],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch228 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,10,13,17,21,28,30],[0,3,10,18,23,26,29,31],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,4,10,13,17,21,28,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[2,4,10,13,17,21,28,30],[0,3,10,18,23,26,29,31],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[2,4,10,13,17,21,28,30],[0,3,10,18,23,26,29,31],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[2,4,10,13,17,21,28,30],[0,3,10,18,23,26,29,31],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch229 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,11,19,23,25,27],[0,3,10,18,23,26,29,31],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[3,5,7,11,19,23,25,27],[0,3,10,18,23,26,29,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch230 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,10,18,23,26,29,31],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,9,15,18,22,29,31] [1,8,12,14,16,20,24,26] [2,4,10,13,17,21,28,30] [3,5,7,11,19,23,25,27] (by decide +kernel)
    (branch226 sh nf)
    (branch227 sh nf)
    (branch228 sh nf)
    (branch229 sh nf)

theorem branch231 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,8,11,16,23,27,30],[5,7,9,11,14,17,21,25],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,10,16,17,19,30,31] [1,4,13,18,23,24,27,28] [2,7,9,14,15,22,25,29] [3,5,8,11,12,20,21,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,16,17,19,30,31],[3,4,8,11,16,23,27,30],[5,7,9,11,14,17,21,25],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,11,12,20,21,26],[3,4,8,11,16,23,27,30],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch232 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,14,18,22,25,29],[5,7,9,11,14,17,21,25],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[1,6,10,14,18,22,25,29],[5,7,9,11,14,17,21,25],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,6,10,14,18,22,25,29],[5,7,9,11,14,17,21,25],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[1,6,10,14,18,22,25,29],[5,7,9,11,14,17,21,25],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch233 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,13,17,21,26,31],[5,7,9,11,14,17,21,25],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,5,9,13,17,21,26,31],[5,7,9,11,14,17,21,25],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch234 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,12,15,19,20,24,28],[5,7,9,11,14,17,21,25],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[0,7,12,15,19,20,24,28],[5,7,9,11,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[0,7,12,15,19,20,24,28],[5,7,9,11,14,17,21,25],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,7,12,15,19,20,24,28],[5,7,9,11,14,17,21,25],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,7,12,15,19,20,24,28],[5,7,9,11,14,17,21,25],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch235 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,9,11,14,17,21,25],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,4,8,11,16,23,27,30] [1,6,10,14,18,22,25,29] [2,5,9,13,17,21,26,31] [0,7,12,15,19,20,24,28] (by decide +kernel)
    (branch231 sh nf)
    (branch232 sh nf)
    (branch233 sh nf)
    (branch234 sh nf)

theorem branch236 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,13,18,20,25,28,31],[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,10,13,14,16,24,29] [1,4,9,18,21,23,27,28] [2,7,8,12,22,26,30,31] [3,5,11,15,17,19,20,25] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,13,14,16,24,29],[0,4,13,18,20,25,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,18,21,23,27,28],[0,4,13,18,20,25,28,31],[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch237 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,15,19,22,24,26],[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[1,5,10,15,19,22,24,26],[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,5,10,15,19,22,24,26],[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[1,5,10,15,19,22,24,26],[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch238 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,12,16,21,27,30],[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,6,8,12,16,21,27,30],[1,6,12,15,16,19,22,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[2,6,8,12,16,21,27,30],[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch239 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,11,14,17,23,29],[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,7,9,11,14,17,23,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,7,9,11,14,17,23,29],[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[3,7,9,11,14,17,23,29],[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch240 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,12,15,16,19,22,27],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,13,18,20,25,28,31] [1,5,10,15,19,22,24,26] [2,6,8,12,16,21,27,30] [3,7,9,11,14,17,23,29] (by decide +kernel)
    (branch236 sh nf)
    (branch237 sh nf)
    (branch238 sh nf)
    (branch239 sh nf)

theorem branch241 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,8,13,20,24,28,30] [0,3,10,18,23,26,29,31] [5,7,9,11,14,17,21,25] [1,6,12,15,16,19,22,27] (by decide +kernel)
    (branch225 sh nf)
    (branch230 sh nf)
    (branch235 sh nf)
    (branch240 sh nf)

theorem branch242 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,12,15,17,20,25],[0,8,12,16,21,24,28,30],[1,5,9,14,18,23,25,30],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[5,7,10,12,15,17,20,25],[0,8,12,16,21,24,28,30],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[5,7,10,12,15,17,20,25],[0,8,12,16,21,24,28,30],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[5,7,10,12,15,17,20,25],[0,8,12,16,21,24,28,30],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch243 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,11,14,16,19,21,26],[0,8,12,16,21,24,28,30],[1,5,9,14,18,23,25,30],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[1,9,11,14,16,19,21,26],[0,8,12,16,21,24,28,30],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,9,11,14,16,19,21,26],[0,8,12,16,21,24,28,30],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[1,9,11,14,16,19,21,26],[0,8,12,16,21,24,28,30],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch244 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,16,21,24,28,30],[1,5,9,14,18,23,25,30],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,6,13,22,24,27,29] [0,3,8,18,23,28,30,31] [5,7,10,12,15,17,20,25] [1,9,11,14,16,19,21,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,6,13,22,24,27,29],[0,8,12,16,21,24,28,30],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,3,8,18,23,28,30,31],[0,8,12,16,21,24,28,30],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (branch242 sh nf)
    (branch243 sh nf)

theorem branch245 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,9,13,19,25,29,31],[1,5,9,14,18,23,25,30],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,13,16,21,22,26,29] [1,8,12,15,17,18,20,25] [2,4,7,11,19,23,27,30] [3,5,6,10,14,24,28,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,13,16,21,22,26,29],[1,3,9,13,19,25,29,31],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,12,15,17,18,20,25],[1,3,9,13,19,25,29,31],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,7,11,19,23,27,30],[1,3,9,13,19,25,29,31],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,6,10,14,24,28,31],[1,3,9,13,19,25,29,31],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch246 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,15,17,20,23,27],[1,5,9,14,18,23,25,30],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [5,6,10,11,15,18,19,26] [0,8,12,20,21,24,27,28] [1,4,7,13,17,23,30,31] [2,3,9,14,16,22,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[5,6,10,11,15,18,19,26],[2,5,7,15,17,20,23,27],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,8,12,20,21,24,27,28],[2,5,7,15,17,20,23,27],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,7,13,17,23,30,31],[2,5,7,15,17,20,23,27],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,3,9,14,16,22,25,29],[2,5,7,15,17,20,23,27],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch247 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,10,11,14,18,22,26],[1,5,9,14,18,23,25,30],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,13,18,20,23,26,30] [1,6,10,12,15,22,24,27] [2,5,7,14,16,19,28,29] [3,4,8,11,17,21,25,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,13,18,20,23,26,30],[4,6,10,11,14,18,22,26],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,10,12,15,22,24,27],[4,6,10,11,14,18,22,26],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,7,14,16,19,28,29],[4,6,10,11,14,18,22,26],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,11,17,21,25,31],[4,6,10,11,14,18,22,26],[1,5,9,14,18,23,25,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch248 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,9,14,18,23,25,30],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,12,16,21,24,28,30] [1,3,9,13,19,25,29,31] [2,5,7,15,17,20,23,27] [4,6,10,11,14,18,22,26] (by decide +kernel)
    (branch244 sh nf)
    (branch245 sh nf)
    (branch246 sh nf)
    (branch247 sh nf)

theorem branch249 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,13,16,21,27,30,31],[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,10,12,19,20,25,28] [2,4,11,13,16,22,27,30] [3,5,8,14,18,21,24,31] [1,6,9,15,17,23,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,10,12,19,20,25,28],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,15,17,23,26,29],[0,4,13,16,21,27,30,31],[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch250 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,15,19,22,26,29],[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[1,5,10,15,19,22,26,29],[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[1,5,10,15,19,22,26,29],[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[1,5,10,15,19,22,26,29],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[1,5,10,15,19,22,26,29],[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch251 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,12,18,20,23,25],[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[2,6,8,12,18,20,23,25],[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[2,6,8,12,18,20,23,25],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch252 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,11,14,17,24,28],[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[3,7,9,11,14,17,24,28],[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[3,7,9,11,14,17,24,28],[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,7,9,11,14,17,24,28],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch253 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,16,20,23,27,30],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,13,16,21,27,30,31] [1,5,10,15,19,22,26,29] [2,6,8,12,18,20,23,25] [3,7,9,11,14,17,24,28] (by decide +kernel)
    (branch249 sh nf)
    (branch250 sh nf)
    (branch251 sh nf)
    (branch252 sh nf)

theorem branch254 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,13,17,20,24,27,31],[1,4,12,15,19,22,25,29],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,6,10,13,17,19,22,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[0,9,13,17,20,24,27,31],[1,4,12,15,19,22,25,29],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,9,13,17,20,24,27,31],[1,4,12,15,19,22,25,29],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch255 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,6,15,19,22,23,26],[1,4,12,15,19,22,25,29],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[2,5,6,15,19,22,23,26]] (by decide +kernel)) (by decide +kernel))

theorem branch256 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,8,11,14,18,25,29],[1,4,12,15,19,22,25,29],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,20,21,22,24,29,31],[3,7,8,11,14,18,25,29],[1,4,12,15,19,22,25,29],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,14,16,17,25,27],[3,7,8,11,14,18,25,29],[1,4,12,15,19,22,25,29],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[1,4,12,15,19,22,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch257 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,15,19,22,25,29],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,13,17,20,24,27,31] [1,4,10,12,16,21,28,30] [2,5,6,15,19,22,23,26] [3,7,8,11,14,18,25,29] (by decide +kernel)
    (branch254 sh nf)
    (fun h => discard sh (shrink h [[1,4,10,12,16,21,28,30],[1,4,12,15,19,22,25,29],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (branch255 sh nf)
    (branch256 sh nf)

theorem branch258 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,14,18,21,25,28,31],[2,5,7,10,18,24,28,31],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[0,7,14,18,21,25,28,31],[2,5,7,10,18,24,28,31],[2,6,10,13,17,19,22,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[0,7,14,18,21,25,28,31],[2,5,7,10,18,24,28,31],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch259 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,16,19,22,27,29],[2,5,7,10,18,24,28,31],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,6,10,13,17,19,22,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[1,4,12,16,19,22,27,29],[2,5,7,10,18,24,28,31],[2,6,10,13,17,19,22,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch260 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,10,18,24,28,31],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,14,18,21,25,28,31] [1,4,12,16,19,22,27,29] [2,6,9,11,13,20,23,26] [3,5,8,10,15,17,24,30] (by decide +kernel)
    (branch258 sh nf)
    (branch259 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch261 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,11,14,17,21,26],[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,13,19,20,23,26,30] [1,6,10,12,14,22,24,27] [2,5,7,15,16,21,28,29] [3,4,8,11,17,18,25,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,10,12,14,22,24,27],[3,6,9,11,14,17,21,26],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch262 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,13,17,19,22,27],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,13,16,20,23,27,30] [1,4,12,15,19,22,25,29] [2,5,7,10,18,24,28,31] [3,6,9,11,14,17,21,26] (by decide +kernel)
    (branch253 sh nf)
    (branch257 sh nf)
    (branch260 sh nf)
    (branch261 sh nf)

theorem branch263 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,9,20,23,26,29,30],[0,7,9,16,22,25,28,31],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[0,3,9,20,23,26,29,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[0,3,9,20,23,26,29,30],[0,7,9,16,22,25,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch264 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,10,13,15,17,21,25],[0,7,9,16,22,25,28,31],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[0,7,9,16,22,25,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[4,7,10,13,15,17,21,25],[0,7,9,16,22,25,28,31],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch265 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,9,16,22,25,28,31],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,8,11,14,16,19,24,28] [2,5,6,12,18,22,27,31] [0,3,9,20,23,26,29,30] [4,7,10,13,15,17,21,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch263 sh nf)
    (branch264 sh nf)

theorem branch266 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,10,12,15,18,20,26],[1,4,11,15,19,23,26,29],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[4,6,10,12,15,18,20,26],[1,4,11,15,19,23,26,29],[3,4,7,11,15,21,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[4,6,10,12,15,18,20,26],[1,4,11,15,19,23,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,24,25,26],[4,6,10,12,15,18,20,26],[1,4,11,15,19,23,26,29],[3,4,7,11,15,21,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[4,6,10,12,15,18,20,26],[1,4,11,15,19,23,26,29],[3,4,7,11,15,21,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch267 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,19,22,24,27,31],[1,4,11,15,19,23,26,29],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,4,11,15,19,23,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[0,7,11,19,22,24,27,31],[1,4,11,15,19,23,26,29],[3,4,7,11,15,21,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,7,11,19,22,24,27,31],[1,4,11,15,19,23,26,29],[3,4,7,11,15,21,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,7,11,19,22,24,27,31],[1,4,11,15,19,23,26,29],[3,4,7,11,15,21,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch268 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,11,15,19,23,26,29],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [4,6,10,12,15,18,20,26] [0,7,11,19,22,24,27,31] [1,5,8,13,17,23,28,30] [2,3,9,14,16,21,25,29] (by decide +kernel)
    (branch266 sh nf)
    (branch267 sh nf)
    (fun h => discard sh (shrink h [[1,5,8,13,17,23,28,30],[1,4,11,15,19,23,26,29],[3,4,7,11,15,21,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,3,9,14,16,21,25,29],[1,4,11,15,19,23,26,29],[3,4,7,11,15,21,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch269 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,11,13,17,20,25],[2,5,6,13,18,21,27,30],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[5,7,10,11,13,17,20,25],[2,5,6,13,18,21,27,30],[3,4,7,11,15,21,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[5,7,10,11,13,17,20,25],[2,5,6,13,18,21,27,30],[3,4,7,11,15,21,28,31],[1,6,11,15,19,24,28,31]] (by decide +kernel)) (by decide +kernel))

end EightTree
end EMC.General
