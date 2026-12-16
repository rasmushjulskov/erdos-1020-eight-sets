import Eight03

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch180 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,11,16,24,29,31],[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,6,8,11,16,24,29,31],[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,6,8,11,16,24,29,31],[1,4,9,16,19,20,25,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch181 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,15,17,20,22,27],[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,9,12,15,17,20,22,27],[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,9,12,15,17,20,22,27],[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,9,12,15,17,20,22,27],[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,9,12,15,17,20,22,27],[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch182 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,14,19,25,28,30],[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,4,7,14,19,25,28,30],[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[1,4,7,14,19,25,28,30],[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[1,4,7,14,19,25,28,30],[1,4,9,16,19,20,25,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[1,4,7,14,19,25,28,30],[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch183 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,9,16,19,20,25,29],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,10,13,18,21,23,26] [3,6,8,11,16,24,29,31] [0,9,12,15,17,20,22,27] [1,4,7,14,19,25,28,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch180 sh nf)
    (branch181 sh nf)
    (branch182 sh nf)

theorem branch184 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,8,11,14,23,27,31] [0,2,12,17,21,24,28,30] [5,7,10,13,15,18,22,26] [1,4,9,16,19,20,25,29] (by decide +kernel)
    (branch171 sh nf)
    (branch174 sh nf)
    (branch179 sh nf)
    (branch183 sh nf)

theorem branch185 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,14,17,22,26,31],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,3,6,18,20,23,27,30] [0,4,10,12,21,25,28,31] [2,8,11,14,17,19,22,26] [5,7,9,13,15,16,24,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,3,6,18,20,23,27,30],[1,5,8,14,17,22,26,31],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,11,14,17,19,22,26],[1,5,8,14,17,22,26,31],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[5,7,9,13,15,16,24,29],[1,5,8,14,17,22,26,31],[0,5,11,15,18,22,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch186 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,1,11,13,22,25,28,31],[0,4,9,15,19,23,27,30],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,1,11,13,22,25,28,31],[0,4,9,15,19,23,27,30],[0,5,11,15,18,22,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,1,11,13,22,25,28,31],[0,4,9,15,19,23,27,30],[0,5,11,15,18,22,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,1,11,13,22,25,28,31],[0,4,9,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,1,11,13,22,25,28,31],[0,4,9,15,19,23,27,30],[0,5,11,15,18,22,25,27],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch187 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,14,16,20,26,30],[0,4,9,15,19,23,27,30],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,14,16,20,26,30],[0,4,9,15,19,23,27,30],[0,5,11,15,18,22,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[3,5,9,14,16,20,26,30],[0,4,9,15,19,23,27,30],[0,5,11,15,18,22,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,5,9,14,16,20,26,30],[0,4,9,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[3,5,9,14,16,20,26,30],[0,4,9,15,19,23,27,30],[0,5,11,15,18,22,25,27],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch188 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,15,19,23,27,30],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,1,11,13,22,25,28,31] [2,7,8,15,18,19,23,27] [3,5,9,14,16,20,26,30] [4,6,10,12,17,21,24,29] (by decide +kernel)
    (branch186 sh nf)
    (fun h => discard sh (shrink h [[2,7,8,15,18,19,23,27],[0,4,9,15,19,23,27,30],[0,5,11,15,18,22,25,27],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch187 sh nf)
    (fun h => discard sh (shrink h [[4,6,10,12,17,21,24,29],[0,4,9,15,19,23,27,30],[0,5,11,15,18,22,25,27],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch189 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,12,18,21,24,28],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,6,13,23,27,29,30] [2,8,11,14,16,19,21,28] [5,9,10,12,15,17,20,24] [1,3,7,18,22,25,26,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,6,13,23,27,29,30],[2,6,10,12,18,21,24,28],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch190 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,13,17,20,24,28,31],[3,7,11,13,16,20,25,29],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,2,13,17,20,24,28,31],[3,7,11,13,16,20,25,29],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,2,13,17,20,24,28,31],[0,5,11,15,18,22,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch191 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,12,15,19,22,25],[3,7,11,13,16,20,25,29],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[5,7,10,12,15,19,22,25],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[5,7,10,12,15,19,22,25],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[5,7,10,12,15,19,22,25],[0,5,11,15,18,22,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch192 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,13,16,20,25,29],[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,8,11,16,21,27,30] [0,2,13,17,20,24,28,31] [5,7,10,12,15,19,22,25] [1,4,9,14,18,23,26,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch190 sh nf)
    (branch191 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch193 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,11,15,18,22,25,27],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,5,8,14,17,22,26,31] [0,4,9,15,19,23,27,30] [2,6,10,12,18,21,24,28] [3,7,11,13,16,20,25,29] (by decide +kernel)
    (branch185 sh nf)
    (branch188 sh nf)
    (branch189 sh nf)
    (branch192 sh nf)

theorem branch194 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,3,8,12,19,26,30,31] [4,7,10,13,16,20,23,29] [2,6,9,14,17,21,24,28] [0,5,11,15,18,22,25,27] (by decide +kernel)
    (branch149 sh nf)
    (branch170 sh nf)
    (branch184 sh nf)
    (branch193 sh nf)

theorem branch195 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,10,12,16,20,23,28] [2,7,11,13,17,19,22,26] [1,4,8,14,18,24,27,30] [0,5,9,15,21,25,29,31] (by decide +kernel)
    (branch56 sh nf)
    (branch110 sh nf)
    (branch136 sh nf)
    (branch194 sh nf)

theorem branch196 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,8,16,24,27,29,31],[0,5,10,16,21,26,29,31],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,8,12,20,25,27,30] [3,6,11,14,16,18,22,23] [2,4,9,13,19,21,28,29] [1,5,10,15,17,24,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch197 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,9,11,14,17,21,26],[0,5,10,16,21,26,29,31],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,4,8,12,16,21,24,28] [1,7,11,15,18,20,25,30] [0,6,9,14,19,23,26,31] [2,5,10,13,17,22,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,14,19,23,26,31],[5,7,9,11,14,17,21,26],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch198 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,12,15,18,20,23,28],[0,5,10,16,21,26,29,31],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,6,13,23,24,26,28] [0,3,7,18,21,29,30,31] [5,8,10,12,15,16,20,25] [1,9,11,14,17,19,22,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch199 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,13,19,22,25,30],[0,5,10,16,21,26,29,31],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,6,17,23,27,29,30] [1,9,10,14,16,19,21,28] [5,8,11,12,13,15,20,26] [2,3,7,18,22,24,25,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,6,17,23,27,29,30],[1,6,10,13,19,22,25,30],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch200 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,10,16,21,26,29,31],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,3,8,16,24,27,29,31] [5,7,9,11,14,17,21,26] [2,4,12,15,18,20,23,28] [1,6,10,13,19,22,25,30] (by decide +kernel)
    (branch196 sh nf)
    (branch197 sh nf)
    (branch198 sh nf)
    (branch199 sh nf)

theorem branch201 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,10,12,16,19,22,29],[1,6,11,15,18,22,25,27],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,13,18,24,25,30,31] [1,5,10,15,17,19,27,29] [2,6,8,12,20,21,22,23] [3,7,9,11,14,16,26,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch202 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,11,12,13,18,20,24],[0,4,9,20,23,26,28,31],[1,6,11,15,18,22,25,27],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[5,8,11,12,13,18,20,24],[0,4,9,20,23,26,28,31],[1,6,11,15,18,22,25,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch203 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,20,23,26,28,31],[1,6,11,15,18,22,25,27],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,6,17,23,27,29,30] [1,9,10,14,16,19,21,28] [5,8,11,12,13,18,20,24] [2,3,7,15,22,25,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch202 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch204 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,11,15,19,23,26,30],[3,6,11,13,15,18,21,25],[1,6,11,15,18,22,25,27],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,6,11,15,19,23,26,30],[3,6,11,13,15,18,21,25],[1,6,11,15,18,22,25,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,6,11,15,19,23,26,30],[3,6,11,13,15,18,21,25],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,6,11,15,19,23,26,30],[3,6,11,13,15,18,21,25],[1,6,11,15,18,22,25,27],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch205 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,8,13,18,22,25,29],[3,6,11,13,15,18,21,25],[1,6,11,15,18,22,25,27],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,4,8,13,18,22,25,29],[3,6,11,13,15,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch206 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,10,14,16,20,24,28],[3,6,11,13,15,18,21,25],[1,6,11,15,18,22,25,27],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,6,11,13,15,18,21,25],[1,6,11,15,18,22,25,27],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[1,7,10,14,16,20,24,28],[3,6,11,13,15,18,21,25],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch207 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,11,13,15,18,21,25],[1,6,11,15,18,22,25,27],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,11,15,19,23,26,30] [3,4,8,13,18,22,25,29] [1,7,10,14,16,20,24,28] [2,5,9,12,17,21,27,31] (by decide +kernel)
    (branch204 sh nf)
    (branch205 sh nf)
    (branch206 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch208 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,14,17,24,27,30],[1,6,11,15,18,22,25,27],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,7,10,12,18,21,23,26] [2,5,6,9,16,25,28,31] [4,8,11,13,15,17,20,24] [0,3,14,19,22,27,29,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch209 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,15,18,22,25,27],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,8,10,12,16,19,22,29] [0,4,9,20,23,26,28,31] [3,6,11,13,15,18,21,25] [2,5,7,14,17,24,27,30] (by decide +kernel)
    (branch201 sh nf)
    (branch203 sh nf)
    (branch207 sh nf)
    (branch208 sh nf)

theorem branch210 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,17,23,27,29,31],[2,4,8,13,19,23,28,30],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[0,4,9,17,23,27,29,31],[2,4,8,13,19,23,28,30],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch211 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,12,14,20,22,24,28],[2,4,8,13,19,23,28,30],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,6,13,18,25,26,28] [0,3,7,19,21,29,30,31] [5,8,10,12,15,16,22,24] [1,9,11,14,17,20,23,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch212 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,11,16,19,25,30],[2,4,8,13,19,23,28,30],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,12,21,23,24,25,29] [1,5,9,18,19,22,26,30] [2,6,8,14,16,17,20,28] [3,7,10,11,13,15,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,14,16,17,20,28],[2,6,8,11,16,19,25,30],[2,4,8,13,19,23,28,30],[0,9,12,16,20,23,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch213 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,13,15,18,21,26],[2,4,8,13,19,23,28,30],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,15,16,20,22,28,31] [1,2,12,21,24,25,26,30] [3,8,10,11,13,14,18,23] [4,5,7,9,17,19,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,8,10,11,13,14,18,23],[2,4,8,13,19,23,28,30],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch214 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,13,19,23,28,30],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,17,23,27,29,31] [1,5,12,14,20,22,24,28] [2,6,8,11,16,19,25,30] [3,7,10,13,15,18,21,26] (by decide +kernel)
    (branch210 sh nf)
    (branch211 sh nf)
    (branch212 sh nf)
    (branch213 sh nf)

theorem branch215 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,15,18,21,24,28],[3,7,9,12,14,17,20,24],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,13,18,22,25,30] [2,7,9,14,17,20,26,31] [1,6,11,15,16,23,24,29] [3,4,8,12,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,13,18,22,25,30],[3,7,9,12,14,17,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,14,17,20,26,31],[0,8,11,15,18,21,24,28],[3,7,9,12,14,17,20,24],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,15,16,23,24,29],[0,8,11,15,18,21,24,28],[3,7,9,12,14,17,20,24],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,12,19,21,27,28],[0,8,11,15,18,21,24,28],[3,7,9,12,14,17,20,24],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch216 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,16,19,23,27,31],[3,7,9,12,14,17,20,24],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,10,14,18,21,26,31] [2,5,11,12,16,20,25,29] [3,4,8,15,19,23,24,28] [1,7,9,13,17,22,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,14,18,21,26,31],[3,7,9,12,14,17,20,24],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch217 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,12,14,17,22,26,30],[3,7,9,12,14,17,20,24],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,9,16,20,24,27,29] [1,4,13,14,15,21,25,30] [2,6,10,12,17,18,22,31] [3,5,7,11,19,23,26,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,13,14,15,21,25,30],[3,7,9,12,14,17,20,24],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch218 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,10,13,20,25,29],[3,7,9,12,14,17,20,24],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,16,19,22,25,29] [1,8,11,13,17,21,26,28] [2,6,10,12,20,23,27,30] [3,4,7,9,14,18,24,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,15,16,19,22,25,29],[3,5,7,10,13,20,25,29],[3,7,9,12,14,17,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,11,13,17,21,26,28],[3,5,7,10,13,20,25,29],[3,7,9,12,14,17,20,24],[0,9,12,16,20,23,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,10,12,20,23,27,30],[3,5,7,10,13,20,25,29],[3,7,9,12,14,17,20,24],[0,9,12,16,20,23,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,7,9,14,18,24,31],[3,7,9,12,14,17,20,24],[0,9,12,16,20,23,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch219 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,12,14,17,20,24],[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,11,15,18,21,24,28] [1,6,9,16,19,23,27,31] [2,4,12,14,17,22,26,30] [3,5,7,10,13,20,25,29] (by decide +kernel)
    (branch215 sh nf)
    (branch216 sh nf)
    (branch217 sh nf)
    (branch218 sh nf)

theorem branch220 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,16,20,23,26,29],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,16,21,26,29,31] [1,6,11,15,18,22,25,27] [2,4,8,13,19,23,28,30] [3,7,9,12,14,17,20,24] (by decide +kernel)
    (branch200 sh nf)
    (branch209 sh nf)
    (branch214 sh nf)
    (branch219 sh nf)

theorem branch221 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,13,18,23,27,29],[2,4,8,13,20,24,28,30],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,4,6,13,18,23,27,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[2,4,6,13,18,23,27,29],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[2,4,6,13,18,23,27,29],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[2,4,6,13,18,23,27,29],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch222 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,7,19,24,28,30,31],[2,4,8,13,20,24,28,30],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[0,3,7,19,24,28,30,31],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[0,3,7,19,24,28,30,31],[2,4,8,13,20,24,28,30],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,3,7,19,24,28,30,31],[2,4,8,13,20,24,28,30],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch223 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,11,15,17,21,25],[2,4,8,13,20,24,28,30],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[5,8,10,11,15,17,21,25],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[5,8,10,11,15,17,21,25],[2,4,8,13,20,24,28,30],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch224 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,12,14,16,20,22,26],[2,4,8,13,20,24,28,30],[0,8,12,16,20,24,26,29],[1,6,11,15,19,24,28,31],[3,5,9,12,16,20,24,28]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,9,12,14,16,20,22,26],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[1,9,12,14,16,20,22,26],[2,4,8,13,20,24,28,30],[0,8,12,16,20,24,26,29],[3,5,9,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

end EightTree
end EMC.General
