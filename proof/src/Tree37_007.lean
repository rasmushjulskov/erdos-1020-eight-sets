import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch187 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,12,15,17,20,24,28],[0,5,12,16,20,24,28,30],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[0,10,12,15,17,20,24,28],[6,8,10,11,14,17,20,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[0,10,12,15,17,20,24,28],[0,5,12,16,20,24,28,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,10,12,15,17,20,24,28],[0,5,12,16,20,24,28,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,10,12,15,17,20,24,28],[0,5,12,16,20,24,28,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch188 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,6,14,21,25,29,31],[0,5,12,16,20,24,28,30],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,5,6,14,21,25,29,31],[6,8,10,11,14,17,20,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[1,5,6,14,21,25,29,31],[0,5,12,16,20,24,28,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[1,5,6,14,21,25,29,31],[0,5,12,16,20,24,28,30],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch189 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,8,11,16,22,27,30],[0,5,12,16,20,24,28,30],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,4,8,11,16,22,27,30],[6,8,10,11,14,17,20,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[3,4,8,11,16,22,27,30],[0,5,12,16,20,24,28,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[3,4,8,11,16,22,27,30],[0,5,12,16,20,24,28,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch190 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,12,16,20,24,28,30],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,12,15,17,20,24,28] [1,5,6,14,21,25,29,31] [2,7,9,13,18,19,23,26] [3,4,8,11,16,22,27,30] (by decide +kernel)
    (branch187 sh nf)
    (branch188 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch189 sh nf)

theorem branch191 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,12,16,22,24,29,30],[1,3,8,17,21,25,29,31],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,3,8,17,21,25,29,31],[6,8,10,11,14,17,20,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,5,12,16,22,24,29,30],[1,3,8,17,21,25,29,31],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch192 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,10,14,15,19,23,26],[1,3,8,17,21,25,29,31],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,7,11,15,17,22,26,28] [0,4,10,14,16,21,25,31] [2,6,9,13,19,23,27,30] [3,5,8,12,18,20,24,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,10,14,16,21,25,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch193 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,8,17,21,25,29,31],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,12,16,22,24,29,30] [1,4,7,13,20,25,28,31] [2,8,10,14,15,19,23,26] [3,6,9,11,17,18,21,27] (by decide +kernel)
    (branch191 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch192 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch194 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,13,16,19,23,27,31],[2,7,10,13,15,19,23,27],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,7,11,15,17,22,26,28] [0,4,10,14,16,21,25,31] [2,6,9,13,19,23,27,30] [3,5,8,12,18,20,24,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,7,11,15,17,22,26,28],[0,6,13,16,19,23,27,31],[2,7,10,13,15,19,23,27],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,10,14,16,21,25,31],[2,7,10,13,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,12,18,20,24,29],[0,6,13,16,19,23,27,31],[2,7,10,13,15,19,23,27],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch195 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,8,9,10,14,17,22,26],[2,7,10,13,15,19,23,27],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[3,8,9,10,14,17,22,26],[2,7,10,13,15,19,23,27],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[3,8,9,10,14,17,22,26],[2,7,10,13,15,19,23,27],[0,9,14,18,21,24,26,29],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch196 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,10,13,15,19,23,27],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,13,16,19,23,27,31] [1,4,12,15,18,21,25,29] [2,5,7,11,20,24,28,30] [3,8,9,10,14,17,22,26] (by decide +kernel)
    (branch194 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch195 sh nf)

theorem branch197 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,11,13,14,19,21,25],[4,6,9,11,14,18,22,26],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,8,11,13,14,19,21,25],[4,6,9,11,14,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,8,11,13,14,19,21,25],[4,6,9,11,14,18,22,26],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch198 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,9,11,14,18,22,26],[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,12,17,23,27,28,29] [1,7,9,15,16,20,24,30] [2,8,11,13,14,19,21,25] [3,5,6,10,18,22,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch197 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch199 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,14,18,21,24,26,29],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,12,16,20,24,28,30] [1,3,8,17,21,25,29,31] [2,7,10,13,15,19,23,27] [4,6,9,11,14,18,22,26] (by decide +kernel)
    (branch190 sh nf)
    (branch193 sh nf)
    (branch196 sh nf)
    (branch198 sh nf)

theorem branch200 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,13,17,21,24,27,30],[1,8,11,13,16,19,22,27],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,12,16,18,22,30,31] [1,4,11,15,19,21,26,29] [2,5,6,13,20,25,27,28] [3,8,9,10,14,17,23,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch201 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,11,15,19,26,31],[1,8,11,13,16,19,22,27],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[3,5,7,11,15,19,26,31],[1,8,11,13,16,19,22,27],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch202 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,16,20,23,25,29],[1,8,11,13,16,19,22,27],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,10,11,16,17,27,29],[1,4,8,16,20,23,25,29],[1,8,11,13,16,19,22,27],[6,8,10,11,14,17,20,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,12,22,23,28,30,31],[1,4,8,16,20,23,25,29],[1,8,11,13,16,19,22,27],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[1,4,8,16,20,23,25,29],[1,8,11,13,16,19,22,27],[6,8,10,11,14,17,20,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch203 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,11,13,16,19,22,27],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,13,17,21,24,27,30] [3,5,7,11,15,19,26,31] [2,6,9,12,14,18,22,28] [1,4,8,16,20,23,25,29] (by decide +kernel)
    (branch200 sh nf)
    (branch201 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch202 sh nf)

theorem branch204 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,12,17,23,26,29,30],[2,4,6,12,17,23,28,31],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,11,12,15,21,22,25,27] [1,4,6,16,19,24,30,31] [2,7,9,10,13,23,26,28] [3,5,8,14,17,18,20,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch205 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,9,11,14,18,22,27],[2,4,6,12,17,23,28,31],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[4,6,9,11,14,18,22,27],[2,4,6,12,17,23,28,31],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[4,6,9,11,14,18,22,27],[2,4,6,12,17,23,28,31],[2,4,10,14,18,22,26,29],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch206 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,10,16,20,24,25,28],[2,4,6,12,17,23,28,31],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,14,16,17,25,27],[1,3,10,16,20,24,25,28],[2,4,6,12,17,23,28,31],[6,8,10,11,14,17,20,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[1,3,10,16,20,24,25,28]] (by decide +kernel)) (by decide +kernel))

theorem branch207 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,12,17,23,28,31],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,12,17,23,26,29,30] [4,6,9,11,14,18,22,27] [1,3,10,16,20,24,25,28] [2,5,8,13,15,19,21,31] (by decide +kernel)
    (branch204 sh nf)
    (branch205 sh nf)
    (branch206 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch208 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,12,19,22,25,29,30],[3,5,7,10,15,20,25,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[3,5,7,10,15,20,25,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch209 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,15,17,20,23,27],[3,5,7,10,15,20,25,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,10,11,16,17,27,29],[2,5,8,15,17,20,23,27],[3,5,7,10,15,20,25,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,12,22,23,28,30,31],[2,5,8,15,17,20,23,27],[3,5,7,10,15,20,25,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[2,5,8,15,17,20,23,27],[3,5,7,10,15,20,25,30],[6,8,10,11,14,17,20,25]] (by decide +kernel)) (by decide +kernel))

theorem branch210 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,10,11,14,18,21,26],[3,5,7,10,15,20,25,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,14,16,17,25,27],[3,6,10,11,14,18,21,26],[3,5,7,10,15,20,25,30],[2,4,10,14,18,22,26,29],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[1,6,10,15,19,23,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch211 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,10,15,20,25,30],[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,12,19,22,25,29,30] [1,4,9,13,16,24,28,31] [2,5,8,15,17,20,23,27] [3,6,10,11,14,18,21,26] (by decide +kernel)
    (branch208 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch209 sh nf)
    (branch210 sh nf)

theorem branch212 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,10,14,18,22,26,29],[6,8,10,11,14,17,20,25],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,14,18,21,24,26,29] [1,8,11,13,16,19,22,27] [2,4,6,12,17,23,28,31] [3,5,7,10,15,20,25,30] (by decide +kernel)
    (branch199 sh nf)
    (branch203 sh nf)
    (branch207 sh nf)
    (branch211 sh nf)

end Tree37
end EMC.General
