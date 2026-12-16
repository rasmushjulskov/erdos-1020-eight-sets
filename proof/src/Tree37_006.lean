import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch140 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,14,19,23,27,31],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[2,5,10,14,19,23,27,31],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[2,5,10,14,19,23,27,31],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[2,5,10,14,19,23,27,31],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch141 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,8,15,18,22,24,30],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,14,16,20,22,26,28] [1,8,9,11,21,23,27,31] [2,6,10,13,17,19,25,29] [3,5,7,12,15,18,24,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,14,16,20,22,26,28],[3,4,8,15,18,22,24,30],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,9,11,21,23,27,31],[3,4,8,15,18,22,24,30],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,10,13,17,19,25,29],[3,4,8,15,18,22,24,30],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,12,15,18,24,30],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch142 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,12,16,20,25,28] [2,5,10,14,19,23,27,31] [3,4,8,15,18,22,24,30] [1,6,9,13,17,21,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,12,16,20,25,28],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (branch140 sh nf)
    (branch141 sh nf)
    (fun h => discard sh (shrink h [[1,6,9,13,17,21,26,29],[0,6,12,15,18,21,25,29],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch143 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,12,16,19,22,26,30],[3,4,7,11,16,22,27,31],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,14,16,20,22,26,28] [1,8,9,11,21,23,27,31] [2,6,10,13,17,19,25,29] [3,5,7,12,15,18,24,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,14,16,20,22,26,28],[0,6,12,16,19,22,26,30],[3,4,7,11,16,22,27,31],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,9,11,21,23,27,31],[0,6,12,16,19,22,26,30],[3,4,7,11,16,22,27,31],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,10,13,17,19,25,29],[0,6,12,16,19,22,26,30],[3,4,7,11,16,22,27,31],[3,7,10,12,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,12,15,18,24,30],[0,6,12,16,19,22,26,30],[3,4,7,11,16,22,27,31],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch144 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,11,15,17,21,25,28],[3,4,7,11,16,22,27,31],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,17,18,21,22,25,29] [1,7,11,14,15,20,23,30] [2,5,9,12,19,26,27,28] [3,6,8,10,13,16,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch145 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,14,20,23,27,31],[3,4,7,11,16,22,27,31],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,3,12,16,18,22,25,28] [0,5,10,17,23,26,27,29] [4,6,7,11,13,15,20,30] [1,8,9,14,19,21,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch146 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,10,13,18,24,29],[3,4,7,11,16,22,27,31],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,8,14,20,23,24,28] [0,5,11,17,21,26,29,31] [3,4,6,12,13,18,22,27] [1,9,10,15,16,19,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,7,8,14,20,23,24,28],[3,5,7,10,13,18,24,29],[3,4,7,11,16,22,27,31],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,11,17,21,26,29,31],[3,5,7,10,13,18,24,29],[3,4,7,11,16,22,27,31],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,12,13,18,22,27],[3,5,7,10,13,18,24,29],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,9,10,15,16,19,25,30],[3,5,7,10,13,18,24,29],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch147 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,11,16,22,27,31],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,12,16,19,22,26,30] [1,8,11,15,17,21,25,28] [2,4,9,14,20,23,27,31] [3,5,7,10,13,18,24,29] (by decide +kernel)
    (branch143 sh nf)
    (branch144 sh nf)
    (branch145 sh nf)
    (branch146 sh nf)

theorem branch148 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,14,16,20,24,28],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,8,14,17,22,27,29] [1,6,11,13,16,21,25,30] [2,4,10,12,18,20,26,31] [3,5,9,15,19,23,24,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,8,14,17,22,27,29],[0,7,11,14,16,20,24,28],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,13,16,21,25,30],[0,7,11,14,16,20,24,28],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,10,12,18,20,26,31],[0,7,11,14,16,20,24,28],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,9,15,19,23,24,28],[0,7,11,14,16,20,24,28],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch149 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,10,12,16,21,26,30],[2,5,10,15,19,23,26,29],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,10,12,19,20,25,28] [2,4,11,13,16,22,27,30] [3,5,8,14,18,21,24,31] [1,6,9,15,17,23,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,10,12,19,20,25,28],[3,4,10,12,16,21,26,30],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,11,13,16,22,27,30],[3,4,10,12,16,21,26,30],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,15,17,23,26,29],[3,4,10,12,16,21,26,30],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch150 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,15,19,23,26,29],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,10,12,16,21,26,30] [1,6,9,14,17,23,27,29] [0,7,11,15,18,20,24,31] [2,5,8,13,19,22,25,28] (by decide +kernel)
    (branch149 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,15,18,20,24,31],[2,5,10,15,19,23,26,29],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,25,28],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch151 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,8,13,18,22,25,30],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,12,14,20,25,26,31] [1,5,11,15,21,22,24,28] [2,4,8,17,18,19,27,30] [3,7,9,10,13,16,23,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch152 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,12,17,21,27,31],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,9,16,17,20,22,29] [1,5,10,14,23,26,28,31] [2,4,11,15,18,24,25,27] [3,6,7,12,13,19,21,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,9,16,17,20,22,29],[1,6,9,12,17,21,27,31],[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,11,15,18,24,25,27],[1,6,9,12,17,21,27,31],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch153 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,10,13,17,20,24,28],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,14,16,20,24,28] [2,5,10,15,19,23,26,29] [3,4,8,13,18,22,25,30] [1,6,9,12,17,21,27,31] (by decide +kernel)
    (branch148 sh nf)
    (branch150 sh nf)
    (branch151 sh nf)
    (branch152 sh nf)

theorem branch154 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,10,18,23,27,31],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,13,16,19,23,27,28] [1,7,11,12,18,21,26,31] [2,4,9,15,17,22,24,30] [3,5,8,10,14,20,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch155 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,8,15,17,21,25,28],[1,8,11,14,17,21,25,28],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,9,16,17,20,22,29] [1,5,10,14,23,26,28,31] [2,4,11,15,18,24,25,27] [3,6,7,12,13,19,21,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,9,16,17,20,22,29],[3,4,8,15,17,21,25,28],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,12,13,19,21,30],[3,4,8,15,17,21,25,28],[1,8,11,14,17,21,25,28],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch156 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,13,18,23,27,31],[1,8,11,14,17,21,25,28],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,6,9,13,18,23,27,31],[3,7,10,12,14,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch157 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,14,19,22,26,30],[1,8,11,14,17,21,25,28],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[0,7,11,14,19,22,26,30],[1,8,11,14,17,21,25,28],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,7,11,14,19,22,26,30],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[0,7,11,14,19,22,26,30],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[0,7,11,14,19,22,26,30],[1,8,11,14,17,21,25,28],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch158 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,11,14,17,21,25,28],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,8,15,17,21,25,28] [1,6,9,13,18,23,27,31] [0,7,11,14,19,22,26,30] [2,5,10,12,16,20,24,29] (by decide +kernel)
    (branch155 sh nf)
    (branch156 sh nf)
    (branch157 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch159 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,12,15,19,22,26,30],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,9,15,17,23,29,30] [1,8,12,13,16,19,25,28] [2,4,10,14,18,22,27,31] [3,5,7,11,20,21,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,9,15,17,23,29,30],[0,6,12,15,19,22,26,30],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,12,13,16,19,25,28],[0,6,12,15,19,22,26,30],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,10,14,18,22,27,31],[0,6,12,15,19,22,26,30],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,11,20,21,24,26],[0,6,12,15,19,22,26,30],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch160 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,13,16,20,24,29],[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,13,16,19,23,27,29] [1,7,11,12,17,21,26,31] [2,4,9,14,18,22,24,28] [3,5,8,10,15,20,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,13,16,19,23,27,29],[2,5,9,13,16,20,24,29],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,11,12,17,21,26,31],[2,5,9,13,16,20,24,29],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,9,14,18,22,24,28],[2,5,9,13,16,20,24,29],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,10,15,20,25,30],[2,5,9,13,16,20,24,29],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch161 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,14,19,23,26,30],[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,7,10,18,23,27,31] [1,8,11,14,17,21,25,28] [0,6,12,15,19,22,26,30] [2,5,9,13,16,20,24,29] (by decide +kernel)
    (branch154 sh nf)
    (branch158 sh nf)
    (branch159 sh nf)
    (branch160 sh nf)

theorem branch162 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,12,14,17,21,25],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,12,15,18,21,25,29] [3,4,7,11,16,22,27,31] [1,8,10,13,17,20,24,28] [2,5,9,14,19,23,26,30] (by decide +kernel)
    (branch142 sh nf)
    (branch147 sh nf)
    (branch153 sh nf)
    (branch161 sh nf)

end Tree37
end EMC.General
