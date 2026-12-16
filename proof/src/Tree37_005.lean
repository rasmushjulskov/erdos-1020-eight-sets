import Strict
import Tree37_003
import Tree37_004

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch114 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,13,19,22,27,30],[0,3,9,18,23,26,29,31],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,3,9,18,23,26,29,31],[2,5,11,14,17,20,23,27],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,6,10,13,19,22,27,30],[0,3,9,18,23,26,29,31],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch115 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,9,18,23,26,29,31],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,3,7,14,17,24,25,31] [0,5,11,16,21,23,26,29] [1,6,10,13,19,22,27,30] [4,8,9,12,15,18,20,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch114 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch116 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,3,7,14,17,24,28,31],[1,4,12,16,19,22,25,28],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,5,11,14,17,20,23,27],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[2,3,7,14,17,24,28,31],[1,4,12,16,19,22,25,28],[2,5,11,14,17,20,23,27],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch117 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,12,13,15,18,20,25],[1,4,12,16,19,22,25,28],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,14,23,28,30,31] [1,9,12,13,16,22,24,26] [2,7,8,10,15,17,25,27] [3,4,6,18,19,20,21,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,10,15,17,25,27],[1,4,12,16,19,22,25,28],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch118 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,16,19,22,25,28],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,3,7,14,17,24,28,31] [0,5,10,16,21,23,26,30] [1,6,9,11,19,22,27,29] [4,8,12,13,15,18,20,25] (by decide +kernel)
    (branch116 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch117 sh nf)

theorem branch119 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,7,11,14,21,27,30],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,6,13,18,23,26,28] [0,3,9,19,21,27,30,31] [5,8,10,12,15,16,22,24] [1,7,11,14,17,20,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,6,13,18,23,26,28],[2,6,7,11,14,21,27,30],[2,5,11,14,17,20,23,27],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch120 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,10,17,22,25,28,30],[5,8,10,13,15,17,20,24],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,6,17,20,22,29,31] [1,8,11,16,19,21,25,27] [2,9,10,12,13,14,23,30] [3,4,7,15,18,24,26,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,6,17,20,22,29,31],[5,8,10,13,15,17,20,24],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch121 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,13,15,18,21,24,29],[5,8,10,13,15,17,20,24],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,12,21,23,24,25,29] [1,5,9,18,19,22,26,30] [2,6,8,14,16,17,20,28] [3,7,10,11,13,15,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch122 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,11,19,23,27,31],[5,8,10,13,15,17,20,24],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,10,11,16,17,27,29],[2,4,7,11,19,23,27,31],[5,8,10,13,15,17,20,24],[2,5,11,14,17,20,23,27],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,12,22,23,28,30,31],[2,4,7,11,19,23,27,31],[5,8,10,13,15,17,20,24],[2,5,11,14,17,20,23,27],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,14,18,19,21,25],[2,4,7,11,19,23,27,31],[5,8,10,13,15,17,20,24],[2,5,11,14,17,20,23,27],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[2,4,7,11,19,23,27,31],[5,8,10,13,15,17,20,24],[0,7,12,16,20,24,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch123 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,8,9,12,14,16,20,26],[5,8,10,13,15,17,20,24],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,13,15,17,20,24,27] [1,10,11,14,18,21,22,30] [2,5,7,12,16,23,28,31] [3,4,8,9,19,25,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,13,15,17,20,24,27],[3,8,9,12,14,16,20,26],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,7,12,16,23,28,31],[3,8,9,12,14,16,20,26],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch124 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,13,15,17,20,24],[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,17,22,25,28,30] [1,6,13,15,18,21,24,29] [2,4,7,11,19,23,27,31] [3,8,9,12,14,16,20,26] (by decide +kernel)
    (branch120 sh nf)
    (branch121 sh nf)
    (branch122 sh nf)
    (branch123 sh nf)

theorem branch125 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,11,14,17,20,23,27],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,9,18,23,26,29,31] [1,4,12,16,19,22,25,28] [2,6,7,11,14,21,27,30] [5,8,10,13,15,17,20,24] (by decide +kernel)
    (branch115 sh nf)
    (branch118 sh nf)
    (branch119 sh nf)
    (branch124 sh nf)

theorem branch126 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,11,17,24,28,30],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,11,16,24,27,29,31] [1,5,13,14,20,21,23,25] [2,6,8,10,17,19,26,28] [4,7,9,12,15,18,22,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,3,11,16,24,27,29,31],[2,4,6,11,17,24,28,30],[1,6,9,13,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,13,14,20,21,23,25],[2,4,6,11,17,24,28,30],[1,6,9,13,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,10,17,19,26,28],[2,4,6,11,17,24,28,30],[1,6,9,13,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[4,7,9,12,15,18,22,30],[2,4,6,11,17,24,28,30],[1,6,9,13,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch127 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,12,15,17,19,22,27],[0,3,7,20,23,27,29,31],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[2,8,12,15,17,19,22,27],[0,3,7,20,23,27,29,31],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch128 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,9,10,13,18,26,30],[0,3,7,20,23,27,29,31],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[4,7,9,10,13,18,26,30],[0,3,7,20,23,27,29,31],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch129 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,11,16,20,23,25,29],[0,3,7,20,23,27,29,31],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[0,5,11,16,20,23,25,29],[0,3,7,20,23,27,29,31],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,5,11,16,20,23,25,29],[0,3,7,20,23,27,29,31],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[0,5,11,16,20,23,25,29],[0,3,7,20,23,27,29,31],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[0,5,11,16,20,23,25,29],[0,3,7,20,23,27,29,31],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch130 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,7,20,23,27,29,31],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,8,12,15,17,19,22,27] [4,7,9,10,13,18,26,30] [0,5,11,16,20,23,25,29] [1,3,6,14,21,24,28,31] (by decide +kernel)
    (branch127 sh nf)
    (branch128 sh nf)
    (branch129 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch131 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,18,22,25,29,31],[5,8,10,13,15,18,21,25],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[5,8,10,13,15,18,21,25],[1,6,9,13,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch132 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,13,15,17,20,23,26],[5,8,10,13,15,18,21,25],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[1,6,13,15,17,20,23,26],[5,8,10,13,15,18,21,25],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch133 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,10,12,14,19,24,28],[5,8,10,13,15,18,21,25],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[2,8,10,12,14,19,24,28],[5,8,10,13,15,18,21,25],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch134 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,11,16,21,27,30],[5,8,10,13,15,18,21,25],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,3,9,15,18,22,28,29] [1,4,6,13,16,21,25,26] [0,12,14,17,20,23,24,27] [5,7,8,10,11,19,30,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,3,9,15,18,22,28,29],[3,5,7,11,16,21,27,30],[5,8,10,13,15,18,21,25],[1,6,9,13,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,6,13,16,21,25,26],[3,5,7,11,16,21,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch135 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,13,15,18,21,25],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,18,22,25,29,31] [1,6,13,15,17,20,23,26] [2,8,10,12,14,19,24,28] [3,5,7,11,16,21,27,30] (by decide +kernel)
    (branch131 sh nf)
    (branch132 sh nf)
    (branch133 sh nf)
    (branch134 sh nf)

theorem branch136 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,13,19,23,25,29,31],[1,9,12,14,16,19,22,26],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,9,12,14,16,19,22,26],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch137 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,12,14,16,19,22,26],[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,13,19,23,25,29,31] [1,5,11,15,18,21,24,27] [2,6,8,10,17,20,26,28] [4,7,9,12,14,16,22,30] (by decide +kernel)
    (branch136 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch138 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,13,19,22,26,29],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,6,11,17,24,28,30] [0,3,7,20,23,27,29,31] [5,8,10,13,15,18,21,25] [1,9,12,14,16,19,22,26] (by decide +kernel)
    (branch126 sh nf)
    (branch130 sh nf)
    (branch135 sh nf)
    (branch137 sh nf)

theorem branch139 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,7,16,24,28,30,31] [4,8,10,12,15,18,21,25] [2,5,11,14,17,20,23,27] [1,6,9,13,19,22,26,29] (by decide +kernel)
    (branch94 sh nf)
    (branch113 sh nf)
    (branch125 sh nf)
    (branch138 sh nf)

end Tree37
end EMC.General
