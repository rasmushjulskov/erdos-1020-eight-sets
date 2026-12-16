import Strict
import Tree37_018

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch425 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,11,19,24,28,29,31],[2,4,6,9,16,24,28,30],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,12,15,20,24,30,31] [1,4,7,13,22,25,27,28] [2,8,10,14,16,19,23,26] [3,6,9,11,17,18,21,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch426 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,14,17,21,27,30],[2,4,6,9,16,24,28,30],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,12,22,23,28,30,31],[1,5,8,14,17,21,27,30],[2,4,6,9,16,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,14,18,19,21,25],[1,5,8,14,17,21,27,30],[2,4,6,9,16,24,28,30],[1,4,12,16,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[1,5,8,14,17,21,27,30],[2,4,6,9,16,24,28,30]] (by decide +kernel)) (by decide +kernel))

theorem branch427 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,13,15,20,23,26],[2,4,6,9,16,24,28,30],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[2,6,10,13,15,20,23,26],[2,4,6,9,16,24,28,30],[1,4,12,16,20,24,28,30]] (by decide +kernel)) (by decide +kernel))

theorem branch428 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,9,12,16,18,22,25],[2,4,6,9,16,24,28,30],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,13,17,24,25,27,29] [1,6,8,12,20,21,28,30] [2,5,10,15,16,19,22,23] [3,4,7,11,14,18,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,15,16,19,22,23],[4,7,9,12,16,18,22,25],[2,4,6,9,16,24,28,30],[1,4,12,16,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,7,11,14,18,26,31],[4,7,9,12,16,18,22,25],[2,4,6,9,16,24,28,30],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch429 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,9,16,24,28,30],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,11,19,24,28,29,31] [1,5,8,14,17,21,27,30] [2,6,10,13,15,20,23,26] [4,7,9,12,16,18,22,25] (by decide +kernel)
    (branch425 sh nf)
    (branch426 sh nf)
    (branch427 sh nf)
    (branch428 sh nf)

theorem branch430 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,15,16,19,23,24],[3,4,6,10,16,22,26,30],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[2,5,10,15,16,19,23,24],[3,4,6,10,16,22,26,30],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[2,5,10,15,16,19,23,24],[3,4,6,10,16,22,26,30],[3,8,10,13,15,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[2,5,10,15,16,19,23,24],[3,4,6,10,16,22,26,30],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch431 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,6,10,16,22,26,30],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,13,18,22,25,27,30] [1,6,8,12,20,21,28,29] [2,5,10,15,16,19,23,24] [3,4,7,11,14,17,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch430 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch432 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,12,15,19,23,29],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,11,13,18,21,22,26,29] [1,8,12,15,16,17,20,25] [2,4,7,9,19,23,27,30] [3,5,6,10,14,24,28,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,7,9,19,23,27,30],[2,5,9,12,15,19,23,29],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch433 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,16,17,21,23,28,31],[1,7,11,14,17,20,24,28],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,11,12,15,21,22,25,27] [1,4,6,16,19,24,30,31] [2,7,9,10,13,23,26,28] [3,5,8,14,17,18,20,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,6,16,19,24,30,31],[0,9,16,17,21,23,28,31],[1,7,11,14,17,20,24,28],[3,8,10,13,15,18,21,25],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch434 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,11,13,22,27,30],[1,7,11,14,17,20,24,28],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,8,10,14,16,19,29] [0,9,13,17,24,26,28,30] [2,3,11,15,18,25,27,31] [4,6,7,12,20,21,22,23] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,5,8,10,14,16,19,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,9,13,17,24,26,28,30],[2,6,8,11,13,22,27,30],[1,7,11,14,17,20,24,28],[3,8,10,13,15,18,21,25],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch435 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,14,17,20,24,28],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,16,17,21,23,28,31] [1,4,10,14,18,20,25,26] [2,6,8,11,13,22,27,30] [3,5,7,12,15,19,24,29] (by decide +kernel)
    (branch433 sh nf)
    (fun h => discard sh (shrink h [[1,4,10,14,18,20,25,26],[1,7,11,14,17,20,24,28],[3,8,10,13,15,18,21,25],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (branch434 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch436 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,10,17,21,23,29,31],[0,8,13,18,21,25,27,31],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,14,16,20,22,26,28] [1,8,9,11,21,23,27,31] [2,6,10,13,17,19,25,29] [3,5,7,12,15,18,24,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,14,16,20,22,26,28],[0,5,10,17,21,23,29,31],[3,8,10,13,15,18,21,25],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,10,13,17,19,25,29],[0,5,10,17,21,23,29,31],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,12,15,18,24,30],[0,5,10,17,21,23,29,31],[3,8,10,13,15,18,21,25],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch437 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,11,15,18,20,24,27],[0,8,13,18,21,25,27,31],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,10,11,16,20,22,28] [3,5,6,14,17,23,25,31] [1,4,9,13,18,21,27,29] [0,8,12,15,19,24,26,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,13,18,21,27,29],[0,8,13,18,21,25,27,31],[3,8,10,13,15,18,21,25],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,8,12,15,19,24,26,30],[1,8,11,15,18,20,24,27],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch438 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,3,7,13,19,25,28,30],[0,8,13,18,21,25,27,31],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,12,21,23,24,25,29] [1,5,9,18,19,22,26,30] [2,6,8,14,16,17,20,28] [3,7,10,11,13,15,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,14,16,17,20,28],[2,3,7,13,19,25,28,30],[0,8,13,18,21,25,27,31],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch439 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,9,12,14,16,22,26],[0,8,13,18,21,25,27,31],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,13,15,17,20,24,27] [1,10,11,14,18,21,22,30] [2,5,7,12,16,23,28,31] [3,4,8,9,19,25,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,13,15,17,20,24,27],[4,6,9,12,14,16,22,26],[3,8,10,13,15,18,21,25],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,7,12,16,23,28,31],[4,6,9,12,14,16,22,26],[0,8,13,18,21,25,27,31],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch440 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,18,21,25,27,31],[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,17,21,23,29,31] [1,8,11,15,18,20,24,27] [2,3,7,13,19,25,28,30] [4,6,9,12,14,16,22,26] (by decide +kernel)
    (branch436 sh nf)
    (branch437 sh nf)
    (branch438 sh nf)
    (branch439 sh nf)

theorem branch441 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,8,10,13,15,18,21,25],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,6,10,16,22,26,30] [2,5,9,12,15,19,23,29] [1,7,11,14,17,20,24,28] [0,8,13,18,21,25,27,31] (by decide +kernel)
    (branch431 sh nf)
    (branch432 sh nf)
    (branch435 sh nf)
    (branch440 sh nf)

theorem branch442 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,12,16,20,23,27,29],[0,3,16,20,23,26,28,31],[1,7,11,14,17,20,23,27],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,7,11,14,17,20,23,27],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch443 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,10,13,14,19,21,25],[0,3,16,20,23,26,28,31],[1,7,11,14,17,20,23,27],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,3,9,15,18,22,28,29] [1,4,6,13,16,21,25,26] [0,12,14,17,20,23,24,27] [5,7,8,10,11,19,30,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,6,13,16,21,25,26],[4,8,10,13,14,19,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch444 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,16,20,23,26,28,31],[1,7,11,14,17,20,23,27],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,12,16,20,23,27,29] [1,3,5,17,22,24,28,30] [2,6,9,11,15,18,26,31] [4,8,10,13,14,19,21,25] (by decide +kernel)
    (branch442 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch443 sh nf)

theorem branch445 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,11,17,22,25,29],[1,7,11,14,17,20,23,27],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,16,19,24,25,27,30] [1,4,10,14,17,21,23,31] [2,6,7,11,13,20,26,28] [3,8,9,12,15,18,22,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,14,17,21,23,31],[2,5,7,11,17,22,25,29],[1,7,11,14,17,20,23,27],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,7,11,13,20,26,28],[2,5,7,11,17,22,25,29],[1,7,11,14,17,20,23,27],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch446 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,12,15,19,27,30],[1,7,11,14,17,20,23,27],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,11,13,18,21,22,26,29] [1,8,12,15,16,17,20,25] [2,4,7,9,19,23,27,30] [3,5,6,10,14,24,28,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,7,9,19,23,27,30],[1,6,9,12,15,19,27,30],[1,7,11,14,17,20,23,27],[1,4,12,16,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch447 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,16,17,22,23,28,29],[4,8,10,13,14,18,21,24],[1,7,11,14,17,20,23,27],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,3,9,15,18,22,28,29] [1,4,6,13,16,21,25,26] [0,12,14,17,20,23,24,27] [5,7,8,10,11,19,30,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,6,13,16,21,25,26],[0,9,16,17,22,23,28,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch448 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,10,13,14,18,21,24],[1,7,11,14,17,20,23,27],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,16,17,22,23,28,29] [1,4,10,15,18,19,25,26] [2,6,8,11,13,21,27,30] [3,5,7,12,14,20,24,31] (by decide +kernel)
    (branch447 sh nf)
    (fun h => discard sh (shrink h [[1,4,10,15,18,19,25,26],[4,8,10,13,14,18,21,24],[1,7,11,14,17,20,23,27],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch449 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,14,17,20,23,27],[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,16,20,23,26,28,31] [2,5,7,11,17,22,25,29] [1,6,9,12,15,19,27,30] [4,8,10,13,14,18,21,24] (by decide +kernel)
    (branch444 sh nf)
    (branch445 sh nf)
    (branch446 sh nf)
    (branch448 sh nf)

theorem branch471 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,16,20,24,28,30],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,6,9,16,24,28,30] [3,8,10,13,15,18,21,25] [1,7,11,14,17,20,23,27] [0,5,12,19,22,26,29,31] (by decide +kernel)
    (branch429 sh nf)
    (branch441 sh nf)
    (branch449 sh nf)
    (branch470 sh nf)

end Tree37
end EMC.General
