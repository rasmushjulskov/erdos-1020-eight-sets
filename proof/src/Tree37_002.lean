import Strict
import Tree37_001

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch21 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,10,20,23,26,28,31],[2,6,11,15,17,19,23,26],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,3,10,20,23,26,28,31],[2,6,11,15,17,19,23,26],[2,4,7,13,20,24,28,30],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[0,3,10,20,23,26,28,31],[2,6,11,15,17,19,23,26],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch22 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,12,13,15,17,21,25],[2,6,11,15,17,19,23,26],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,18,21,27,28] [1,6,9,14,17,23,25,30] [0,7,11,15,19,22,26,29] [3,4,10,12,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,15,19,22,26,29],[4,7,12,13,15,17,21,25],[2,6,11,15,17,19,23,26],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch23 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,11,15,17,19,23,26],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,10,20,23,26,28,31] [1,5,8,14,18,22,27,30] [2,6,9,11,16,19,24,29] [4,7,12,13,15,17,21,25] (by decide +kernel)
    (branch21 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch22 sh nf)

theorem branch24 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,8,18,23,26,28,31],[5,7,10,12,14,18,22,27],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[5,7,10,12,14,18,22,27],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch25 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,10,13,17,21,25,30],[5,7,10,12,14,18,22,27],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,7,10,13,17,21,25,30],[5,7,10,12,14,18,22,27],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch26 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,11,15,22,27,29],[5,7,10,12,14,18,22,27],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[5,7,10,12,14,18,22,27],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch27 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,12,14,16,19,20,24],[5,7,10,12,14,18,22,27],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,14,16,20,22,26,28] [1,8,9,11,21,23,27,31] [2,6,10,13,17,19,25,29] [3,5,7,12,15,18,24,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,14,16,20,22,26,28],[3,5,12,14,16,19,20,24],[5,7,10,12,14,18,22,27],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,12,15,18,24,30],[3,5,12,14,16,19,20,24],[5,7,10,12,14,18,22,27],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch28 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,12,14,18,22,27],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,8,18,23,26,28,31] [1,7,10,13,17,21,25,30] [2,6,9,11,15,22,27,29] [3,5,12,14,16,19,20,24] (by decide +kernel)
    (branch24 sh nf)
    (branch25 sh nf)
    (branch26 sh nf)
    (branch27 sh nf)

theorem branch29 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,16,18,21,24,27],[0,4,9,16,21,24,28,30],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,9,12,16,18,21,24,27],[0,4,9,16,21,24,28,30],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch30 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,16,21,24,28,30],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,15,17,20,23,26] [4,5,8,10,13,19,28,31] [0,9,12,16,18,21,24,27] [1,3,6,14,22,25,29,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch29 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch31 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,10,18,23,25,28,29],[1,3,8,13,20,25,29,31],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,3,10,18,23,25,28,29],[1,3,8,13,20,25,29,31],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[0,3,10,18,23,25,28,29],[1,3,8,13,20,25,29,31],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch32 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,12,15,17,21,24,26],[1,3,8,13,20,25,29,31],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[1,3,8,13,20,25,29,31],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[1,8,12,15,17,21,24,26],[1,3,8,13,20,25,29,31],[2,4,7,13,20,24,28,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch33 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,8,13,20,25,29,31],[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,10,18,23,25,28,29] [1,8,12,15,17,21,24,26] [2,5,7,14,16,19,27,31] [4,6,9,11,13,20,22,30] (by decide +kernel)
    (branch31 sh nf)
    (branch32 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch34 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,13,20,24,28,30],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,11,15,17,19,23,26] [5,7,10,12,14,18,22,27] [0,4,9,16,21,24,28,30] [1,3,8,13,20,25,29,31] (by decide +kernel)
    (branch23 sh nf)
    (branch28 sh nf)
    (branch30 sh nf)
    (branch33 sh nf)

theorem branch35 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,13,21,24,28,30],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,16,27,29,30] [1,9,13,14,15,21,22,28] [2,6,8,10,19,24,26,31] [3,5,7,17,18,20,23,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,9,13,14,15,21,22,28],[0,4,9,13,21,24,28,30],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,17,18,20,23,25],[0,4,9,13,21,24,28,30],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch36 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,11,17,23,28,31],[1,5,7,10,20,27,29,31],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,4,7,11,17,23,28,31],[1,5,7,10,20,27,29,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[3,4,7,11,17,23,28,31],[1,5,7,10,20,27,29,31],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch37 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,7,10,20,27,29,31],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,7,11,17,23,28,31] [1,6,10,13,18,22,24,30] [2,5,9,14,16,21,26,29] [0,8,12,15,19,20,25,27] (by decide +kernel)
    (branch36 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,8,12,15,19,20,25,27],[1,5,7,10,20,27,29,31],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch38 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,14,19,22,24,29],[2,6,12,15,17,19,23,26],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,3,9,16,22,26,29,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,4,7,14,19,22,24,29],[2,6,12,15,17,19,23,26],[0,3,9,16,22,26,29,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch39 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,12,15,17,19,23,26],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,8,10,12,16,21,25,30] [2,5,9,13,17,23,26,28] [3,4,7,14,19,22,24,29] [0,6,11,15,18,20,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch38 sh nf)
    (fun h => discard sh (shrink h [[0,6,11,15,18,20,27,31],[2,6,12,15,17,19,23,26],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch40 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,13,17,23,27,29],[3,8,11,14,16,18,22,25],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,3,9,16,22,26,29,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,5,9,13,17,23,27,29],[3,8,11,14,16,18,22,25],[0,3,9,16,22,26,29,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch41 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,8,11,14,16,18,22,25],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,7,10,14,16,22,24,30] [2,5,9,13,17,23,27,29] [3,4,8,11,19,21,25,28] [0,6,12,15,18,20,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch40 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,12,15,18,20,26,31],[3,8,11,14,16,18,22,25],[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch42 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,9,16,22,26,29,31],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,13,21,24,28,30] [1,5,7,10,20,27,29,31] [2,6,12,15,17,19,23,26] [3,8,11,14,16,18,22,25] (by decide +kernel)
    (branch35 sh nf)
    (branch37 sh nf)
    (branch39 sh nf)
    (branch41 sh nf)

theorem branch70 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,10,15,21,25,28,31],[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,15,18,24,28,29] [1,4,7,17,19,22,25,31] [2,5,8,12,21,23,26,27] [3,9,11,13,14,16,20,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,15,18,24,28,29],[1,3,10,15,21,25,28,31],[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,7,17,19,22,25,31],[1,3,10,15,21,25,28,31],[1,6,11,14,17,19,23,27],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch71 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,9,16,18,22,26,29],[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,11,15,16,19,24,26] [1,6,8,13,18,20,23,31] [3,5,7,14,17,21,28,30] [2,4,10,12,22,25,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,11,15,16,19,24,26],[0,6,9,16,18,22,26,29],[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,8,13,18,20,23,31],[0,6,9,16,18,22,26,29],[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,14,17,21,28,30],[0,6,9,16,18,22,26,29],[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,10,12,22,25,27,29],[0,6,9,16,18,22,26,29],[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch72 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,13,19,24,27,30],[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,2,14,17,25,26,29,31] [6,9,10,11,15,19,20,27] [3,4,7,8,18,21,28,30] [1,5,12,13,16,22,23,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,7,8,18,21,28,30],[2,4,8,13,19,24,27,30],[1,6,11,14,17,19,23,27],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,12,13,16,22,23,24],[2,4,8,13,19,24,27,30],[1,6,11,14,17,19,23,27],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch73 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,9,14,17,22,24,28],[5,7,11,12,14,17,20,23],[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[5,7,11,12,14,17,20,23],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,4,9,14,17,22,24,28],[5,7,11,12,14,17,20,23],[1,6,11,14,17,19,23,27],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch74 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,11,12,14,17,20,23],[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,15,18,20,25,29] [2,5,10,12,16,21,26,31] [3,4,9,14,17,22,24,28] [1,6,8,13,19,23,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,15,18,20,25,29],[5,7,11,12,14,17,20,23],[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch73 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch75 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,14,17,19,23,27],[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,3,10,15,21,25,28,31] [0,6,9,16,18,22,26,29] [2,4,8,13,19,24,27,30] [5,7,11,12,14,17,20,23] (by decide +kernel)
    (branch70 sh nf)
    (branch71 sh nf)
    (branch72 sh nf)
    (branch74 sh nf)

theorem branch76 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,11,16,19,22,26,29],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,7,13,20,24,28,30] [0,3,9,16,22,26,29,31] [5,8,10,12,15,18,21,25] [1,6,11,14,17,19,23,27] (by decide +kernel)
    (branch34 sh nf)
    (branch42 sh nf)
    (branch69 sh nf)
    (branch75 sh nf)

end Tree37
end EMC.General
