import Strict
import Tree37_011
import Tree37_012

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch285 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[6,8,11,13,15,18,21,24],[1,7,11,13,16,22,25,27],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[6,8,11,13,15,18,21,24],[1,7,11,13,16,22,25,27],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[6,8,11,13,15,18,21,24],[1,7,11,13,16,22,25,27],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch286 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,12,17,19,26,31],[1,7,11,13,16,22,25,27],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,3,9,16,22,26,29,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[2,5,10,12,17,19,26,31],[1,7,11,13,16,22,25,27],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,5,10,12,17,19,26,31],[1,7,11,13,16,22,25,27],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch287 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,13,16,22,25,27],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [6,8,11,13,15,18,21,24] [0,3,9,14,22,25,27,29] [2,5,10,12,17,19,26,31] [1,4,7,16,20,23,28,30] (by decide +kernel)
    (branch285 sh nf)
    (fun h => discard sh (shrink h [[0,3,9,14,22,25,27,29],[1,7,11,13,16,22,25,27],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (branch286 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch288 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,11,20,25,29,31],[3,4,6,10,19,24,28,31],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,12,17,20,27,30] [1,5,9,15,19,21,24,31] [3,4,8,14,18,22,26,28] [2,7,11,13,16,23,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,12,17,20,27,30],[1,4,8,11,20,25,29,31],[3,4,6,10,19,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,9,15,19,21,24,31],[1,4,8,11,20,25,29,31],[3,4,6,10,19,24,28,31],[0,3,9,16,22,26,29,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch289 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,10,14,18,21,23,27],[3,4,6,10,19,24,28,31],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,7,10,14,18,21,23,27],[3,4,6,10,19,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch290 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,12,15,16,19,22,26],[3,4,6,10,19,24,28,31],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,7,11,15,17,22,26,28] [0,4,10,14,16,21,25,31] [2,6,9,13,19,23,27,30] [3,5,8,12,18,20,24,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,7,11,15,17,22,26,28],[3,5,12,15,16,19,22,26],[3,4,6,10,19,24,28,31],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,10,14,16,21,25,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch291 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,6,10,19,24,28,31],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,9,13,17,24,28,30] [1,4,8,11,20,25,29,31] [2,7,10,14,18,21,23,27] [3,5,12,15,16,19,22,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch288 sh nf)
    (branch289 sh nf)
    (branch290 sh nf)

theorem branch292 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[6,8,11,13,15,18,20,26],[0,8,12,15,17,20,26,29],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[6,8,11,13,15,18,20,26],[0,8,12,15,17,20,26,29],[0,3,9,16,22,26,29,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[6,8,11,13,15,18,20,26],[0,8,12,15,17,20,26,29],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[6,8,11,13,15,18,20,26],[0,8,12,15,17,20,26,29],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[6,8,11,13,15,18,20,26],[0,8,12,15,17,20,26,29],[0,3,9,16,22,26,29,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch293 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,12,22,25,27,30],[0,8,12,15,17,20,26,29],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,4,9,12,22,25,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,4,9,12,22,25,27,30],[0,8,12,15,17,20,26,29],[0,3,9,16,22,26,29,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,4,9,12,22,25,27,30],[0,8,12,15,17,20,26,29],[0,3,9,16,22,26,29,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch294 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,15,17,20,26,29],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [6,8,11,13,15,18,20,26] [0,4,9,12,22,25,27,30] [2,5,10,14,17,21,23,29] [1,3,7,16,19,24,28,31] (by decide +kernel)
    (branch292 sh nf)
    (branch293 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch295 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,14,16,17,21,23,27],[2,5,9,14,18,21,23,30],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[0,9,14,16,17,21,23,27],[2,5,9,14,18,21,23,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[0,9,14,16,17,21,23,27],[2,5,9,14,18,21,23,30],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,9,14,16,17,21,23,27],[2,5,9,14,18,21,23,30],[0,3,9,16,22,26,29,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,9,14,16,17,21,23,27],[2,5,9,14,18,21,23,30],[0,3,9,16,22,26,29,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch296 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,10,20,24,29,31],[2,5,9,14,18,21,23,30],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,5,7,10,20,24,29,31],[2,5,9,14,18,21,23,30],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch297 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,14,18,21,23,30],[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,14,16,17,21,23,27] [1,8,11,13,15,18,26,30] [2,5,7,10,20,24,29,31] [3,4,6,12,19,22,25,28] (by decide +kernel)
    (branch295 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch296 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch298 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,9,16,22,26,29,31],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,7,11,13,16,22,25,27] [3,4,6,10,19,24,28,31] [0,8,12,15,17,20,26,29] [2,5,9,14,18,21,23,30] (by decide +kernel)
    (branch287 sh nf)
    (branch291 sh nf)
    (branch294 sh nf)
    (branch297 sh nf)

theorem branch321 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,12,15,20,27,31],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,15,16,20,25,30] [1,4,6,18,23,28,29,31] [2,8,11,12,14,17,22,27] [3,5,9,10,19,21,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,13,15,16,20,25,30],[1,6,9,12,15,20,27,31],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,6,18,23,28,29,31],[1,6,9,12,15,20,27,31],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,11,12,14,17,22,27],[1,6,9,12,15,20,27,31],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,9,10,19,21,24,26],[1,6,9,12,15,20,27,31],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch322 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,16,19,23,26,30],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,3,10,15,20,27,29,30] [0,6,9,16,19,22,26,28] [2,4,7,12,21,24,25,31] [5,8,11,13,14,17,18,23] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,16,19,22,26,28],[2,5,7,16,19,23,26,30],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,7,12,21,24,25,31],[2,5,7,16,19,23,26,30],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch323 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,13,18,21,24,28],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [4,8,12,13,15,17,20,23] [2,3,11,14,22,24,25,28] [1,5,9,16,19,21,26,29] [0,6,7,10,18,27,30,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,9,16,19,21,26,29],[0,8,11,13,18,21,24,28],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,7,10,18,27,30,31],[0,8,11,13,18,21,24,28],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch324 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,16,22,26,29,31],[3,4,10,14,17,22,25,29],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,6,11,14,17,19,23,27],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,4,7,16,22,26,29,31],[3,4,10,14,17,22,25,29],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[1,4,7,16,22,26,29,31],[3,4,10,14,17,22,25,29],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch325 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,11,20,23,28,30],[3,4,10,14,17,22,25,29],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,6,11,14,17,19,23,27],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[2,5,8,11,20,23,28,30],[3,4,10,14,17,22,25,29],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch326 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,10,14,17,22,25,29],[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,12,14,17,21,25,27] [1,4,7,16,22,26,29,31] [2,5,8,11,20,23,28,30] [3,9,10,13,15,18,19,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch324 sh nf)
    (branch325 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch327 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,14,17,19,23,27],[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,6,9,12,15,20,27,31] [2,5,7,16,19,23,26,30] [0,8,11,13,18,21,24,28] [3,4,10,14,17,22,25,29] (by decide +kernel)
    (branch321 sh nf)
    (branch322 sh nf)
    (branch323 sh nf)
    (branch326 sh nf)

theorem branch328 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,12,16,21,24,28,31],[1,6,10,15,19,23,27,30],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,7,13,20,24,28,30] [0,3,9,16,22,26,29,31] [5,8,10,12,15,18,21,25] [1,6,11,14,17,19,23,27] (by decide +kernel)
    (branch284 sh nf)
    (branch298 sh nf)
    (branch320 sh nf)
    (branch327 sh nf)

end Tree37
end EMC.General
