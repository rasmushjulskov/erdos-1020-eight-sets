import Strict
import Tree37_051
import Tree37_052

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch1342 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,13,17,20,23,26,30],[0,8,14,18,22,25,28,31],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,13,15,17,20,24,27] [1,10,11,14,18,21,22,30] [2,5,7,12,16,23,28,31] [3,4,8,9,19,25,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,13,15,17,20,24,27],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,10,11,14,18,21,22,30],[0,7,13,17,20,23,26,30],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,7,12,16,23,28,31],[0,7,13,17,20,23,26,30],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,9,19,25,26,29],[0,7,13,17,20,23,26,30],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch1343 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,16,19,22,27,31],[0,8,14,18,22,25,28,31],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,13,15,17,20,24,27] [1,10,11,14,18,21,22,30] [2,5,7,12,16,23,28,31] [3,4,8,9,19,25,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,13,15,17,20,24,27],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1344 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,10,14,21,25,29],[0,8,14,18,22,25,28,31],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[3,5,8,10,14,21,25,29],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,16,18,19,21,23],[3,5,8,10,14,21,25,29],[0,8,14,18,22,25,28,31],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[3,5,8,10,14,21,25,29],[0,8,14,18,22,25,28,31],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch1345 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,14,18,22,25,28,31],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,17,20,23,26,30] [1,6,11,16,19,22,27,31] [2,4,9,12,15,18,24,28] [3,5,8,10,14,21,25,29] (by decide +kernel)
    (branch1342 sh nf)
    (branch1343 sh nf)
    (fun h => discard sh (shrink h [[2,4,9,12,15,18,24,28],[0,8,14,18,22,25,28,31],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (branch1344 sh nf)

theorem branch1346 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,14,17,19,24,27],[1,6,12,16,20,23,26,30],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [5,6,8,14,16,18,19,24] [1,4,9,10,15,23,28,29] [0,3,17,21,25,26,30,31] [2,7,11,12,13,20,22,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,10,15,23,28,29],[1,7,11,14,17,19,24,27],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,3,17,21,25,26,30,31],[1,7,11,14,17,19,24,27],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,11,12,13,20,22,27],[1,7,11,14,17,19,24,27],[1,6,12,16,20,23,26,30],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch1347 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,13,18,22,26,29,31],[1,6,12,16,20,23,26,30],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,10,12,13,15,21,30] [2,5,8,14,17,20,24,26] [1,4,9,18,19,22,29,31] [0,7,11,16,23,25,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,8,14,17,20,24,26],[0,9,13,18,22,26,29,31],[1,6,12,16,20,23,26,30],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,16,23,25,27,28],[1,6,12,16,20,23,26,30],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch1348 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,12,16,20,23,26,30],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,6,10,16,21,25,30] [2,5,8,12,15,20,23,28] [1,7,11,14,17,19,24,27] [0,9,13,18,22,26,29,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,8,12,15,20,23,28],[1,6,12,16,20,23,26,30],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (branch1346 sh nf)
    (branch1347 sh nf)

theorem branch1349 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,11,15,19,21,27],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,14,16,18,26,30,31] [1,9,10,19,22,24,25,28] [2,4,6,12,17,20,21,27] [3,5,7,11,13,15,23,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,14,16,18,26,30,31],[2,4,9,11,15,19,21,27],[2,4,7,13,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,9,10,19,22,24,25,28],[2,4,9,11,15,19,21,27],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,6,12,17,20,21,27],[2,4,9,11,15,19,21,27],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,11,13,15,23,29],[2,4,9,11,15,19,21,27],[2,4,7,13,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch1350 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,10,13,17,24,29],[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,12,14,15,22,26,28,31] [1,7,11,16,21,27,29,30] [2,5,6,9,19,20,24,25] [3,4,8,10,13,17,18,23] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,17,18,23],[2,4,7,13,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch1351 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,13,18,22,26,30],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,14,18,22,25,28,31] [1,6,12,16,20,23,26,30] [2,4,9,11,15,19,21,27] [3,5,7,10,13,17,24,29] (by decide +kernel)
    (branch1345 sh nf)
    (branch1348 sh nf)
    (branch1349 sh nf)
    (branch1350 sh nf)

theorem branch1352 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,12,14,19,22,27],[0,9,14,17,21,25,28,31],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[2,6,9,12,14,19,22,27],[0,9,14,17,21,25,28,31],[3,5,8,10,14,17,21,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[2,6,9,12,14,19,22,27],[3,5,8,10,14,17,21,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,5,8,10,14,17,21,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[2,6,9,12,14,19,22,27],[0,9,14,17,21,25,28,31],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch1353 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,11,17,20,26,30],[0,9,14,17,21,25,28,31],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,16,18,19,25,29,30] [1,5,8,13,23,24,27,31] [2,4,9,14,17,21,26,28] [3,7,10,11,12,15,20,22] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,8,13,23,24,27,31],[3,4,7,11,17,20,26,30],[0,9,14,17,21,25,28,31],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,9,14,17,21,26,28],[3,4,7,11,17,20,26,30],[0,9,14,17,21,25,28,31],[3,5,8,10,14,17,21,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,7,10,11,12,15,20,22],[3,4,7,11,17,20,26,30],[0,9,14,17,21,25,28,31],[3,5,8,10,14,17,21,28],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch1354 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,14,17,21,25,28,31],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,13,16,18,23,24,28] [1,5,10,15,21,25,29,31] [2,6,9,12,14,19,22,27] [3,4,7,11,17,20,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,8,13,16,18,23,24,28],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch1352 sh nf)
    (branch1353 sh nf)

theorem branch1355 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,15,18,21,23,26,29],[1,6,11,16,20,24,27,30],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[0,10,15,18,21,23,26,29],[1,6,11,16,20,24,27,30],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,10,15,18,21,23,26,29],[1,6,11,16,20,24,27,30],[3,5,8,10,14,17,21,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,5,8,10,14,17,21,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1356 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,16,20,24,27,30],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,15,18,21,23,26,29] [1,6,11,13,16,19,25,31] [2,5,8,14,17,20,22,28] [3,4,7,9,12,24,27,30] (by decide +kernel)
    (branch1355 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1357 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,11,12,13,17,22,24,28],[2,4,8,12,18,22,26,29],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[1,11,12,13,17,22,24,28],[2,4,8,12,18,22,26,29],[3,5,8,10,14,17,21,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[1,11,12,13,17,22,24,28],[3,5,8,10,14,17,21,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[1,11,12,13,17,22,24,28],[2,4,8,12,18,22,26,29],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch1358 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,12,18,22,26,29],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,15,20,23,26,27,31] [1,11,12,13,17,22,24,28] [2,5,6,10,16,21,25,29] [3,4,7,8,14,18,19,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch1357 sh nf)
    (fun h => discard sh (shrink h [[2,5,6,10,16,21,25,29],[2,4,8,12,18,22,26,29],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1359 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,10,13,15,19,23],[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,11,20,21,27,28,29] [1,7,16,17,18,19,23,31] [2,5,10,12,13,15,25,30] [3,4,6,8,14,22,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,11,20,21,27,28,29],[3,5,7,10,13,15,19,23],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,16,17,18,19,23,31],[3,5,7,10,13,15,19,23],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,12,13,15,25,30],[3,5,7,10,13,15,19,23],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,8,14,22,24,26],[3,5,7,10,13,15,19,23],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch1360 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,10,14,17,21,28],[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,14,17,21,25,28,31] [1,6,11,16,20,24,27,30] [2,4,8,12,18,22,26,29] [3,5,7,10,13,15,19,23] (by decide +kernel)
    (branch1354 sh nf)
    (branch1356 sh nf)
    (branch1358 sh nf)
    (branch1359 sh nf)

theorem branch1361 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,12,15,18,22,26],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,12,16,20,24,27,31] [1,6,11,15,19,23,25,29] [2,4,7,13,18,22,26,30] [3,5,8,10,14,17,21,28] (by decide +kernel)
    (branch1301 sh nf)
    (branch1341 sh nf)
    (branch1351 sh nf)
    (branch1360 sh nf)

end Tree37
end EMC.General
