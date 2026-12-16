import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch0 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,3,11,15,19,22,26,29],[3,5,8,13,18,22,27,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,13,15,16,20,25,30] [1,4,6,18,23,28,29,31] [2,8,11,12,14,17,22,27] [3,5,9,10,19,21,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,9,13,16,23,28,31],[3,5,8,13,18,22,27,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,10,11,16,17,27,29],[1,5,9,13,16,23,28,31],[3,5,8,13,18,22,27,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,14,18,19,21,25],[1,5,9,13,16,23,28,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[1,5,9,13,16,23,28,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch2 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,7,18,21,24,27,30],[3,5,8,13,18,22,27,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,7,12,19,23,27,31] [1,5,10,17,18,20,24,29] [2,4,9,16,21,25,28,30] [3,8,11,13,14,15,22,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,7,12,19,23,27,31],[3,5,8,13,18,22,27,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,10,12,14,17,20,25],[3,5,8,13,18,22,27,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,11,13,18,23,27,28] [1,6,9,12,19,22,26,30] [2,5,10,14,17,20,24,29] [3,4,8,15,16,21,25,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,13,18,23,27,28],[4,8,10,12,14,17,20,25],[3,5,8,13,18,22,27,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch4 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,13,18,22,27,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,3,11,15,19,22,26,29] [1,5,9,13,16,23,28,31] [0,6,7,18,21,24,27,30] [4,8,10,12,14,17,20,25] (by decide +kernel)
    (branch0 sh nf)
    (branch1 sh nf)
    (branch2 sh nf)
    (branch3 sh nf)

theorem branch5 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,13,16,20,24,28,31],[0,7,11,14,16,19,24,30],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,7,11,14,16,19,24,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,4,13,16,20,24,28,31],[0,7,11,14,16,19,24,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,4,13,16,20,24,28,31],[0,7,11,14,16,19,24,30],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch6 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,15,19,21,25,27],[0,7,11,14,16,19,24,30],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,7,11,14,16,19,24,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[1,5,10,15,19,21,25,27],[0,7,11,14,16,19,24,30],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,5,10,15,19,21,25,27],[0,7,11,14,16,19,24,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[1,5,10,15,19,21,25,27],[0,7,11,14,16,19,24,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch7 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,12,17,22,26,29],[0,7,11,14,16,19,24,30],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,7,16,21,22,24,28] [1,10,11,13,14,15,23,26] [2,6,8,9,19,20,25,29] [3,4,12,17,18,27,30,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,7,16,21,22,24,28],[2,6,8,12,17,22,26,29],[0,7,11,14,16,19,24,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,10,11,13,14,15,23,26],[2,6,8,12,17,22,26,29],[0,7,11,14,16,19,24,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,9,19,20,25,29],[2,6,8,12,17,22,26,29],[0,7,11,14,16,19,24,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch8 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,11,14,18,23,30],[0,7,11,14,16,19,24,30],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,7,9,11,14,18,23,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[3,7,9,11,14,18,23,30],[0,7,11,14,16,19,24,30],[0,10,12,15,18,20,23,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch9 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,14,16,19,24,30],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,13,16,20,24,28,31] [1,5,10,15,19,21,25,27] [2,6,8,12,17,22,26,29] [3,7,9,11,14,18,23,30] (by decide +kernel)
    (branch5 sh nf)
    (branch6 sh nf)
    (branch7 sh nf)
    (branch8 sh nf)

theorem branch10 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,8,11,15,21,25,30],[2,4,10,15,20,23,26,29],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,13,15,18,20,25,30] [1,4,6,16,23,28,29,31] [2,8,11,12,14,17,22,27] [3,5,9,10,19,21,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch11 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,12,16,20,23,27,29],[2,4,10,15,20,23,26,29],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,9,12,19,20,24,31] [1,4,10,15,16,22,27,29] [2,7,8,13,18,23,26,28] [0,6,11,14,17,21,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch12 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,9,14,17,18,22,26],[2,4,10,15,20,23,26,29],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,16,17,18,20,25,28] [1,4,9,13,19,23,27,30] [2,7,10,12,14,21,22,26] [3,6,8,11,15,24,29,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,13,19,23,27,30],[2,7,9,14,17,18,22,26],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch13 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,10,13,19,24,28,31],[2,4,10,15,20,23,26,29],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,5,10,13,18,21,24,28] [2,7,9,14,16,20,25,31] [0,6,11,12,19,22,26,30] [3,4,8,15,17,23,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,5,10,13,18,21,24,28],[1,3,10,13,19,24,28,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,12,19,22,26,30],[1,3,10,13,19,24,28,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,15,17,23,27,29],[1,3,10,13,19,24,28,31],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch14 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,10,15,20,23,26,29],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [4,6,8,11,15,21,25,30] [0,5,12,16,20,23,27,29] [2,7,9,14,17,18,22,26] [1,3,10,13,19,24,28,31] (by decide +kernel)
    (branch10 sh nf)
    (branch11 sh nf)
    (branch12 sh nf)
    (branch13 sh nf)

theorem branch15 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,8,15,20,24,28,31],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,11,12,14,17,25,30] [1,6,7,9,20,22,23,27] [2,8,10,15,16,18,24,29] [3,4,13,19,21,26,28,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,11,12,14,17,25,30],[1,6,9,12,17,21,25,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,9,20,22,23,27],[0,6,8,15,20,24,28,31],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,15,16,18,24,29],[0,6,8,15,20,24,28,31],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,13,19,21,26,28,31],[0,6,8,15,20,24,28,31],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch16 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,13,18,22,26,29],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[1,5,10,13,18,22,26,29],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,5,10,13,18,22,26,29],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[1,5,10,13,18,22,26,29],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch17 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,16,19,23,27,30],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,9,16,19,23,27,30],[1,6,9,12,17,21,25,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[2,4,9,16,19,23,27,30],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,4,9,16,19,23,27,30],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[2,4,9,16,19,23,27,30],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch18 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,12,14,17,21,25],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,7,11,12,14,17,21,25],[1,6,9,12,17,21,25,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[3,7,11,12,14,17,21,25],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,7,11,12,14,17,21,25],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[3,7,11,12,14,17,21,25],[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch19 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,12,17,21,25,28],[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,8,15,20,24,28,31] [1,5,10,13,18,22,26,29] [2,4,9,16,19,23,27,30] [3,7,11,12,14,17,21,25] (by decide +kernel)
    (branch15 sh nf)
    (branch16 sh nf)
    (branch17 sh nf)
    (branch18 sh nf)

theorem branch20 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,12,15,18,20,23,26],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,8,13,18,22,27,31] [0,7,11,14,16,19,24,30] [2,4,10,15,20,23,26,29] [1,6,9,12,17,21,25,28] (by decide +kernel)
    (branch4 sh nf)
    (branch9 sh nf)
    (branch14 sh nf)
    (branch19 sh nf)

theorem branch21 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,10,14,18,22,24,26],[0,10,13,16,20,23,25,28],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,7,10,11,16,20,22,28] [3,5,6,14,17,23,25,31] [1,4,9,13,18,21,27,29] [0,8,12,15,19,24,26,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,13,18,21,27,29],[2,4,10,14,18,22,24,26],[0,10,13,16,20,23,25,28],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch22 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,12,16,20,29,31],[0,10,13,16,20,23,25,28],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,10,17,20,26,27,31] [1,4,9,12,18,21,28,29] [5,6,8,11,15,19,23,30] [2,3,13,14,16,22,24,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,12,18,21,28,29],[1,6,9,12,16,20,29,31],[0,10,13,16,20,23,25,28],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,3,13,14,16,22,24,25],[1,6,9,12,16,20,29,31],[0,10,13,16,20,23,25,28],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch23 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,13,19,21,25,27],[0,10,13,16,20,23,25,28],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,10,17,20,26,27,31] [1,4,9,12,18,21,28,29] [5,6,8,11,15,19,23,30] [2,3,13,14,16,22,24,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,12,18,21,28,29],[3,5,8,13,19,21,25,27],[0,10,13,16,20,23,25,28],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch24 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,15,17,23,28,30],[0,10,13,16,20,23,25,28],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,14,16,20,24,31],[0,7,11,15,17,23,28,30],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch25 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,13,16,20,23,25,28],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,14,18,22,24,26] [1,6,9,12,16,20,29,31] [3,5,8,13,19,21,25,27] [0,7,11,15,17,23,28,30] (by decide +kernel)
    (branch21 sh nf)
    (branch22 sh nf)
    (branch23 sh nf)
    (branch24 sh nf)

theorem branch26 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,12,19,24,29,31],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,12,17,22,25,28,31] [1,4,10,16,18,20,23,27] [2,7,9,11,15,19,26,30] [3,5,6,13,14,21,24,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,16,18,20,23,27],[1,4,7,12,19,24,29,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,6,13,14,21,24,29],[1,4,7,12,19,24,29,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch27 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,18,21,25,27,31],[2,6,8,14,17,21,22,26],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,6,8,14,17,21,22,26],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch28 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,6,12,16,22,26,29],[2,6,8,14,17,21,22,26],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,5,6,12,16,22,26,29],[2,6,8,14,17,21,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch29 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,14,17,21,22,26],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,13,18,21,25,27,31] [1,4,10,15,17,20,23,28] [2,7,9,11,14,19,24,30] [3,5,6,12,16,22,26,29] (by decide +kernel)
    (branch27 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch28 sh nf)

theorem branch30 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,18,23,25,28,31],[3,5,9,11,15,18,27,30],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,5,9,11,15,18,27,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch31 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,6,14,17,20,24,26],[3,5,9,11,15,18,27,30],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[3,5,6,14,17,20,24,26],[3,5,9,11,15,18,27,30],[1,4,8,16,21,24,28,31],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[3,5,6,14,17,20,24,26],[3,5,9,11,15,18,27,30],[1,4,8,16,21,24,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[3,5,6,14,17,20,24,26],[3,5,9,11,15,18,27,30],[1,4,8,16,21,24,28,31],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch32 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,11,15,18,27,30],[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,13,18,23,25,28,31] [1,7,11,12,15,19,21,30] [2,4,9,10,16,22,27,29] [3,5,6,14,17,20,24,26] (by decide +kernel)
    (branch30 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch31 sh nf)

theorem branch33 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,16,21,24,28,31],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,10,13,16,20,23,25,28] [1,4,7,12,19,24,29,31] [2,6,8,14,17,21,22,26] [3,5,9,11,15,18,27,30] (by decide +kernel)
    (branch25 sh nf)
    (branch26 sh nf)
    (branch29 sh nf)
    (branch32 sh nf)

theorem branch34 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,12,16,20,24,28,31],[2,6,9,11,14,19,25,29],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,11,15,16,19,24,26] [1,6,8,13,18,20,23,31] [3,5,7,14,17,21,28,30] [2,4,10,12,22,25,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,8,13,18,20,23,31],[0,6,12,16,20,24,28,31],[2,6,9,11,14,19,25,29],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch35 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,10,13,15,17,21,25],[2,6,9,11,14,19,25,29],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,6,8,12,18,20,25,30] [2,5,10,13,16,21,27,29] [0,7,11,15,17,22,24,28] [3,4,9,14,19,23,26,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,6,8,12,18,20,25,30],[1,8,10,13,15,17,21,25],[2,6,9,11,14,19,25,29],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,13,16,21,27,29],[1,8,10,13,15,17,21,25],[2,6,9,11,14,19,25,29],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,15,17,22,24,28],[1,8,10,13,15,17,21,25],[2,6,9,11,14,19,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch36 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,14,19,23,27,30],[2,6,9,11,14,19,25,29],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,10,13,17,20,24,29,31] [1,4,9,12,14,26,28,30] [2,5,6,16,19,21,22,25] [3,7,8,11,15,18,23,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch37 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,11,18,22,26,29],[2,6,9,11,14,19,25,29],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,10,12,17,20,26,28,29] [1,4,9,18,19,25,27,30] [2,5,7,14,15,21,23,24] [3,6,8,11,13,16,22,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,7,14,15,21,23,24],[2,6,9,11,14,19,25,29],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch38 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,11,14,19,25,29],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,12,16,20,24,28,31] [1,8,10,13,15,17,21,25] [2,4,9,14,19,23,27,30] [3,5,7,11,18,22,26,29] (by decide +kernel)
    (branch34 sh nf)
    (branch35 sh nf)
    (branch36 sh nf)
    (branch37 sh nf)

theorem branch39 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,10,18,23,27,30,31],[0,6,13,17,20,24,27,30],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch40 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[6,7,8,11,14,16,21,26],[0,6,13,17,20,24,27,30],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,10,12,13,16,20,26,28] [1,8,11,14,17,21,22,25] [2,4,7,19,23,27,29,31] [3,5,6,9,15,18,24,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,6,9,15,18,24,30],[6,7,8,11,14,16,21,26],[0,6,13,17,20,24,27,30],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch41 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,12,15,17,19,24,28],[0,6,13,17,20,24,27,30],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[2,4,12,15,17,19,24,28],[0,6,13,17,20,24,27,30],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch42 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,9,13,20,22,25,29],[0,6,13,17,20,24,27,30],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[1,5,9,13,20,22,25,29],[0,6,13,17,20,24,27,30],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[1,5,9,13,20,22,25,29],[0,6,13,17,20,24,27,30],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

theorem branch43 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,13,17,20,24,27,30],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,3,10,18,23,27,30,31] [6,7,8,11,14,16,21,26] [2,4,12,15,17,19,24,28] [1,5,9,13,20,22,25,29] (by decide +kernel)
    (branch39 sh nf)
    (branch40 sh nf)
    (branch41 sh nf)
    (branch42 sh nf)

theorem branch44 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,6,10,11,15,17,20,25],[1,3,10,16,19,23,28,31],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[5,6,10,11,15,17,20,25],[1,3,10,16,19,23,28,31],[3,5,7,13,17,22,27,30],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[5,6,10,11,15,17,20,25],[1,3,10,16,19,23,28,31],[3,6,10,12,16,20,23,28]] (by decide +kernel)) (by decide +kernel))

end EightTree
end EMC.General
