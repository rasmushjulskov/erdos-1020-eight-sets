import Eight01

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch90 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,11,15,20,25,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,9,12,16,19,22,25,30] [1,5,10,13,17,21,26,29] [2,4,8,14,20,24,28,31] [3,6,7,11,15,18,23,27] (by decide +kernel)
    (branch85 sh nf)
    (branch86 sh nf)
    (branch88 sh nf)
    (branch89 sh nf)

theorem branch91 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,15,17,20,24,28],[1,4,11,16,19,22,26,30],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,11,12,16,20,27,30] [0,5,10,14,18,21,24,31] [3,6,9,13,19,23,25,28] [2,7,8,15,17,22,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,11,12,16,20,27,30],[1,4,10,15,17,20,24,28],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,10,14,18,21,24,31],[1,4,10,15,17,20,24,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,13,19,23,25,28],[1,4,10,15,17,20,24,28],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,15,17,22,26,29],[1,4,10,15,17,20,24,28],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch92 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,13,19,23,26,29],[1,4,11,16,19,22,26,30],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,7,9,12,16,21,27,28] [0,6,11,15,17,23,24,29] [1,5,8,14,19,22,25,31] [2,4,10,13,18,20,26,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,15,17,23,24,29],[2,6,8,13,19,23,26,29],[1,4,11,16,19,22,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,8,14,19,22,25,31],[2,6,8,13,19,23,26,29],[1,4,11,16,19,22,26,30],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch93 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,11,14,18,21,27,31],[1,4,11,16,19,22,26,30],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,11,12,16,20,27,30] [0,5,10,14,18,21,24,31] [3,6,9,13,19,23,25,28] [2,7,8,15,17,22,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,11,12,16,20,27,30],[0,5,11,14,18,21,27,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,10,14,18,21,24,31],[1,4,11,16,19,22,26,30],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch94 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,12,16,22,25,30],[1,4,11,16,19,22,26,30],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,11,12,19,20,24,29] [3,5,9,14,17,21,25,28] [1,6,8,15,18,22,26,30] [2,4,10,13,16,23,27,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,12,19,20,24,29],[3,7,9,12,16,22,25,30],[1,4,11,16,19,22,26,30],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch95 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,11,16,19,22,26,30],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,10,15,17,20,24,28] [2,6,8,13,19,23,26,29] [0,5,11,14,18,21,27,31] [3,7,9,12,16,22,25,30] (by decide +kernel)
    (branch91 sh nf)
    (branch92 sh nf)
    (branch93 sh nf)
    (branch94 sh nf)

theorem branch96 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,9,14,18,23,27,31],[3,7,9,12,15,18,24,29],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,6,9,14,18,23,27,31],[3,7,9,12,15,18,24,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,6,9,14,18,23,27,31],[3,7,9,12,15,18,24,29],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch97 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,8,11,17,21,25,29],[3,7,9,12,15,18,24,29],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,19,23,27,30],[1,7,8,11,17,21,25,29],[3,7,9,12,15,18,24,29],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[1,7,8,11,17,21,25,29],[3,7,9,12,15,18,24,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[1,7,8,11,17,21,25,29],[3,7,9,12,15,18,24,29],[0,7,12,17,19,22,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch98 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,10,13,16,20,24,28],[3,7,9,12,15,18,24,29],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[3,7,9,12,15,18,24,29],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,5,10,13,16,20,24,28],[3,7,9,12,15,18,24,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch99 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,12,15,19,22,26,30],[3,7,9,12,15,18,24,29],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[3,7,9,12,15,18,24,29],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[2,4,12,15,19,22,26,30],[3,7,9,12,15,18,24,29],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch100 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,12,15,18,24,29],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,9,14,18,23,27,31] [1,7,8,11,17,21,25,29] [3,5,10,13,16,20,24,28] [2,4,12,15,19,22,26,30] (by decide +kernel)
    (branch96 sh nf)
    (branch97 sh nf)
    (branch98 sh nf)
    (branch99 sh nf)

theorem branch101 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,11,13,16,23,27,31],[2,5,8,14,20,23,27,31],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[0,6,11,13,16,23,27,31],[2,5,8,14,20,23,27,31],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[0,6,11,13,16,23,27,31],[2,5,8,14,20,23,27,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch102 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,9,12,14,20,26,30],[2,5,8,14,20,23,27,31],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,9,12,16,20,23,30] [2,4,11,14,18,22,27,28] [0,7,8,15,19,21,25,31] [1,5,10,13,17,24,26,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch103 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,15,18,22,25,29],[2,5,8,14,20,23,27,31],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,11,14,16,23,25,28] [0,7,10,15,18,21,27,29] [1,5,9,13,17,22,26,30] [3,6,8,12,19,20,24,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,11,14,16,23,25,28],[1,5,8,15,18,22,25,29],[2,5,8,14,20,23,27,31],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,9,13,17,22,26,30],[1,5,8,15,18,22,25,29],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch104 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,3,10,17,19,21,24,28],[2,5,8,14,20,23,27,31],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,5,9,14,19,22,26,28] [3,4,8,13,18,23,25,30] [0,6,11,15,17,20,27,29] [2,7,10,12,16,21,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,15,17,20,27,29],[2,3,10,17,19,21,24,28],[2,5,8,14,20,23,27,31],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch105 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,14,20,23,27,31],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,6,11,13,16,23,27,31] [4,7,9,12,14,20,26,30] [1,5,8,15,18,22,25,29] [2,3,10,17,19,21,24,28] (by decide +kernel)
    (branch101 sh nf)
    (branch102 sh nf)
    (branch103 sh nf)
    (branch104 sh nf)

theorem branch106 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,10,16,18,23,27,31],[0,6,10,13,17,21,25,28],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,6,10,13,17,21,25,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,5,10,16,18,23,27,31],[0,6,10,13,17,21,25,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,5,10,16,18,23,27,31],[0,6,10,13,17,21,25,28],[0,7,12,17,19,22,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,5,10,16,18,23,27,31],[0,6,10,13,17,21,25,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch107 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,11,15,19,21,26,28],[0,6,10,13,17,21,25,28],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,6,10,13,17,21,25,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[2,4,11,15,19,21,26,28],[0,6,10,13,17,21,25,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,4,11,15,19,21,26,28],[0,6,10,13,17,21,25,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[2,4,11,15,19,21,26,28],[0,6,10,13,17,21,25,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch108 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,10,13,17,21,25,28],[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,7,9,12,14,20,25,29] [1,6,8,13,17,22,24,30] [0,5,10,16,18,23,27,31] [2,4,11,15,19,21,26,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,7,9,12,14,20,25,29],[0,6,10,13,17,21,25,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,8,13,17,22,24,30],[0,6,10,13,17,21,25,28],[2,7,11,13,17,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (branch106 sh nf)
    (branch107 sh nf)

theorem branch109 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,12,17,19,22,24,28],[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,11,16,19,22,26,30] [3,7,9,12,15,18,24,29] [2,5,8,14,20,23,27,31] [0,6,10,13,17,21,25,28] (by decide +kernel)
    (branch95 sh nf)
    (branch100 sh nf)
    (branch105 sh nf)
    (branch108 sh nf)

theorem branch110 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,11,13,17,19,22,26],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,10,14,18,23,27,29] [3,5,8,13,16,21,26,30] [2,6,9,11,15,20,25,31] [0,7,12,17,19,22,24,28] (by decide +kernel)
    (branch68 sh nf)
    (branch81 sh nf)
    (branch90 sh nf)
    (branch109 sh nf)

theorem branch111 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,12,16,23,28,31],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,11,15,19,21,26,29] [3,6,8,12,16,22,25,30] [2,7,10,14,17,23,24,28] [1,4,9,13,18,20,27,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,11,15,19,21,26,29],[1,5,8,12,16,23,28,31],[0,1,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,13,18,20,27,31],[1,5,8,12,16,23,28,31],[0,1,8,18,22,26,30,31],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch112 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,10,15,19,22,26,29],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,13,18,22,25,30] [2,7,9,14,17,20,26,31] [1,6,11,15,16,23,24,29] [3,4,8,12,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,13,18,22,25,30],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,14,17,20,26,31],[0,4,10,15,19,22,26,29],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,12,19,21,27,28],[0,4,10,15,19,22,26,29],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch113 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,10,15,19,23,27,30],[2,6,9,13,18,20,25,30],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,6,11,15,17,21,25,28] [0,4,8,12,18,22,26,30] [3,5,10,13,19,23,27,29] [1,7,9,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,6,11,15,17,21,25,28],[0,6,10,15,19,23,27,30],[2,6,9,13,18,20,25,30],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,8,12,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,10,13,19,23,27,29],[0,6,10,15,19,23,27,30],[2,6,9,13,18,20,25,30],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,14,16,20,24,31],[0,6,10,15,19,23,27,30],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch114 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,13,18,20,25,30],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,8,13,17,20,26,29] [2,4,9,14,16,21,25,31] [0,6,10,15,19,23,27,30] [1,7,11,12,18,22,24,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch113 sh nf)
    (fun h => discard sh (shrink h [[1,7,11,12,18,22,24,28],[2,6,9,13,18,20,25,30],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch115 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,14,17,21,24,27],[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,11,14,19,23,26,31] [3,4,8,12,18,21,27,30] [1,7,10,15,16,20,24,28] [2,6,9,13,17,22,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch116 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,1,8,18,22,26,30,31],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,5,8,12,16,23,28,31] [0,4,10,15,19,22,26,29] [2,6,9,13,18,20,25,30] [3,7,11,14,17,21,24,27] (by decide +kernel)
    (branch111 sh nf)
    (branch112 sh nf)
    (branch114 sh nf)
    (branch115 sh nf)

theorem branch117 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,11,14,17,20,22,27],[4,6,9,12,15,21,25,28],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,10,14,15,20,22,26,30] [1,4,7,12,17,25,29,31] [2,6,8,13,16,21,23,27] [3,5,9,11,18,19,24,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch118 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,6,10,15,24,28,30],[4,6,9,12,15,21,25,28],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,12,19,25,26,29,30] [1,6,9,16,20,21,22,23] [2,4,8,14,15,18,28,31] [3,7,10,11,13,17,24,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,7,10,11,13,17,24,27],[2,5,6,10,15,24,28,30],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch119 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,9,13,16,18,21,25],[4,6,9,12,15,21,25,28],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,14,15,20,23,28,29] [1,4,7,12,17,25,30,31] [2,6,10,13,16,21,22,26] [3,5,9,11,18,19,24,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch120 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,12,19,23,26,29,31],[4,6,9,12,15,21,25,28],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,7,13,21,28,30,31] [1,6,10,11,16,23,25,29] [2,8,12,14,18,19,22,27] [3,5,9,15,17,20,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch121 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,9,12,15,21,25,28],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,8,11,14,17,20,22,27] [2,5,6,10,15,24,28,30] [4,7,9,13,16,18,21,25] [0,3,12,19,23,26,29,31] (by decide +kernel)
    (branch117 sh nf)
    (branch118 sh nf)
    (branch119 sh nf)
    (branch120 sh nf)

theorem branch122 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,13,17,19,21,24,27],[0,8,14,16,20,23,27,30],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,5,13,17,19,21,24,27],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,5,13,17,19,21,24,27],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,5,13,17,19,21,24,27],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch123 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,14,16,20,23,27,30],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [4,6,8,11,15,23,28,31] [0,5,13,17,19,21,24,27] [2,7,9,14,16,20,22,25] [1,3,10,12,18,26,29,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch122 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch124 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,12,17,25,28,31],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,10,11,16,17,27,29],[1,4,7,12,17,25,28,31],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[1,4,7,12,17,25,28,31],[2,5,11,14,17,20,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch125 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,13,15,21,22,26],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,12,15,17,21,23,24,31] [1,6,8,9,20,22,27,29] [2,5,7,13,16,19,26,30] [3,4,10,11,14,18,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,8,9,20,22,27,29],[2,6,10,13,15,21,22,26],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,7,13,16,19,26,30],[2,6,10,13,15,21,22,26],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,11,14,18,25,28],[2,6,10,13,15,21,22,26],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch126 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,11,18,19,24,29],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [5,6,10,12,15,18,19,26] [0,8,11,20,21,24,27,28] [1,4,7,13,17,23,30,31] [2,3,9,14,16,22,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[5,6,10,12,15,18,19,26],[3,5,9,11,18,19,24,29],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,8,11,20,21,24,27,28],[3,5,9,11,18,19,24,29],[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch127 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,11,14,17,20,23,27],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,14,16,20,23,27,30] [1,4,7,12,17,25,28,31] [2,6,10,13,15,21,22,26] [3,5,9,11,18,19,24,29] (by decide +kernel)
    (branch123 sh nf)
    (branch124 sh nf)
    (branch125 sh nf)
    (branch126 sh nf)

theorem branch128 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,7,17,24,28,30,31],[0,8,13,16,20,24,28,30],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[0,3,7,17,24,28,30,31],[3,7,10,13,16,19,24,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[0,3,7,17,24,28,30,31],[0,8,13,16,20,24,28,30],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch129 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,15,18,21,26],[0,8,13,16,20,24,28,30],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[5,8,10,12,15,18,21,26],[3,7,10,13,16,19,24,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[5,8,10,12,15,18,21,26],[0,8,13,16,20,24,28,30],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch130 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,11,14,16,20,22,27],[0,8,13,16,20,24,28,30],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,9,11,14,16,20,22,27],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[1,9,11,14,16,20,22,27],[0,8,13,16,20,24,28,30],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))

theorem branch131 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,16,20,24,28,30],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,6,13,19,23,25,29] [0,3,7,17,24,28,30,31] [5,8,10,12,15,18,21,26] [1,9,11,14,16,20,22,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch128 sh nf)
    (branch129 sh nf)
    (branch130 sh nf)

theorem branch132 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,12,15,25,29,31],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,15,18,23,24,28,29] [1,7,11,12,13,19,21,31] [2,4,9,10,16,22,27,30] [3,5,6,14,17,20,25,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,11,12,13,19,21,31],[1,4,7,12,15,25,29,31],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch133 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,14,17,19,22,26],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,10,14,16,20,23,28,29] [1,4,7,12,17,25,30,31] [2,6,8,13,15,21,22,26] [3,5,9,11,18,19,24,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,13,15,21,22,26],[2,6,10,14,17,19,22,26],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch134 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,11,18,21,23,27],[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [5,6,10,12,15,18,19,26] [0,8,11,20,21,24,27,28] [1,4,7,13,17,23,30,31] [2,3,9,14,16,22,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

end EightTree
end EMC.General
