import Eight02

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace EightTree

theorem branch135 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,13,16,19,24,29],[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,13,16,20,24,28,30] [1,4,7,12,15,25,29,31] [2,6,10,14,17,19,22,26] [3,5,9,11,18,21,23,27] (by decide +kernel)
    (branch131 sh nf)
    (branch132 sh nf)
    (branch133 sh nf)
    (branch134 sh nf)

theorem branch136 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,14,18,24,27,30],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,1,8,18,22,26,30,31] [4,6,9,12,15,21,25,28] [2,5,11,14,17,20,23,27] [3,7,10,13,16,19,24,29] (by decide +kernel)
    (branch116 sh nf)
    (branch121 sh nf)
    (branch127 sh nf)
    (branch135 sh nf)

theorem branch137 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,9,12,16,22,27,31],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,9,15,16,22,24,28] [0,4,11,14,19,23,26,30] [1,5,8,12,17,20,27,31] [2,7,10,13,18,21,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,11,14,19,23,26,30],[1,5,9,12,16,22,27,31],[1,3,8,12,19,26,30,31],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch138 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,12,16,23,27,31],[0,4,10,15,19,23,26,29],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,6,8,12,16,23,27,31],[0,4,10,15,19,23,26,29],[1,3,8,12,19,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[3,6,8,12,16,23,27,31],[0,4,10,15,19,23,26,29],[1,3,8,12,19,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,6,8,12,16,23,27,31],[0,4,10,15,19,23,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch139 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,10,15,19,23,26,29],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,9,13,18,22,24,30] [3,6,8,12,16,23,27,31] [1,4,11,15,17,20,26,29] [0,7,10,14,19,21,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,9,13,18,22,24,30],[0,4,10,15,19,23,26,29],[1,3,8,12,19,26,30,31],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (branch138 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch140 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,15,18,20,24,28],[2,6,8,13,18,20,25,30],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[1,7,11,15,18,20,24,28],[2,6,8,13,18,20,25,30],[1,3,8,12,19,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[2,6,8,13,18,20,25,30],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch141 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,14,17,22,26,30],[2,6,8,13,18,20,25,30],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,6,11,15,17,21,25,28] [0,4,8,12,18,22,26,30] [3,5,10,13,19,23,27,29] [1,7,9,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,8,12,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,14,16,20,24,31],[2,4,8,14,17,22,26,30],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch142 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,10,13,16,21,25,29],[2,6,8,13,18,20,25,30],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,6,11,15,17,21,25,28] [0,4,8,12,18,22,26,30] [3,5,10,13,19,23,27,29] [1,7,9,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,8,12,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,14,16,20,24,31],[3,6,10,13,16,21,25,29],[2,6,8,13,18,20,25,30],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch143 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,13,18,20,25,30],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,7,11,15,18,20,24,28] [2,4,8,14,17,22,26,30] [3,6,10,13,16,21,25,29] [0,5,9,12,19,23,27,31] (by decide +kernel)
    (branch140 sh nf)
    (branch141 sh nf)
    (branch142 sh nf)
    (fun h => discard sh (shrink h [[0,5,9,12,19,23,27,31],[2,6,8,13,18,20,25,30],[1,3,8,12,19,26,30,31],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch144 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,13,18,22,24,30],[3,7,11,14,17,21,24,28],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[2,5,9,13,18,22,24,30],[1,3,8,12,19,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch145 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,11,16,23,27,31],[3,7,11,14,17,21,24,28],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[3,6,8,11,16,23,27,31],[3,7,11,14,17,21,24,28],[1,3,8,12,19,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[3,6,8,11,16,23,27,31],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch146 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,12,15,17,20,26,29],[3,7,11,14,17,21,24,28],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[1,4,12,15,17,20,26,29],[3,7,11,14,17,21,24,28],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[1,4,12,15,17,20,26,29],[3,7,11,14,17,21,24,28],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[1,4,12,15,17,20,26,29],[3,7,11,14,17,21,24,28],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[1,4,12,15,17,20,26,29],[3,7,11,14,17,21,24,28],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch147 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,10,14,19,21,25,28],[3,7,11,14,17,21,24,28],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,7,10,14,19,21,25,28],[1,3,8,12,19,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,7,10,14,19,21,25,28],[3,7,11,14,17,21,24,28],[1,3,8,12,19,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch148 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,14,17,21,24,28],[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,9,13,18,22,24,30] [3,6,8,11,16,23,27,31] [1,4,12,15,17,20,26,29] [0,7,10,14,19,21,25,28] (by decide +kernel)
    (branch144 sh nf)
    (branch145 sh nf)
    (branch146 sh nf)
    (branch147 sh nf)

theorem branch149 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,8,12,19,26,30,31],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,5,9,12,16,22,27,31] [0,4,10,15,19,23,26,29] [2,6,8,13,18,20,25,30] [3,7,11,14,17,21,24,28] (by decide +kernel)
    (branch137 sh nf)
    (branch139 sh nf)
    (branch143 sh nf)
    (branch148 sh nf)

theorem branch150 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,15,19,23,27,31],[0,8,13,14,18,20,24,26],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,11,12,17,22,27,30] [3,5,9,14,16,21,24,31] [2,4,8,15,19,23,26,29] [1,6,10,13,18,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,10,13,18,20,25,28],[1,4,10,15,19,23,27,31],[0,8,13,14,18,20,24,26],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch151 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,13,18,22,26,30],[0,8,13,14,18,20,24,26],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,7,12,13,22,29,30] [0,2,14,15,21,25,28,31] [5,8,10,11,16,18,19,23] [1,4,9,17,20,24,26,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch152 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,11,14,16,20,24,29],[0,8,13,14,18,20,24,26],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,19,23,27,30],[0,6,11,14,16,20,24,29],[0,8,13,14,18,20,24,26],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[0,6,11,14,16,20,24,29],[0,8,13,14,18,20,24,26],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,12,18,21,24,29],[0,6,11,14,16,20,24,29],[0,8,13,14,18,20,24,26],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch153 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,9,12,17,21,25,28],[0,8,13,14,18,20,24,26],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,4,10,14,19,22,24,29] [1,5,11,15,18,20,25,28] [2,6,8,13,16,21,27,30] [0,7,9,12,17,23,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch154 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,14,18,20,24,26],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [1,4,10,15,19,23,27,31] [3,5,8,13,18,22,26,30] [0,6,11,14,16,20,24,29] [2,7,9,12,17,21,25,28] (by decide +kernel)
    (branch150 sh nf)
    (branch151 sh nf)
    (branch152 sh nf)
    (branch153 sh nf)

theorem branch155 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,14,18,20,24,26],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[2,5,10,14,18,20,24,26],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[2,5,10,14,18,20,24,26],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[2,5,10,14,18,20,24,26],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch156 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,15,17,21,25,27],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,11,12,17,22,27,30] [3,5,9,14,16,21,24,31] [2,4,8,15,19,23,26,29] [1,6,10,13,18,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,10,13,18,20,25,28],[0,8,12,15,17,21,25,27],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch157 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,7,13,19,23,28,30],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,6,11,13,16,21,24,28] [2,7,10,12,17,20,25,29] [1,4,8,15,18,22,26,30] [0,5,9,14,19,23,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,8,15,18,22,26,30],[1,6,7,13,19,23,28,30],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,14,19,23,27,31],[1,6,7,13,19,23,28,30],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch158 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,9,11,16,22,29,31],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[3,4,9,11,16,22,29,31],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[3,4,9,11,16,22,29,31],[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch159 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,16,19,21,25,29],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,10,14,18,20,24,26] [0,8,12,15,17,21,25,27] [1,6,7,13,19,23,28,30] [3,4,9,11,16,22,29,31] (by decide +kernel)
    (branch155 sh nf)
    (branch156 sh nf)
    (branch157 sh nf)
    (branch158 sh nf)

theorem branch160 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,13,19,26,28,30],[2,6,9,11,15,22,27,30],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,6,13,19,26,28,30],[2,6,9,11,15,22,27,30],[4,7,10,13,16,20,23,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,4,6,13,19,26,28,30],[2,6,9,11,15,22,27,30],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch161 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,7,17,22,25,29,31],[2,6,9,11,15,22,27,30],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,3,7,17,22,25,29,31],[2,6,9,11,15,22,27,30],[4,7,10,13,16,20,23,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,3,7,17,22,25,29,31],[2,6,9,11,15,22,27,30],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch162 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,14,16,21,24],[2,6,9,11,15,22,27,30],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[5,8,10,12,14,16,21,24],[2,6,9,11,15,22,27,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[5,8,10,12,14,16,21,24],[2,6,9,11,15,22,27,30],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[5,8,10,12,14,16,21,24],[2,6,9,11,15,22,27,30],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch163 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,11,15,18,20,23,27],[2,6,9,11,15,22,27,30],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,9,11,15,18,20,23,27],[2,6,9,11,15,22,27,30],[4,7,10,13,16,20,23,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,9,11,15,18,20,23,27],[2,6,9,11,15,22,27,30],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,9,11,15,18,20,23,27],[2,6,9,11,15,22,27,30],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch164 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,11,15,22,27,30],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,6,13,19,26,28,30] [1,3,7,17,22,25,29,31] [5,8,10,12,14,16,21,24] [0,9,11,15,18,20,23,27] (by decide +kernel)
    (branch160 sh nf)
    (branch161 sh nf)
    (branch162 sh nf)
    (branch163 sh nf)

theorem branch165 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,13,20,24,28,30],[3,5,7,12,17,23,28,31],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,6,10,15,19,20,25,28] [3,4,8,12,18,21,26,31] [1,5,9,14,16,22,27,29] [0,7,11,13,17,23,24,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,9,14,16,22,27,29],[2,4,6,13,20,24,28,30],[3,5,7,12,17,23,28,31],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch166 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,8,17,23,26,29,31],[3,5,7,12,17,23,28,31],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,3,8,17,23,26,29,31],[3,5,7,12,17,23,28,31],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[0,3,8,17,23,26,29,31],[3,5,7,12,17,23,28,31],[4,7,10,13,16,20,23,29],[1,6,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch167 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,12,15,18,21,25],[3,5,7,12,17,23,28,31],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[5,7,10,12,15,18,21,25],[3,5,7,12,17,23,28,31],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[5,7,10,12,15,18,21,25],[3,5,7,12,17,23,28,31],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch168 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,11,14,16,19,22,27],[3,5,7,12,17,23,28,31],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[1,9,11,14,16,19,22,27],[3,5,7,12,17,23,28,31],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[1,9,11,14,16,19,22,27],[3,5,7,12,17,23,28,31],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch169 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,12,17,23,28,31],[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,6,13,20,24,28,30] [0,3,8,17,23,26,29,31] [5,7,10,12,15,18,21,25] [1,9,11,14,16,19,22,27] (by decide +kernel)
    (branch165 sh nf)
    (branch166 sh nf)
    (branch167 sh nf)
    (branch168 sh nf)

theorem branch170 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,10,13,16,20,23,29],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,8,13,14,18,20,24,26] [1,4,10,16,19,21,25,29] [2,6,9,11,15,22,27,30] [3,5,7,12,17,23,28,31] (by decide +kernel)
    (branch154 sh nf)
    (branch159 sh nf)
    (branch164 sh nf)
    (branch169 sh nf)

theorem branch171 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,11,14,23,27,31],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,6,17,19,24,26,28] [0,3,7,16,21,29,30,31] [5,8,10,12,15,18,22,25] [1,9,11,13,14,20,23,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch172 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,13,16,19,25,29],[0,2,12,17,21,24,28,30],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,7,10,13,16,19,25,29],[0,2,12,17,21,24,28,30],[2,6,9,14,17,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,2,12,17,21,24,28,30],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch173 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,15,20,23,26,31],[0,2,12,17,21,24,28,30],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[1,4,8,15,20,23,26,31],[2,6,9,14,17,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[1,4,8,15,20,23,26,31],[0,2,12,17,21,24,28,30],[2,6,9,14,17,21,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch174 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,12,17,21,24,28,30],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,9,12,17,22,28,30] [3,7,10,13,16,19,25,29] [0,6,11,14,18,21,24,27] [1,4,8,15,20,23,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch172 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch173 sh nf)

theorem branch175 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,12,19,23,27,31],[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[3,5,8,12,19,23,27,31],[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[3,5,8,12,19,23,27,31],[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch176 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,14,17,20,26,29],[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,7,11,14,17,20,26,29],[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,7,11,14,17,20,26,29],[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch177 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,10,15,18,22,25,28],[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,4,10,15,18,22,25,28],[5,7,10,13,15,18,22,26],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch178 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,13,16,21,24,30],[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [2,4,10,15,19,23,27,30] [0,7,8,13,16,22,26,31] [3,6,9,12,18,21,24,29] [1,5,11,14,17,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,19,23,27,30],[1,6,9,13,16,21,24,30],[5,7,10,13,15,18,22,26],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,8,13,16,22,26,31],[1,6,9,13,16,21,24,30],[5,7,10,13,15,18,22,26],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,12,18,21,24,29],[1,6,9,13,16,21,24,30],[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,14,17,20,25,28],[1,6,9,13,16,21,24,30],[5,7,10,13,15,18,22,26],[0,5,9,15,21,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch179 {F : Fam 38} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,13,15,18,22,26],[2,6,9,14,17,21,24,28],[0,5,9,15,21,25,29,31],[1,6,10,14,18,22,26,30]]) : size 8 F < B 38 8 :=
  strict_node nf h [3,5,8,12,19,23,27,31] [0,7,11,14,17,20,26,29] [2,4,10,15,18,22,25,28] [1,6,9,13,16,21,24,30] (by decide +kernel)
    (branch175 sh nf)
    (branch176 sh nf)
    (branch177 sh nf)
    (branch178 sh nf)

end EightTree
end EMC.General
