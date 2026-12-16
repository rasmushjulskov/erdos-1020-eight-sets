import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch3011 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,7,16,21,27,30,31],[2,4,6,11,20,24,28,30],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,13,16,21,25,31] [1,4,10,14,18,22,27,28] [2,7,11,12,19,23,24,29] [0,6,9,15,17,20,26,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,15,17,20,26,30],[0,3,7,16,21,27,30,31],[2,4,6,11,20,24,28,30],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3012 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,9,12,20,24,25,29],[2,4,6,11,20,24,28,30],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[1,5,9,12,20,24,25,29],[2,4,6,11,20,24,28,30],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3013 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,11,20,24,28,30],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,7,16,21,27,30,31] [4,8,10,13,15,18,23,26] [2,6,11,14,17,19,22,28] [1,5,9,12,20,24,25,29] (by decide +kernel)
    (branch3011 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch3012 sh nf)

theorem branch3014 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,13,20,23,26,29],[0,3,7,17,21,25,29,31],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[2,4,8,13,20,23,26,29],[0,3,7,17,21,25,29,31],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3015 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,12,16,19,22,25,27],[0,3,7,17,21,25,29,31],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,14,16,20,24,31],[1,5,12,16,19,22,25,27],[0,3,7,17,21,25,29,31],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3016 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,10,14,17,21,28,30],[0,3,7,17,21,25,29,31],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,3,7,17,21,25,29,31],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,6,10,14,17,21,28,30],[0,3,7,17,21,25,29,31],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3017 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,7,17,21,25,29,31],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,8,13,20,23,26,29] [3,7,9,11,15,18,24,31] [1,5,12,16,19,22,25,27] [0,6,10,14,17,21,28,30] (by decide +kernel)
    (branch3014 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch3015 sh nf)
    (branch3016 sh nf)

theorem branch3018 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,12,15,18,21,23,27],[5,8,10,13,15,18,22,26],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3019 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,13,16,19,26,29],[5,8,10,13,15,18,22,26],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,10,15,18,21,25,28],[1,7,11,13,16,19,26,29],[5,8,10,13,15,18,22,26],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,14,16,20,24,31],[1,7,11,13,16,19,26,29],[5,8,10,13,15,18,22,26],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3020 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,14,20,24,28,30],[5,8,10,13,15,18,22,26],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,18,21,27,28] [1,6,9,14,17,23,25,30] [0,7,11,15,19,22,26,29] [3,4,10,12,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3021 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,10,17,22,25,31],[5,8,10,13,15,18,22,26],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[3,5,8,10,17,22,25,31],[5,8,10,13,15,18,22,26],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3022 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,13,15,18,22,26],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,12,15,18,21,23,27] [1,7,11,13,16,19,26,29] [2,4,6,14,20,24,28,30] [3,5,8,10,17,22,25,31] (by decide +kernel)
    (branch3018 sh nf)
    (branch3019 sh nf)
    (branch3020 sh nf)
    (branch3021 sh nf)

theorem branch3023 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,6,17,22,26,28,31],[1,9,12,14,16,19,23,27],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,4,6,17,22,26,28,31],[1,9,12,14,16,19,23,27],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,4,6,17,22,26,28,31],[1,9,12,14,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3024 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,10,13,15,19,23,29],[1,9,12,14,16,19,23,27],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,8,10,13,15,19,23,29],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,8,10,13,15,19,23,29],[1,9,12,14,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3025 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,9,11,12,14,18,20,25],[1,9,12,14,16,19,23,27],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3026 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,3,7,16,21,24,27,30],[1,9,12,14,16,19,23,27],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,14,18,21,26,31] [2,5,11,12,16,20,25,29] [3,4,8,15,19,23,24,28] [1,7,9,13,17,22,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,11,12,16,20,25,29],[2,3,7,16,21,24,27,30],[1,9,12,14,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3027 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,12,14,16,19,23,27],[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,6,17,22,26,28,31] [1,8,10,13,15,19,23,29] [5,9,11,12,14,18,20,25] [2,3,7,16,21,24,27,30] (by decide +kernel)
    (branch3023 sh nf)
    (branch3024 sh nf)
    (branch3025 sh nf)
    (branch3026 sh nf)

theorem branch3028 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,15,17,20,24,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,6,11,20,24,28,30] [0,3,7,17,21,25,29,31] [5,8,10,13,15,18,22,26] [1,9,12,14,16,19,23,27] (by decide +kernel)
    (branch3013 sh nf)
    (branch3017 sh nf)
    (branch3022 sh nf)
    (branch3027 sh nf)

end Tree37
end EMC.General
