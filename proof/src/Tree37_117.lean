import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch3029 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,10,15,18,21,25,28],[1,7,12,15,18,21,24,27],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,6,18,23,27,29,30] [1,8,10,14,17,19,21,28] [5,9,11,12,13,15,20,26] [2,3,7,16,22,24,25,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,10,14,17,19,21,28],[2,4,10,15,18,21,25,28],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3030 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,10,13,19,26,30,31],[3,5,7,12,19,24,27,29],[1,7,12,15,18,21,24,27],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,3,10,13,19,26,30,31],[1,7,12,15,18,21,24,27],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,3,10,13,19,26,30,31],[3,5,7,12,19,24,27,29],[1,7,12,15,18,21,24,27],[4,8,11,13,16,19,23,27],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3031 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,12,19,24,27,29],[1,7,12,15,18,21,24,27],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [4,6,8,11,15,23,25,27] [0,5,12,16,18,22,24,28] [2,7,9,14,17,20,21,29] [1,3,10,13,19,26,30,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch3030 sh nf)

theorem branch3032 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,13,17,23,26,30],[1,7,12,15,18,21,24,27],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,6,17,23,27,29,30] [1,8,10,14,16,19,21,28] [5,9,11,12,13,15,20,26] [2,3,7,18,22,24,25,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,10,14,16,19,21,28],[1,6,9,13,17,23,26,30],[1,7,12,15,18,21,24,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3033 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,14,16,20,22,31],[1,7,12,15,18,21,24,27],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,8,13,16,20,26,31] [2,4,10,14,17,23,24,30] [1,5,9,15,19,21,27,29] [0,7,11,12,18,22,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3034 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,12,15,18,21,24,27],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,7,12,19,24,27,29] [1,6,9,13,17,23,26,30] [0,8,11,14,16,20,22,31] (by decide +kernel)
    (branch3029 sh nf)
    (branch3031 sh nf)
    (branch3032 sh nf)
    (branch3033 sh nf)

theorem branch3035 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,7,17,22,26,29,31],[2,6,10,14,17,20,23,29],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[1,3,7,17,22,26,29,31],[2,6,10,14,17,20,23,29],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3036 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,15,18,21,25],[2,6,10,14,17,20,23,29],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,12,19,22,27,29],[5,8,10,12,15,18,21,25],[2,6,10,14,17,20,23,29],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,13,17,23,26,30],[5,8,10,12,15,18,21,25],[2,6,10,14,17,20,23,29],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,14,16,20,24,31],[5,8,10,12,15,18,21,25],[2,6,10,14,17,20,23,29],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3037 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,14,17,20,23,29],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,6,13,19,24,28,30] [1,3,7,17,22,26,29,31] [5,8,10,12,15,18,21,25] [0,9,11,14,16,20,23,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch3035 sh nf)
    (branch3036 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch3038 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,10,15,18,22,25,28],[0,4,9,11,16,26,30,31],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[2,5,10,15,18,22,25,28],[0,4,9,11,16,26,30,31],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3039 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,12,19,23,27,29],[0,4,9,11,16,26,30,31],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,4,7,12,19,23,27,29],[0,4,9,11,16,26,30,31],[4,8,11,13,16,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,4,7,12,19,23,27,29],[0,4,9,11,16,26,30,31],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3040 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,14,16,20,24,31],[0,4,9,11,16,26,30,31],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,8,11,14,16,20,24,31],[0,4,9,11,16,26,30,31],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,4,9,11,16,26,30,31],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3041 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,9,11,16,26,30,31],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,15,18,22,25,28] [3,4,7,12,19,23,27,29] [1,6,9,13,17,21,26,30] [0,8,11,14,16,20,24,31] (by decide +kernel)
    (branch3038 sh nf)
    (branch3039 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch3040 sh nf)

theorem branch3042 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,13,19,24,26,30],[3,5,8,13,19,22,25,28],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[2,4,6,13,19,24,26,30],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3043 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,8,16,23,27,29,31],[3,5,8,13,19,22,25,28],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,8,13,18,23,26,29] [3,5,9,12,16,20,24,31] [1,6,11,15,19,21,25,28] [0,7,10,14,17,22,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3044 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,12,15,18,21,25],[3,5,8,13,19,22,25,28],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[5,7,10,12,15,18,21,25],[3,5,8,13,19,22,25,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,18,21,22,27],[5,7,10,12,15,18,21,25],[3,5,8,13,19,22,25,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[5,7,10,12,15,18,21,25],[3,5,8,13,19,22,25,28],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3045 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,11,14,17,20,22,28],[3,5,8,13,19,22,25,28],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,10,12,17,22,24,28] [1,6,9,14,18,23,26,31] [0,7,8,15,19,21,27,30] [2,5,11,13,16,20,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3046 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,13,19,22,25,28],[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,6,13,19,24,26,30] [0,3,8,16,23,27,29,31] [5,7,10,12,15,18,21,25] [1,9,11,14,17,20,22,28] (by decide +kernel)
    (branch3042 sh nf)
    (branch3043 sh nf)
    (branch3044 sh nf)
    (branch3045 sh nf)

theorem branch3047 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,11,13,16,19,23,27],[2,5,9,12,16,21,27,31],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,7,12,15,18,21,24,27] [2,6,10,14,17,20,23,29] [0,4,9,11,16,26,30,31] [3,5,8,13,19,22,25,28] (by decide +kernel)
    (branch3034 sh nf)
    (branch3037 sh nf)
    (branch3041 sh nf)
    (branch3046 sh nf)

end Tree37
end EMC.General
