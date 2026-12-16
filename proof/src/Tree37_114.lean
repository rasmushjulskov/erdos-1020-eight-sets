import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2973 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,12,14,16,19,22,26],[5,7,10,13,16,18,21,27],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,8,14,19,24,26,31] [3,7,9,12,17,21,22,29] [0,5,11,15,16,20,25,30] [1,4,10,13,18,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2974 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,15,20,25,28,30],[5,7,10,13,16,18,21,27],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [4,6,8,10,15,23,25,31] [0,5,13,17,18,22,24,28] [2,7,9,14,16,20,21,29] [1,3,11,12,19,26,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2975 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,11,17,21,24,29],[5,7,10,13,16,18,21,27],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[2,6,9,11,17,21,24,29],[5,7,10,13,16,18,21,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2976 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,13,18,23,27,31],[5,7,10,13,16,18,21,27],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,6,13,18,25,26,28] [0,3,7,19,21,29,30,31] [5,8,10,12,15,16,22,24] [1,9,11,14,17,20,23,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,6,13,18,25,26,28],[5,7,10,13,16,18,21,27],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2977 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,13,16,18,21,27],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,12,14,16,19,22,26] [1,4,8,15,20,25,28,30] [2,6,9,11,17,21,24,29] [3,5,7,13,18,23,27,31] (by decide +kernel)
    (branch2973 sh nf)
    (branch2974 sh nf)
    (branch2975 sh nf)
    (branch2976 sh nf)

theorem branch2978 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,14,16,19,23,28],[1,9,12,15,17,19,22,26],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,8,15,18,22,26,30] [2,7,9,14,17,21,24,28] [1,5,10,12,16,23,27,29] [0,4,11,13,19,20,25,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,11,13,19,20,25,31],[0,8,11,14,16,19,23,28],[1,9,12,15,17,19,22,26],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch2979 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,12,20,25,29,31],[1,9,12,15,17,19,22,26],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,7,11,13,22,29,30] [0,2,12,17,21,25,28,31] [5,8,10,14,16,18,19,23] [1,4,9,15,20,24,26,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2980 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,12,17,22,26,30],[1,3,9,17,21,24,26,30],[1,9,12,15,17,19,22,26],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,9,12,17,22,26,30],[1,3,9,17,21,24,26,30],[1,9,12,15,17,19,22,26],[2,6,10,12,16,20,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,5,9,12,17,22,26,30],[1,3,9,17,21,24,26,30],[1,9,12,15,17,19,22,26],[2,6,10,12,16,20,26,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2981 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,9,17,21,24,26,30],[1,9,12,15,17,19,22,26],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,14,16,20,25,29] [0,7,11,15,18,21,24,27] [3,5,9,12,17,22,26,30] [1,6,8,13,19,23,28,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2980 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch2982 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,10,13,15,18,22,27],[1,9,12,15,17,19,22,26],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,9,14,16,23,24,30] [3,7,8,13,17,21,26,31] [0,5,11,12,19,22,27,29] [1,4,10,15,18,20,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,15,18,20,25,28],[4,6,10,13,15,18,22,27],[1,9,12,15,17,19,22,26],[2,6,10,12,16,20,26,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2983 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,12,15,17,19,22,26],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,11,14,16,19,23,28] [2,5,7,12,20,25,29,31] [1,3,9,17,21,24,26,30] [4,6,10,13,15,18,22,27] (by decide +kernel)
    (branch2978 sh nf)
    (branch2979 sh nf)
    (branch2981 sh nf)
    (branch2982 sh nf)

theorem branch2984 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,12,15,17,20,22,28],[0,3,8,14,23,25,28,30],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,10,12,15,17,20,22,28],[0,3,8,14,23,25,28,30],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,10,12,15,17,20,22,28],[0,3,8,14,23,25,28,30],[2,6,10,12,16,20,26,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2985 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,14,19,21,23,27],[0,3,8,14,23,25,28,30],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,6,9,14,19,21,23,27],[0,3,8,14,23,25,28,30],[2,6,10,12,16,20,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,6,9,14,19,21,23,27],[0,3,8,14,23,25,28,30],[2,6,10,12,16,20,26,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2986 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,7,11,16,25,29,31],[0,3,8,14,23,25,28,30],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,5,7,11,16,25,29,31],[0,3,8,14,23,25,28,30],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,5,7,11,16,25,29,31],[0,3,8,14,23,25,28,30],[2,6,10,12,16,20,26,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2987 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,8,14,23,25,28,30],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,12,15,17,20,22,28] [3,6,9,14,19,21,23,27] [1,4,8,13,18,24,26,30] [2,5,7,11,16,25,29,31] (by decide +kernel)
    (branch2984 sh nf)
    (branch2985 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2986 sh nf)

theorem branch2988 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,15,18,21,23,27],[2,4,6,11,20,24,29,31],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2989 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,2,10,13,17,24,28,31],[2,4,6,11,20,24,29,31],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,2,10,13,17,24,28,31],[2,4,6,11,20,24,29,31],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,2,10,13,17,24,28,31],[2,4,6,11,20,24,29,31],[2,6,10,12,16,20,26,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2990 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,12,14,16,19,22,26],[2,4,6,11,20,24,29,31],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2991 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,11,20,24,29,31],[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,7,9,15,18,21,23,27] [0,4,6,11,20,25,29,30] [1,2,10,13,17,24,28,31] [5,8,12,14,16,19,22,26] (by decide +kernel)
    (branch2988 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2989 sh nf)
    (branch2990 sh nf)

theorem branch2992 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,12,16,20,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [5,7,10,13,16,18,21,27] [1,9,12,15,17,19,22,26] [0,3,8,14,23,25,28,30] [2,4,6,11,20,24,29,31] (by decide +kernel)
    (branch2977 sh nf)
    (branch2983 sh nf)
    (branch2987 sh nf)
    (branch2991 sh nf)

end Tree37
end EMC.General
