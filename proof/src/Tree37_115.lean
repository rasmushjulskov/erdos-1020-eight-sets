import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2993 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,6,17,21,24,28,30],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,9,12,18,20,25,31] [0,7,11,15,16,22,26,29] [2,5,10,13,17,23,27,30] [1,4,8,14,19,21,24,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,6,9,12,18,20,25,31],[0,2,6,17,21,24,28,30],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,8,14,19,21,24,28],[0,2,6,17,21,24,28,30],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2994 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,13,15,23,28,31],[1,3,7,12,20,26,29,31],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[1,3,7,12,20,26,29,31],[1,5,9,15,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2995 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,7,16,20,22,25,29],[1,3,7,12,20,26,29,31],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[1,3,7,12,20,26,29,31],[1,5,9,15,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[0,5,7,16,20,22,25,29],[1,3,7,12,20,26,29,31],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2996 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,8,12,14,17,19,24,27],[1,3,7,12,20,26,29,31],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,11,12,16,20,27,30] [0,5,10,14,18,21,24,31] [3,6,9,13,19,23,25,28] [2,7,8,15,17,22,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,11,12,16,20,27,30],[1,3,7,12,20,26,29,31],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,10,14,18,21,24,31],[3,8,12,14,17,19,24,27],[1,3,7,12,20,26,29,31],[1,5,9,15,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2997 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,7,12,20,26,29,31],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,10,11,18,21,26,30] [2,6,9,13,15,23,28,31] [0,5,7,16,20,22,25,29] [3,8,12,14,17,19,24,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch2994 sh nf)
    (branch2995 sh nf)
    (branch2996 sh nf)

theorem branch2998 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,11,18,23,28,31],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,12,17,22,27,30] [3,5,9,14,16,21,24,31] [2,4,8,15,19,23,26,29] [1,6,10,13,18,20,25,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,12,17,22,27,30],[3,5,8,11,18,23,28,31],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,10,13,18,20,25,28],[3,5,8,11,18,23,28,31],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2999 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,12,16,20,26,30],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,6,10,12,16,20,26,30],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,6,10,12,16,20,26,30],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[2,6,10,12,16,20,26,30],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3000 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,13,15,17,19,22,25],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,8,15,17,23,27,30] [3,7,9,12,18,21,25,29] [1,5,10,13,19,20,26,28] [0,6,11,14,16,22,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,20,26,28],[0,9,13,15,17,19,22,25],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3001 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,14,21,24,27,29],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[1,4,7,14,21,24,27,29],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[1,4,7,14,21,24,27,29],[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3002 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,13,15,18,23,27],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,11,18,23,28,31] [2,6,10,12,16,20,26,30] [0,9,13,15,17,19,22,25] [1,4,7,14,21,24,27,29] (by decide +kernel)
    (branch2998 sh nf)
    (branch2999 sh nf)
    (branch3000 sh nf)
    (branch3001 sh nf)

theorem branch3003 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,11,18,23,27,30],[4,9,11,14,16,19,22,25],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,6,17,23,27,29,31] [1,8,10,14,16,19,21,28] [5,9,11,12,13,15,20,26] [2,3,7,18,22,24,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,10,14,16,19,21,28],[2,5,9,11,18,23,27,30],[4,9,11,14,16,19,22,25],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3004 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,12,16,20,25,29],[4,9,11,14,16,19,22,25],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,11,16,17,19,23,29] [1,7,12,13,15,18,26,28] [2,5,6,14,21,25,27,30] [3,4,9,10,20,22,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3005 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,10,13,15,19,24,31],[0,8,13,15,17,19,22,26],[4,9,11,14,16,19,22,25],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[4,6,10,13,15,19,24,31],[0,8,13,15,17,19,22,26],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[4,6,10,13,15,19,24,31],[0,8,13,15,17,19,22,26],[4,9,11,14,16,19,22,25],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[4,6,10,13,15,19,24,31],[0,8,13,15,17,19,22,26],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[4,6,10,13,15,19,24,31],[0,8,13,15,17,19,22,26],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch3006 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,15,17,19,22,26],[4,9,11,14,16,19,22,25],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,3,8,18,20,23,25,30] [2,7,9,12,17,22,27,29] [0,5,11,14,16,21,26,28] [4,6,10,13,15,19,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch3005 sh nf)

theorem branch3007 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,6,14,21,24,28,31],[4,9,11,14,16,19,22,25],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,8,14,16,18,23,27] [4,7,10,11,17,19,28,29] [1,5,9,13,15,21,30,31] [0,2,12,20,22,24,25,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,6,8,14,16,18,23,27],[1,4,6,14,21,24,28,31],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,9,13,15,21,30,31],[1,4,6,14,21,24,28,31],[4,9,11,14,16,19,22,25],[1,5,9,15,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch3008 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,9,11,14,16,19,22,25],[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,9,11,18,23,27,30] [3,7,10,12,16,20,25,29] [0,8,13,15,17,19,22,26] [1,4,6,14,21,24,28,31] (by decide +kernel)
    (branch3003 sh nf)
    (branch3004 sh nf)
    (branch3006 sh nf)
    (branch3007 sh nf)

theorem branch3009 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,9,15,18,21,24,28],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,2,6,17,21,24,28,30] [1,3,7,12,20,26,29,31] [5,8,10,13,15,18,23,27] [4,9,11,14,16,19,22,25] (by decide +kernel)
    (branch2993 sh nf)
    (branch2997 sh nf)
    (branch3002 sh nf)
    (branch3008 sh nf)

end Tree37
end EMC.General
