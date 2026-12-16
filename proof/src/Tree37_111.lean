import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2908 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,13,16,20,24,31],[0,10,13,15,17,19,22,25],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,8,13,16,20,26,31] [2,4,10,14,17,23,24,30] [1,5,9,15,19,21,27,29] [0,7,11,12,18,22,25,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2909 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,15,18,21,25,28],[0,10,13,15,17,19,22,25],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,14,18,21,25,30] [2,7,10,13,16,20,24,31] [3,4,8,15,17,23,26,28] [1,6,9,12,19,22,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2910 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,11,14,16,20,23,29],[3,4,8,14,19,23,26,29],[0,10,13,15,17,19,22,25],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,5,11,14,16,20,23,29],[3,4,8,14,19,23,26,29],[0,10,13,15,17,19,22,25],[4,6,9,12,15,21,26,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[3,5,11,14,16,20,23,29],[3,4,8,14,19,23,26,29],[0,10,13,15,17,19,22,25],[4,6,9,12,15,21,26,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2911 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,8,14,19,23,26,29],[0,10,13,15,17,19,22,25],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,11,14,16,20,23,29] [1,6,9,13,19,21,26,30] [2,4,10,12,17,24,25,31] [0,7,8,15,18,22,27,28] (by decide +kernel)
    (branch2910 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2912 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,10,12,17,22,27,30],[0,10,13,15,17,19,22,25],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,11,13,17,21,24,29] [2,5,10,12,18,22,25,28] [3,4,8,15,19,23,27,30] [1,7,9,14,16,20,26,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2913 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,10,13,15,17,19,22,25],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,6,11,13,16,20,24,31] [2,5,9,15,18,21,25,28] [3,4,8,14,19,23,26,29] [0,7,10,12,17,22,27,30] (by decide +kernel)
    (branch2908 sh nf)
    (branch2909 sh nf)
    (branch2911 sh nf)
    (branch2912 sh nf)

theorem branch2914 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,6,19,23,26,29,30],[1,4,8,14,21,24,27,30],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,10,14,19,20,24,28] [0,7,9,15,16,21,25,29] [3,4,8,13,18,23,27,31] [2,6,11,12,17,22,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,5,10,14,19,20,24,28],[0,3,6,19,23,26,29,30],[1,4,8,14,21,24,27,30],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,9,15,16,21,25,29],[0,3,6,19,23,26,29,30],[1,4,8,14,21,24,27,30],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2915 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,13,15,18,21,24],[1,4,8,14,21,24,27,30],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[5,8,10,13,15,18,21,24],[1,4,8,14,21,24,27,30],[4,6,9,12,15,21,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,18,21,22,27],[5,8,10,13,15,18,21,24],[1,4,8,14,21,24,27,30],[4,6,9,12,15,21,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[5,8,10,13,15,18,21,24],[1,4,8,14,21,24,27,30],[4,6,9,12,15,21,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2916 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,11,14,16,20,22,27],[1,4,8,14,21,24,27,30],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,9,11,14,16,20,22,27],[1,4,8,14,21,24,27,30],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[1,9,11,14,16,20,22,27],[1,4,8,14,21,24,27,30],[4,6,9,12,15,21,26,30],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2917 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,14,21,24,27,30],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,7,12,17,25,28,31] [0,3,6,19,23,26,29,30] [5,8,10,13,15,18,21,24] [1,9,11,14,16,20,22,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch2914 sh nf)
    (branch2915 sh nf)
    (branch2916 sh nf)

theorem branch2918 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,6,19,23,26,29,30],[2,6,9,12,16,20,26,29],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[0,4,6,19,23,26,29,30],[2,6,9,12,16,20,26,29],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[0,4,6,19,23,26,29,30],[2,6,9,12,16,20,26,29],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2919 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,12,16,20,26,29],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,6,19,23,26,29,30] [1,9,11,13,16,18,21,28] [5,8,10,12,14,17,20,25] [2,3,7,15,22,24,27,31] (by decide +kernel)
    (branch2918 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2920 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,7,19,23,27,29,31],[3,5,7,11,18,23,28,31],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,10,12,19,20,25,28] [2,4,11,13,16,22,27,30] [3,5,8,14,18,21,24,31] [1,6,9,15,17,23,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,10,12,19,20,25,28],[0,3,7,19,23,27,29,31],[3,5,7,11,18,23,28,31],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2921 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,15,18,21,24],[3,5,7,11,18,23,28,31],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[5,8,10,12,15,18,21,24],[3,5,7,11,18,23,28,31],[4,6,9,12,15,21,26,30],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2922 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,11,14,16,20,22,26],[3,5,7,11,18,23,28,31],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,9,11,14,16,20,22,26],[3,5,7,11,18,23,28,31],[4,6,9,12,15,21,26,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,9,11,14,16,20,22,26],[3,5,7,11,18,23,28,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2923 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,11,18,23,28,31],[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,6,13,17,25,28,30] [0,3,7,19,23,27,29,31] [5,8,10,12,15,18,21,24] [1,9,11,14,16,20,22,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch2920 sh nf)
    (branch2921 sh nf)
    (branch2922 sh nf)

theorem branch2924 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,9,12,15,21,26,30],[4,8,11,13,17,19,23,27],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,10,13,15,17,19,22,25] [1,4,8,14,21,24,27,30] [2,6,9,12,16,20,26,29] [3,5,7,11,18,23,28,31] (by decide +kernel)
    (branch2913 sh nf)
    (branch2917 sh nf)
    (branch2919 sh nf)
    (branch2923 sh nf)

end Tree37
end EMC.General
