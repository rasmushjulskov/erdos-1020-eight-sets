import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2884 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,11,19,24,28,30],[0,6,10,13,16,22,26,30],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,7,11,19,24,28,30],[0,6,10,13,16,22,26,30],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[2,4,7,11,19,24,28,30],[0,6,10,13,16,22,26,30],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,4,7,11,19,24,28,30],[0,6,10,13,16,22,26,30],[0,3,7,14,22,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2885 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,10,13,16,22,26,30],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,8,10,17,25,29,31] [1,6,13,15,18,21,23,26] [3,9,12,14,16,20,22,27] [2,4,7,11,19,24,28,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2884 sh nf)

theorem branch2886 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,13,16,20,26,30],[2,5,9,13,18,23,26,30],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,10,14,19,20,24,28] [0,7,9,15,16,21,25,29] [3,4,8,13,18,23,27,31] [2,6,11,12,17,22,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,5,10,14,19,20,24,28],[3,7,10,13,16,20,26,30],[2,5,9,13,18,23,26,30],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,9,15,16,21,25,29],[3,7,10,13,16,20,26,30],[2,5,9,13,18,23,26,30],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2887 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,11,14,17,23,25,28],[2,5,9,13,18,23,26,30],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[0,6,11,14,17,23,25,28],[2,5,9,13,18,23,26,30],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[0,6,11,14,17,23,25,28],[2,5,9,13,18,23,26,30],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2888 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,12,19,22,27,31],[2,5,9,13,18,23,26,30],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[2,4,8,12,19,22,27,31],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[2,4,8,12,19,22,27,31],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[2,4,8,12,19,22,27,31],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2889 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,9,15,18,21,24,29],[2,5,9,13,18,23,26,30],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,13,18,22,25,30] [2,7,9,14,17,20,26,31] [1,6,11,15,16,23,24,29] [3,4,8,12,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,13,18,22,25,30],[1,5,9,15,18,21,24,29],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,14,17,20,26,31],[1,5,9,15,18,21,24,29],[2,5,9,13,18,23,26,30],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,12,19,21,27,28],[1,5,9,15,18,21,24,29],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2890 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,13,18,23,26,30],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,7,10,13,16,20,26,30] [0,6,11,14,17,23,25,28] [2,4,8,12,19,22,27,31] [1,5,9,15,18,21,24,29] (by decide +kernel)
    (branch2886 sh nf)
    (branch2887 sh nf)
    (branch2888 sh nf)
    (branch2889 sh nf)

theorem branch2891 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,10,14,17,21,25,29],[3,6,10,12,16,21,27,31],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,10,14,17,21,25,29],[3,6,10,12,16,21,27,31],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[2,4,10,14,17,21,25,29],[0,3,7,14,22,25,29,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2892 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,8,12,19,23,27,31],[3,6,10,12,16,21,27,31],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,6,8,12,19,23,27,31],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,6,8,12,19,23,27,31],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2893 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,10,12,16,21,27,31],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,14,17,21,25,29] [0,7,11,16,18,20,24,28] [3,5,9,13,15,22,26,30] [1,6,8,12,19,23,27,31] (by decide +kernel)
    (branch2891 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2892 sh nf)

theorem branch2894 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,14,17,20,24,29],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,9,13,19,21,27,31] [0,4,11,15,16,22,26,29] [1,7,8,14,17,23,24,28] [3,5,10,12,18,20,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,11,15,16,22,26,29],[0,7,11,14,17,20,24,29],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,10,12,18,20,25,30],[0,7,11,14,17,20,24,29],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2895 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,15,19,22,25,28],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,6,8,12,19,23,25,30] [0,4,11,15,18,20,26,28] [3,5,9,13,17,22,27,31] [2,7,10,14,16,21,24,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,11,15,18,20,26,28],[1,4,8,15,19,22,25,28],[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2896 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,9,12,15,17,20,23,27],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,9,13,18,23,26,30] [3,6,10,12,16,21,27,31] [0,7,11,14,17,20,24,29] [1,4,8,15,19,22,25,28] (by decide +kernel)
    (branch2890 sh nf)
    (branch2893 sh nf)
    (branch2894 sh nf)
    (branch2895 sh nf)

theorem branch2897 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,13,14,17,20,24,28],[2,4,8,14,18,21,25,29],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,13,18,22,25,30] [2,7,9,14,17,20,26,31] [1,6,11,15,16,23,24,29] [3,4,8,12,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,13,18,22,25,30],[0,9,13,14,17,20,24,28],[2,4,8,14,18,21,25,29],[0,3,7,14,22,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,12,19,21,27,28],[0,9,13,14,17,20,24,28],[2,4,8,14,18,21,25,29],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch2898 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,6,18,19,21,23,26],[2,4,8,14,18,21,25,29],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,7,11,15,17,22,26,28] [0,4,10,14,16,21,25,31] [2,6,9,13,19,23,27,30] [3,5,8,12,18,20,24,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,10,14,16,21,25,31],[1,4,6,18,19,21,23,26],[2,4,8,14,18,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,12,18,20,24,29],[1,4,6,18,19,21,23,26],[0,3,7,14,22,25,29,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2899 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,11,16,25,29,31],[2,4,8,14,18,21,25,29],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,13,16,21,25,31] [1,4,10,14,18,22,27,28] [2,7,11,12,19,23,24,29] [0,6,9,15,17,20,26,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,15,17,20,26,30],[2,5,8,11,16,25,29,31],[2,4,8,14,18,21,25,29],[0,3,7,14,22,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2900 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,10,12,15,22,27,30],[2,4,8,14,18,21,25,29],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,10,15,19,20,25,28] [3,4,8,12,18,21,26,31] [1,5,9,14,16,22,27,29] [0,7,11,13,17,23,24,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,13,17,23,24,30],[3,7,10,12,15,22,27,30],[2,4,8,14,18,21,25,29],[0,3,7,14,22,25,29,31],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2901 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,14,18,21,25,29],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,13,14,17,20,24,28] [1,4,6,18,19,21,23,26] [2,5,8,11,16,25,29,31] [3,7,10,12,15,22,27,30] (by decide +kernel)
    (branch2897 sh nf)
    (branch2898 sh nf)
    (branch2899 sh nf)
    (branch2900 sh nf)

theorem branch2902 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,15,19,20,24,27],[1,5,7,11,19,24,28,31],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,8,15,17,22,27,29] [0,4,9,14,19,23,26,30] [2,7,10,12,18,21,24,28] [3,6,11,13,16,20,25,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,9,14,19,23,26,30],[3,7,11,15,19,20,24,27],[1,5,7,11,19,24,28,31],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2903 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,10,14,16,21,28,31],[1,5,7,11,19,24,28,31],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,15,19,21,26,29] [3,6,8,12,16,22,25,30] [2,7,10,14,17,23,24,28] [1,4,9,13,18,20,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,13,18,20,27,31],[0,6,10,14,16,21,28,31],[1,5,7,11,19,24,28,31],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch2904 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,12,17,22,26,30],[1,5,7,11,19,24,28,31],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,15,19,21,26,29] [3,6,8,12,16,22,25,30] [2,7,10,14,17,23,24,28] [1,4,9,13,18,20,27,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2905 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,13,18,23,25,29],[1,5,7,11,19,24,28,31],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[1,4,8,13,18,23,25,29],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2906 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,7,11,19,24,28,31],[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,7,11,15,19,20,24,27] [0,6,10,14,16,21,28,31] [2,5,9,12,17,22,26,30] [1,4,8,13,18,23,25,29] (by decide +kernel)
    (branch2902 sh nf)
    (branch2903 sh nf)
    (branch2904 sh nf)
    (branch2905 sh nf)

theorem branch2907 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,7,14,22,25,29,31],[1,6,10,14,18,22,25,29],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,13,16,22,26,30] [3,9,12,15,17,20,23,27] [2,4,8,14,18,21,25,29] [1,5,7,11,19,24,28,31] (by decide +kernel)
    (branch2885 sh nf)
    (branch2896 sh nf)
    (branch2901 sh nf)
    (branch2906 sh nf)

end Tree37
end EMC.General
