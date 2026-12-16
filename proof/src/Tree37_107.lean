import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2796 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,5,8,11,15,23,26,30],[2,4,9,13,18,21,26,30],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[4,5,8,11,15,23,26,30],[2,4,9,13,18,21,26,30],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[4,5,8,11,15,23,26,30],[2,4,9,13,18,21,26,30],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2797 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,10,14,17,19,22,28],[2,4,9,13,18,21,26,30],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,7,10,14,17,19,22,28],[2,4,9,13,18,21,26,30],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[2,7,10,14,17,19,22,28],[2,4,9,13,18,21,26,30],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[2,7,10,14,17,19,22,28],[2,4,9,13,18,21,26,30],[1,4,7,14,20,24,28,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[2,7,10,14,17,19,22,28],[2,4,9,13,18,21,26,30],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2798 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,9,12,20,25,29,31],[2,4,9,13,18,21,26,30],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,15,18,21,25,28] [3,5,8,12,19,22,27,29] [1,6,9,13,17,23,26,30] [0,7,11,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,14,16,20,24,31],[1,3,9,12,20,25,29,31],[2,4,9,13,18,21,26,30],[1,4,7,14,20,24,28,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2799 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,13,18,21,26,30],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [4,5,8,11,15,23,26,30] [0,6,13,16,18,21,24,27] [2,7,10,14,17,19,22,28] [1,3,9,12,20,25,29,31] (by decide +kernel)
    (branch2796 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2797 sh nf)
    (branch2798 sh nf)

theorem branch2800 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,13,17,23,26,30],[3,6,8,11,15,23,28,31],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,10,15,19,20,25,28] [3,4,8,12,18,21,26,31] [1,5,9,14,16,22,27,29] [0,7,11,13,17,23,24,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,9,14,16,22,27,29],[2,4,8,13,17,23,26,30],[3,6,8,11,15,23,28,31],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2801 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,12,16,20,25,31],[3,6,8,11,15,23,28,31],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,14,18,21,26,31] [2,5,11,12,16,20,25,29] [3,4,8,15,19,23,24,28] [1,7,9,13,17,22,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,14,18,21,26,31],[3,5,9,12,16,20,25,31],[3,6,8,11,15,23,28,31],[1,4,7,14,20,24,28,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,11,12,16,20,25,29],[3,5,9,12,16,20,25,31],[3,6,8,11,15,23,28,31],[1,4,7,14,20,24,28,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2802 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,11,15,19,21,24,28],[3,6,8,11,15,23,28,31],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[1,6,11,15,19,21,24,28],[3,6,8,11,15,23,28,31],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2803 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,10,14,18,22,27,29],[3,6,8,11,15,23,28,31],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,10,12,19,20,25,28] [2,4,11,13,16,22,27,30] [3,5,8,14,18,21,24,31] [1,6,9,15,17,23,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,10,12,19,20,25,28],[3,6,8,11,15,23,28,31],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2804 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,11,15,23,28,31],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,8,13,17,23,26,30] [3,5,9,12,16,20,25,31] [1,6,11,15,19,21,24,28] [0,7,10,14,18,22,27,29] (by decide +kernel)
    (branch2800 sh nf)
    (branch2801 sh nf)
    (branch2802 sh nf)
    (branch2803 sh nf)

theorem branch2805 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,9,12,14,15,18,20,24],[1,5,12,14,17,20,25,29],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[5,9,12,14,15,18,20,24],[1,5,12,14,17,20,25,29],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[5,9,12,14,15,18,20,24],[1,5,12,14,17,20,25,29],[1,4,7,14,20,24,28,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2806 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,12,14,17,20,25,29],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,8,13,19,23,26,29] [3,6,7,11,16,21,28,31] [0,2,10,17,22,25,27,30] [5,9,12,14,15,18,20,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch2805 sh nf)

theorem branch2807 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,10,14,18,21,25,28],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[2,4,10,14,18,21,25,28],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[2,4,10,14,18,21,25,28],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2808 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,11,19,23,27,30],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[3,5,8,11,19,23,27,30],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2809 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,12,16,24,29,31],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[1,6,9,12,16,24,29,31],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[1,6,9,12,16,24,29,31],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,10,12,17,21,27,29],[1,6,9,12,16,24,29,31],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2810 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,13,15,17,20,22,26],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,7,13,15,17,20,22,26],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,7,13,15,17,20,22,26],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,7,13,15,17,20,22,26],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,7,13,15,17,20,22,26],[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2811 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,10,16,19,22,24,27],[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,10,14,18,21,25,28] [3,5,8,11,19,23,27,30] [1,6,9,12,16,24,29,31] [0,7,13,15,17,20,22,26] (by decide +kernel)
    (branch2807 sh nf)
    (branch2808 sh nf)
    (branch2809 sh nf)
    (branch2810 sh nf)

theorem branch2812 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,14,20,24,28,30],[2,7,10,13,16,20,25,30],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,9,13,18,21,26,30] [3,6,8,11,15,23,28,31] [1,5,12,14,17,20,25,29] [0,7,10,16,19,22,24,27] (by decide +kernel)
    (branch2799 sh nf)
    (branch2804 sh nf)
    (branch2806 sh nf)
    (branch2811 sh nf)

end Tree37
end EMC.General
