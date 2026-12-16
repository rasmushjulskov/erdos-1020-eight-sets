import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2846 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,11,18,24,28,30],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,2,12,17,19,24,28,30] [4,6,9,10,15,20,26,31] [1,3,5,18,21,22,27,29] [7,8,11,13,14,16,23,25] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2847 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,7,11,21,25,28,30],[0,3,6,17,21,25,29,31],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[0,3,6,17,21,25,29,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2848 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,6,17,21,25,29,31],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,12,20,23,29,31] [1,5,7,11,21,25,28,30] [2,8,10,14,17,19,24,27] [3,6,13,15,16,18,22,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch2847 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2849 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,9,12,21,27,29,31],[5,8,10,13,15,19,22,27],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,18,20,25,29] [0,5,9,15,16,21,26,31] [3,6,8,12,17,22,24,30] [1,4,10,14,19,23,27,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,15,16,21,26,31],[1,3,9,12,21,27,29,31],[5,8,10,13,15,19,22,27],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,12,17,22,24,30],[1,3,9,12,21,27,29,31],[5,8,10,13,15,19,22,27],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2850 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,13,15,19,22,27],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [4,6,8,11,15,22,25,30] [0,5,13,16,18,20,24,28] [2,7,10,14,17,19,23,26] [1,3,9,12,21,27,29,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,10,14,17,19,23,26],[5,8,10,13,15,19,22,27],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (branch2849 sh nf)

theorem branch2851 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,8,11,15,23,26,30],[1,9,12,14,16,20,23,26],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[4,6,8,11,15,23,26,30],[1,9,12,14,16,20,23,26],[1,4,8,15,19,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[4,6,8,11,15,23,26,30],[1,9,12,14,16,20,23,26],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[4,6,8,11,15,23,26,30],[1,9,12,14,16,20,23,26],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2852 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,13,16,18,20,24,28],[1,9,12,14,16,20,23,26],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[0,5,13,16,18,20,24,28],[1,9,12,14,16,20,23,26],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,5,13,16,18,20,24,28],[1,9,12,14,16,20,23,26],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,5,13,16,18,20,24,28],[1,9,12,14,16,20,23,26],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2853 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,12,14,16,20,23,26],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [4,6,8,11,15,23,26,30] [0,5,13,16,18,20,24,28] [2,7,10,14,17,19,22,27] [1,3,9,12,21,25,29,31] (by decide +kernel)
    (branch2851 sh nf)
    (branch2852 sh nf)
    (fun h => discard sh (shrink h [[2,7,10,14,17,19,22,27],[1,9,12,14,16,20,23,26],[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2854 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,13,17,22,27,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,7,11,18,24,28,30] [0,3,6,17,21,25,29,31] [5,8,10,13,15,19,22,27] [1,9,12,14,16,20,23,26] (by decide +kernel)
    (branch2846 sh nf)
    (branch2848 sh nf)
    (branch2850 sh nf)
    (branch2853 sh nf)

theorem branch2855 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,9,12,18,23,25,29],[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,10,14,19,20,24,28] [0,7,9,15,16,21,25,29] [3,4,8,13,18,23,27,31] [2,6,11,12,17,22,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,5,10,14,19,20,24,28],[2,7,9,12,18,23,25,29],[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,9,15,16,21,25,29],[2,7,9,12,18,23,25,29],[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,13,18,23,27,31],[2,7,9,12,18,23,25,29],[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,11,12,17,22,26,30],[2,7,9,12,18,23,25,29],[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch2856 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,11,14,16,19,21,26],[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,9,14,19,21,27,28] [0,5,8,15,17,20,24,30] [2,7,10,12,16,22,26,29] [1,4,11,13,18,23,25,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,6,9,14,19,21,27,28],[4,8,11,14,16,19,21,26],[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,8,15,17,20,24,30],[4,8,11,14,16,19,21,26],[0,4,10,15,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,10,12,16,22,26,29],[4,8,11,14,16,19,21,26],[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,11,13,18,23,25,31],[4,8,11,14,16,19,21,26],[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch2857 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,9,12,18,23,25,29] [4,8,11,14,16,19,21,26] [1,5,10,13,17,22,27,30] [0,3,6,15,20,24,28,31] (by decide +kernel)
    (branch2855 sh nf)
    (branch2856 sh nf)
    (fun h => discard sh (shrink h [[1,5,10,13,17,22,27,30],[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,3,6,15,20,24,28,31],[0,4,10,15,18,21,24,28],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch2858 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,12,17,20,24,28,29],[2,4,7,11,17,24,29,31],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[2,4,7,11,17,24,29,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[0,2,12,17,20,24,28,29],[2,4,7,11,17,24,29,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[0,2,12,17,20,24,28,29],[2,4,7,11,17,24,29,31],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2859 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,11,17,24,29,31],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,2,12,17,20,24,28,29] [4,5,9,10,14,22,25,31] [1,3,7,16,19,21,27,30] [6,8,11,13,15,18,23,26] (by decide +kernel)
    (branch2858 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2860 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,13,16,21,26,30],[0,3,6,18,21,25,28,30],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[3,6,9,13,16,21,26,30],[0,3,6,18,21,25,28,30],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2861 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,10,14,19,22,24,27],[0,3,6,18,21,25,28,30],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,8,10,14,19,22,24,27],[0,3,6,18,21,25,28,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,8,10,14,19,22,24,27],[0,3,6,18,21,25,28,30],[1,4,8,15,19,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2862 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,12,15,18,20,23,28],[0,3,6,18,21,25,28,30],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,11,13,19,22,26,30] [1,4,8,14,16,21,25,29] [0,5,9,12,18,23,27,28] [3,6,10,15,17,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,8,14,16,21,25,29],[1,5,12,15,18,20,23,28],[0,3,6,18,21,25,28,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,12,18,23,27,28],[1,5,12,15,18,20,23,28],[0,3,6,18,21,25,28,30],[3,5,8,12,19,23,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2863 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,6,18,21,25,28,30],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,9,13,16,21,26,30] [2,4,7,11,17,25,29,31] [0,8,10,14,19,22,24,27] [1,5,12,15,18,20,23,28] (by decide +kernel)
    (branch2860 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2861 sh nf)
    (branch2862 sh nf)

theorem branch2864 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,15,19,21,23,26],[5,8,10,13,15,19,22,27],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,8,12,15,19,21,23,26],[5,8,10,13,15,19,22,27],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,8,12,15,19,21,23,26],[5,8,10,13,15,19,22,27],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2865 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,9,11,18,24,28,31],[5,8,10,13,15,19,22,27],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,13,18,22,25,30] [2,7,9,14,17,20,26,31] [1,6,11,15,16,23,24,29] [3,4,8,12,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,13,18,22,25,30],[1,6,9,11,18,24,28,31],[5,8,10,13,15,19,22,27],[1,4,8,15,19,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2866 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,14,17,20,27,29],[5,8,10,13,15,19,22,27],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,4,7,14,17,20,27,29],[5,8,10,13,15,19,22,27],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[3,4,7,14,17,20,27,29],[5,8,10,13,15,19,22,27],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2867 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,13,15,19,22,27],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,13,16,22,25,30] [0,8,12,15,19,21,23,26] [1,6,9,11,18,24,28,31] [3,4,7,14,17,20,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch2864 sh nf)
    (branch2865 sh nf)
    (branch2866 sh nf)

theorem branch2868 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,10,16,19,21,24,27],[1,9,12,14,16,20,23,26],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,10,18,20,26,27,31] [4,7,9,12,17,23,24,25] [5,8,11,14,15,16,21,30] [1,2,6,13,19,22,28,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,2,6,13,19,22,28,29],[0,7,10,16,19,21,24,27],[1,9,12,14,16,20,23,26]] (by decide +kernel)) (by decide +kernel))

theorem branch2869 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,12,18,20,26,29],[1,9,12,14,16,20,23,26],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[3,5,8,12,18,20,26,29],[1,9,12,14,16,20,23,26],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,6,15,17,28,29,30],[3,5,8,12,18,20,26,29],[1,9,12,14,16,20,23,26],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,18,21,22,27],[3,5,8,12,18,20,26,29],[1,9,12,14,16,20,23,26],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[3,5,8,12,18,20,26,29],[1,9,12,14,16,20,23,26],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2870 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,11,14,17,22,25,30],[1,9,12,14,16,20,23,26],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,9,12,18,22,27,29] [1,5,8,14,17,20,24,31] [0,7,11,15,19,21,25,28] [3,6,10,13,16,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,4,9,12,18,22,27,29],[1,4,11,14,17,22,25,30],[1,9,12,14,16,20,23,26],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,8,14,17,20,24,31],[1,4,11,14,17,22,25,30],[1,9,12,14,16,20,23,26],[3,5,8,12,19,23,26,30],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2871 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,13,15,23,28,31],[1,9,12,14,16,20,23,26],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[2,6,9,13,15,23,28,31],[1,9,12,14,16,20,23,26],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2872 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,9,12,14,16,20,23,26],[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,10,16,19,21,24,27] [3,5,8,12,18,20,26,29] [1,4,11,14,17,22,25,30] [2,6,9,13,15,23,28,31] (by decide +kernel)
    (branch2868 sh nf)
    (branch2869 sh nf)
    (branch2870 sh nf)
    (branch2871 sh nf)

theorem branch2873 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,12,19,23,26,30],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,7,11,17,24,29,31] [0,3,6,18,21,25,28,30] [5,8,10,13,15,19,22,27] [1,9,12,14,16,20,23,26] (by decide +kernel)
    (branch2859 sh nf)
    (branch2863 sh nf)
    (branch2867 sh nf)
    (branch2872 sh nf)

theorem branch2874 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,11,17,24,28,30],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,1,6,21,25,27,28,31] [3,5,8,9,15,22,29,30] [4,7,10,12,18,19,23,26] [2,11,13,14,16,17,20,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[4,7,10,12,18,19,23,26],[2,5,9,11,17,24,28,30],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2875 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,7,12,21,26,29,31],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,8,15,17,21,27,30] [0,6,11,14,19,23,24,28] [2,7,9,12,18,22,26,31] [3,5,10,13,16,20,25,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2876 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,10,13,15,19,23,27],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,13,15,19,20,24,26] [1,7,10,11,17,22,27,30] [3,4,9,14,16,21,25,29] [2,6,8,12,18,23,28,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,13,15,19,20,24,26],[4,8,10,13,15,19,23,27],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,12,18,23,28,31],[4,8,10,13,15,19,23,27],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2877 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,9,12,19,22,26,30],[0,6,14,16,18,20,22,25],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[0,6,14,16,18,20,22,25],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,18,21,22,27],[2,7,9,12,19,22,26,30],[0,6,14,16,18,20,22,25],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,14,16,19,24,26],[2,7,9,12,19,22,26,30],[0,6,14,16,18,20,22,25],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2878 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,8,13,16,24,28,31],[0,6,14,16,18,20,22,25],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,6,14,16,18,20,22,25],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[3,6,8,13,16,24,28,31],[0,6,14,16,18,20,22,25],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2879 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,11,15,17,20,23,29],[0,6,14,16,18,20,22,25],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[0,5,11,15,17,20,23,29],[0,6,14,16,18,20,22,25],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[0,5,11,15,17,20,23,29],[0,6,14,16,18,20,22,25],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,5,11,15,17,20,23,29],[0,6,14,16,18,20,22,25],[1,4,8,15,19,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,5,11,15,17,20,23,29],[0,6,14,16,18,20,22,25],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch2880 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,14,16,18,20,22,25],[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,9,12,19,22,26,30] [1,4,10,14,18,21,25,27] [3,6,8,13,16,24,28,31] [0,5,11,15,17,20,23,29] (by decide +kernel)
    (branch2877 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch2878 sh nf)
    (branch2879 sh nf)

theorem branch2881 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,14,16,20,25,29],[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,9,11,17,24,28,30] [1,3,7,12,21,26,29,31] [4,8,10,13,15,19,23,27] [0,6,14,16,18,20,22,25] (by decide +kernel)
    (branch2874 sh nf)
    (branch2875 sh nf)
    (branch2876 sh nf)
    (branch2880 sh nf)

theorem branch2882 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,15,19,22,26,29],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,9,13,17,22,27,31] [0,4,10,15,18,21,24,28] [3,5,8,12,19,23,26,30] [1,7,11,14,16,20,25,29] (by decide +kernel)
    (branch2854 sh nf)
    (branch2857 sh nf)
    (branch2873 sh nf)
    (branch2881 sh nf)

end Tree37
end EMC.General
