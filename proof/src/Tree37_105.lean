import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch2744 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,7,18,23,24,28,31],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,9,13,19,21,27,31] [0,4,11,15,16,22,26,29] [1,7,8,14,17,23,24,28] [3,5,10,12,18,20,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,11,15,16,22,26,29],[0,2,7,18,23,24,28,31],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,10,12,18,20,25,30],[0,2,7,18,23,24,28,31],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch2745 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,11,14,17,19,22,25],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,8,11,14,17,19,22,25],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[1,8,11,14,17,19,22,25],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[1,8,11,14,17,19,22,25],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[1,8,11,14,17,19,22,25],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2746 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,10,13,15,20,27,30],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,10,18,20,26,27,31] [4,7,9,12,17,23,24,25] [5,8,11,14,15,16,21,30] [1,2,6,13,19,22,28,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[4,7,9,12,17,23,24,25],[3,5,10,13,15,20,27,30],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,2,6,13,19,22,28,29],[0,5,11,14,18,21,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch2747 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,9,12,16,21,26,29],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,9,10,19,24,29,30] [1,5,7,13,23,25,26,28] [2,4,8,14,16,20,22,31] [3,11,12,15,17,18,21,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,9,10,19,24,29,30],[4,6,9,12,16,21,26,29],[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,8,14,16,20,22,31],[4,6,9,12,16,21,26,29],[0,5,11,14,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2748 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,14,19,23,27,31],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,2,7,18,23,24,28,31] [1,8,11,14,17,19,22,25] [3,5,10,13,15,20,27,30] [4,6,9,12,16,21,26,29] (by decide +kernel)
    (branch2744 sh nf)
    (branch2745 sh nf)
    (branch2746 sh nf)
    (branch2747 sh nf)

theorem branch2749 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,11,14,16,20,24,26],[0,3,9,17,20,24,28,30],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[2,4,11,14,16,20,24,26],[0,3,9,17,20,24,28,30],[0,5,11,14,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[2,4,11,14,16,20,24,26],[0,3,9,17,20,24,28,30],[0,5,11,14,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,15,18,20,26,31],[2,4,11,14,16,20,24,26],[0,3,9,17,20,24,28,30],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[2,4,11,14,16,20,24,26],[0,3,9,17,20,24,28,30],[0,5,11,14,18,21,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch2750 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,10,13,17,21,28,31],[0,3,9,17,20,24,28,30],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,6,18,19,25,26,30] [2,8,9,12,14,21,27,31] [1,10,13,15,16,17,22,23] [3,5,7,11,20,24,28,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,11,20,24,28,29],[0,7,10,13,17,21,28,31],[0,3,9,17,20,24,28,30],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch2751 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,15,19,23,25,29],[0,3,9,17,20,24,28,30],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,6,18,19,24,25,27] [1,8,9,12,14,21,30,31] [2,10,13,15,16,17,22,23] [3,5,7,11,20,26,28,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,9,12,14,21,30,31],[1,5,8,15,19,23,25,29],[0,3,9,17,20,24,28,30],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2752 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,12,18,22,27,30],[0,3,9,17,20,24,28,30],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,6,18,19,25,26,27] [0,8,9,12,14,21,30,31] [2,10,13,15,16,17,22,23] [3,5,7,11,20,24,28,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2753 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,9,17,20,24,28,30],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,11,14,16,20,24,26] [0,7,10,13,17,21,28,31] [1,5,8,15,19,23,25,29] [3,6,9,12,18,22,27,30] (by decide +kernel)
    (branch2749 sh nf)
    (branch2750 sh nf)
    (branch2751 sh nf)
    (branch2752 sh nf)

theorem branch2754 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,10,13,16,19,22,27],[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[2,8,10,13,16,19,22,27],[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[2,8,10,13,16,19,22,27],[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,15,18,20,26,31],[2,8,10,13,16,19,22,27],[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[2,8,10,13,16,19,22,27],[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2755 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,9,11,12,15,18,21,25],[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[4,9,11,12,15,18,21,25],[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[4,9,11,12,15,18,21,25],[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,15,18,20,26,31],[4,9,11,12,15,18,21,25],[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2756 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,7,14,20,24,28,31],[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[1,5,7,14,20,24,28,31],[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch2757 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,12,16,22,26,29],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,6,17,23,26,29,30] [2,8,10,13,16,19,22,27] [4,9,11,12,15,18,21,25] [1,5,7,14,20,24,28,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch2754 sh nf)
    (branch2755 sh nf)
    (branch2756 sh nf)

theorem branch2758 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,9,12,18,22,26,30],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,14,18,21,26,31] [2,5,11,12,16,20,25,29] [3,4,8,15,19,23,24,28] [1,7,9,13,17,22,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,11,12,16,20,25,29],[3,7,9,12,18,22,26,30],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,15,19,23,24,28],[3,7,9,12,18,22,26,30],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,17,22,27,30],[3,7,9,12,18,22,26,30],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2759 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,15,19,24,28,31],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,10,12,19,20,25,28] [2,4,11,13,16,22,27,30] [3,5,8,14,18,21,24,31] [1,6,9,15,17,23,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,10,12,19,20,25,28],[2,5,8,15,19,24,28,31],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,14,18,21,24,31],[2,5,8,15,19,24,28,31],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,15,17,23,26,29],[2,5,8,15,19,24,28,31],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2760 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,14,17,21,25,27],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[1,6,10,14,17,21,25,27],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[1,6,10,14,17,21,25,27],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,15,18,20,26,31],[1,6,10,14,17,21,25,27],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[1,6,10,14,17,21,25,27],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[0,4,11,15,19,23,27,31]] (by decide +kernel)) (by decide +kernel))

theorem branch2761 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,7,9,12,18,22,26,30] [0,4,11,13,16,20,23,29] [2,5,8,15,19,24,28,31] [1,6,10,14,17,21,25,27] (by decide +kernel)
    (branch2758 sh nf)
    (fun h => discard sh (shrink h [[0,4,11,13,16,20,23,29],[4,7,11,13,15,18,21,25],[0,5,11,14,18,21,24,28]] (by decide +kernel)) (by decide +kernel))
    (branch2759 sh nf)
    (branch2760 sh nf)

theorem branch2762 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,11,14,18,21,24,28],[3,7,11,15,17,20,24,28],[0,4,11,15,19,23,27,31]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,8,14,19,23,27,31] [0,3,9,17,20,24,28,30] [2,6,10,12,16,22,26,29] [4,7,11,13,15,18,21,25] (by decide +kernel)
    (branch2748 sh nf)
    (branch2753 sh nf)
    (branch2757 sh nf)
    (branch2761 sh nf)

end Tree37
end EMC.General
