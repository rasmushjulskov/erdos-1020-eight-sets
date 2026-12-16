import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch77 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,6,10,20,25,29,31],[1,5,10,16,18,22,26,30],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,3,9,15,18,22,28,29] [1,4,6,13,16,21,25,26] [0,12,14,17,20,23,24,27] [5,7,8,10,11,19,30,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,3,9,15,18,22,28,29],[1,5,6,10,20,25,29,31],[1,5,10,16,18,22,26,30],[0,3,7,16,24,28,30,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,6,13,16,21,25,26],[1,5,6,10,20,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch78 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,12,15,17,19,23,26],[1,5,10,16,18,22,26,30],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,18,21,27,28] [1,6,9,14,17,23,25,30] [0,7,11,15,19,22,26,29] [3,4,10,12,16,20,24,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,11,15,19,22,26,29],[2,8,12,15,17,19,23,26],[1,5,10,16,18,22,26,30],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch79 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,14,16,18,22,27],[1,5,10,16,18,22,26,30],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[3,7,11,14,16,18,22,27],[1,5,10,16,18,22,26,30],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch80 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,16,18,22,26,30],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,13,21,24,28,30] [1,5,6,10,20,25,29,31] [2,8,12,15,17,19,23,26] [3,7,11,14,16,18,22,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch77 sh nf)
    (branch78 sh nf)
    (branch79 sh nf)

theorem branch81 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,6,9,13,18,24,29,31],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[0,6,9,13,18,24,29,31],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[0,6,9,13,18,24,29,31],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[0,6,9,13,18,24,29,31],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[0,6,9,13,18,24,29,31],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch82 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,11,21,25,28,30],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,4,8,11,21,25,28,30],[0,8,11,15,19,21,25,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[1,4,8,11,21,25,28,30],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[1,4,8,11,21,25,28,30],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch83 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,10,14,16,20,23,27],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[2,7,10,14,16,20,23,27],[0,8,11,15,19,21,25,29],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[2,7,10,14,16,20,23,27],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch84 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,12,15,17,19,22,26],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[3,5,12,15,17,19,22,26],[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch85 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,11,15,19,21,25,29],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,9,13,18,24,29,31] [1,4,8,11,21,25,28,30] [2,7,10,14,16,20,23,27] [3,5,12,15,17,19,22,26] (by decide +kernel)
    (branch81 sh nf)
    (branch82 sh nf)
    (branch83 sh nf)
    (branch84 sh nf)

theorem branch86 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,11,16,21,27,31],[2,7,12,14,17,20,23,27],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,11,15,20,22,27,30] [1,7,12,13,19,23,25,26] [2,4,5,9,21,24,28,29] [3,6,10,14,16,17,18,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,5,9,21,24,28,29],[2,5,9,11,16,21,27,31],[2,7,12,14,17,20,23,27],[0,3,7,16,24,28,30,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch87 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,12,15,18,22,25,29],[2,7,12,14,17,20,23,27],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,8,17,21,23,28,30] [1,4,11,12,19,25,27,31] [2,6,7,13,15,22,24,29] [3,9,10,14,16,18,20,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,8,17,21,23,28,30],[0,8,12,15,18,22,25,29],[2,7,12,14,17,20,23,27],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,7,13,15,22,24,29],[0,8,12,15,18,22,25,29],[2,7,12,14,17,20,23,27],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch88 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,10,14,20,23,26,28],[2,7,12,14,17,20,23,27],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,9,17,21,23,26,30] [1,3,10,13,19,25,28,31] [2,6,7,12,15,22,27,29] [4,8,11,14,16,18,20,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch89 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,13,17,19,24,30],[2,7,12,14,17,20,23,27],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,16,17,18,24,26,27] [1,8,11,12,15,22,28,30] [2,5,6,14,19,21,23,29] [3,7,9,10,13,20,25,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch90 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,12,14,17,20,23,27],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,9,11,16,21,27,31] [0,8,12,15,18,22,25,29] [1,6,10,14,20,23,26,28] [3,4,7,13,17,19,24,30] (by decide +kernel)
    (branch86 sh nf)
    (branch87 sh nf)
    (branch88 sh nf)
    (branch89 sh nf)

theorem branch91 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,14,19,25,28,31],[3,4,6,9,13,24,28,31],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,8,12,17,21,25,30] [1,6,10,15,18,23,27,31] [0,5,9,13,16,22,24,28] [2,7,11,14,19,20,26,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,10,15,18,23,27,31],[1,4,7,14,19,25,28,31],[3,4,6,9,13,24,28,31],[0,3,7,16,24,28,30,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,9,13,16,22,24,28],[1,4,7,14,19,25,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,11,14,19,20,26,29],[1,4,7,14,19,25,28,31],[3,4,6,9,13,24,28,31],[0,3,7,16,24,28,30,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch92 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,11,16,17,20,23,26],[3,4,6,9,13,24,28,31],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,12,20,23,25,31] [1,5,6,15,17,28,29,30] [2,8,10,13,18,21,22,27] [3,4,11,14,16,19,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,12,20,23,25,31],[2,8,11,16,17,20,23,26],[3,4,6,9,13,24,28,31],[0,3,7,16,24,28,30,31],[3,6,8,12,16,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch93 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,6,9,13,24,28,31],[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,9,12,21,24,27,30] [1,4,7,14,19,25,28,31] [2,8,11,16,17,20,23,26] [3,5,10,13,15,18,22,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch91 sh nf)
    (branch92 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch94 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,7,16,24,28,30,31],[2,4,8,13,20,24,28,31],[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,10,16,18,22,26,30] [0,8,11,15,19,21,25,29] [2,7,12,14,17,20,23,27] [3,4,6,9,13,24,28,31] (by decide +kernel)
    (branch80 sh nf)
    (branch85 sh nf)
    (branch90 sh nf)
    (branch93 sh nf)

end Tree37
end EMC.General
