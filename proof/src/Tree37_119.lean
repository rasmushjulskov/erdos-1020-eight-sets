import Strict
import Tree37_000
import Tree37_002
import Tree37_005
import Tree37_006
import Tree37_015
import Tree37_017
import Tree37_019
import Tree37_020
import Tree37_075
import Tree37_076
import Tree37_077
import Tree37_078
import Tree37_079
import Tree37_080
import Tree37_082
import Tree37_085
import Tree37_089
import Tree37_100
import Tree37_118

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch163 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,12,16,20,24,28,31],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,9,15,18,23,27,30] [1,5,11,16,19,22,26,29] [2,4,8,13,20,24,28,31] [3,7,10,12,14,17,21,25] (by decide +kernel)
    (branch20 sh nf)
    (branch76 sh nf)
    (branch139 sh nf)
    (branch162 sh nf)

theorem branch368 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,5,9,14,22,27,31],[0,8,14,18,23,26,29,31],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,8,10,14,16,19,29] [0,9,13,17,24,26,28,30] [2,3,11,15,18,25,27,31] [4,6,7,12,20,21,22,23] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,5,8,10,14,16,19,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,9,13,17,24,26,28,30],[3,4,5,9,14,22,27,31],[0,8,14,18,23,26,29,31],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,3,11,15,18,25,27,31],[3,4,5,9,14,22,27,31],[0,8,14,18,23,26,29,31],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[4,6,7,12,20,21,22,23],[3,4,5,9,14,22,27,31],[0,8,14,18,23,26,29,31],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch369 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,14,18,23,26,29,31],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,12,18,21,25,28,30] [1,8,10,15,17,23,26,29] [2,7,11,13,16,19,20,24] [3,4,5,9,14,22,27,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,12,18,21,25,28,30],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,8,10,15,17,23,26,29],[0,8,14,18,23,26,29,31],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,11,13,16,19,20,24],[0,8,14,18,23,26,29,31],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (branch368 sh nf)

theorem branch370 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,17,21,25,27,30],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,6,12,14,17,19,27,30] [3,9,10,11,13,15,18,25] [0,7,16,20,21,23,26,31] [2,4,5,8,22,24,28,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,6,12,14,17,19,27,30],[1,5,10,17,21,25,27,30],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,9,10,11,13,15,18,25],[1,5,10,17,21,25,27,30],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,16,20,21,23,26,31],[1,5,10,17,21,25,27,30],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,5,8,22,24,28,29],[1,5,10,17,21,25,27,30],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch371 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,11,13,16,20,24],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,15,20,23,24,27,31] [1,11,12,13,19,22,26,28] [2,5,6,10,16,21,25,29] [3,4,7,8,14,17,18,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,15,20,23,24,27,31],[3,6,9,11,13,16,20,24],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,11,12,13,19,22,26,28],[3,6,9,11,13,16,20,24],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,6,10,16,21,25,29],[3,6,9,11,13,16,20,24],[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,7,8,14,17,18,30],[3,6,9,11,13,16,20,24],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch372 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,8,10,14,18,23,27],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,14,18,23,26,29,31] [1,5,10,17,21,25,27,30] [2,4,7,12,15,19,22,28] [3,6,9,11,13,16,20,24] (by decide +kernel)
    (branch369 sh nf)
    (branch370 sh nf)
    (fun h => discard sh (shrink h [[2,4,7,12,15,19,22,28],[3,5,8,10,14,18,23,27]] (by decide +kernel)) (by decide +kernel))
    (branch371 sh nf)

theorem branch373 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,11,15,17,20,22,26,29],[1,6,12,16,20,24,26,30],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[0,11,15,17,20,22,26,29],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[0,11,15,17,20,22,26,29],[1,6,12,16,20,24,26,30],[2,6,9,11,15,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch374 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,12,16,20,24,26,30],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,11,15,17,20,22,26,29] [1,8,12,14,16,18,21,25] [2,4,7,10,19,23,27,30] [3,5,6,9,13,24,28,31] (by decide +kernel)
    (branch373 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch375 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,8,9,11,13,16,20,24],[0,9,13,19,22,25,27,31],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,4,6,12,13,27,28,29] [1,8,15,16,21,24,30,31] [2,5,11,14,17,18,22,26] [0,7,9,10,19,20,23,25] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,4,6,12,13,27,28,29],[4,8,9,11,13,16,20,24],[0,9,13,19,22,25,27,31],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,9,10,19,20,23,25],[2,6,9,11,15,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch376 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,13,19,22,25,27,31],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,14,18,22,26,29,31] [1,7,10,15,19,23,27,30] [2,5,6,12,17,21,25,28] [4,8,9,11,13,16,20,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch375 sh nf)

theorem branch377 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,11,15,18,21,28],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,19,20,25,28,29,31] [1,10,11,12,15,21,23,26] [2,4,6,16,17,22,24,27] [3,5,8,9,13,14,18,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,19,20,25,28,29,31],[2,4,8,11,15,18,21,28],[2,6,9,11,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,10,11,12,15,21,23,26],[2,4,8,11,15,18,21,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,6,16,17,22,24,27],[2,4,8,11,15,18,21,28],[2,6,9,11,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,8,9,13,14,18,30],[2,4,8,11,15,18,21,28]] (by decide +kernel)) (by decide +kernel))

theorem branch378 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,7,10,14,17,23,29],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,13,14,20,21,24,27,31] [1,10,16,17,18,19,23,25] [2,5,6,11,12,15,28,29] [3,4,7,8,9,22,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,13,14,20,21,24,27,31],[3,5,7,10,14,17,23,29],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,10,16,17,18,19,23,25],[3,5,7,10,14,17,23,29],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,6,11,12,15,28,29],[3,5,7,10,14,17,23,29],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,7,8,9,22,26,30],[3,5,7,10,14,17,23,29],[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29]] (by decide +kernel)) (by decide +kernel))

theorem branch379 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,9,11,15,19,22,26],[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,6,12,16,20,24,26,30] [0,9,13,19,22,25,27,31] [2,4,8,11,15,18,21,28] [3,5,7,10,14,17,23,29] (by decide +kernel)
    (branch374 sh nf)
    (branch376 sh nf)
    (branch377 sh nf)
    (branch378 sh nf)

theorem branch472 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,9,13,18,22,26,29],[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,10,14,18,23,27] [2,6,9,11,15,19,22,26] [0,7,13,17,21,25,29,31] [1,4,12,16,20,24,28,30] (by decide +kernel)
    (branch372 sh nf)
    (branch379 sh nf)
    (branch424 sh nf)
    (branch471 sh nf)

theorem branch491 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F) (fe : F [3,4,5,6,7,8,9,10] = true)
    (h : Exclusions 8 F [[3,6,8,12,16,20,24,28]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,12,16,20,24,28,31] [1,6,10,15,19,23,27,30] [2,4,9,13,18,22,26,29] [3,5,8,11,14,17,21,25] (by decide +kernel)
    (branch163 sh nf)
    (branch367 sh nf)
    (branch472 sh nf)
    (branch490 sh nf fe)

theorem branch1958 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,9,11,13,15,17,21,29],[3,6,9,11,16,21,27,31],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,9,16,18,20,21,28,29],[3,9,11,13,15,17,21,29],[3,6,9,11,16,21,27,31],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[1,4,10,14,17,20,25,29],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,24,25,26],[3,9,11,13,15,17,21,29],[3,6,9,11,16,21,27,31],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[1,4,10,14,17,20,25,29],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1959 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,11,16,21,27,31],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,14,19,24,28,30] [1,4,7,16,18,22,25,31] [2,5,8,12,20,23,26,27] [3,9,11,13,15,17,21,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,10,14,19,24,28,30],[3,6,9,11,16,21,27,31],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,7,16,18,22,25,31],[3,6,9,11,16,21,27,31],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,8,12,20,23,26,27],[3,6,9,11,16,21,27,31],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (branch1958 sh nf)

theorem branch1960 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,8,13,15,18,21,25,30],[4,7,10,12,15,18,24,29],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[4,7,10,12,15,18,24,29],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[0,8,13,15,18,21,25,30],[4,7,10,12,15,18,24,29],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,15,18,20,26,31],[0,8,13,15,18,21,25,30],[4,7,10,12,15,18,24,29],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[0,8,13,15,18,21,25,30],[4,7,10,12,15,18,24,29],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1961 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,10,12,15,18,24,29],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,7,10,11,16,20,22,28] [3,4,6,14,17,23,26,31] [1,5,9,12,19,24,27,29] [0,8,13,15,18,21,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,7,10,11,16,20,22,28],[4,7,10,12,15,18,24,29],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,14,17,23,26,31],[4,7,10,12,15,18,24,29],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,9,12,19,24,27,29],[4,7,10,12,15,18,24,29],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (branch1960 sh nf)

theorem branch1962 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,14,20,25,28,31],[0,2,14,17,20,22,25,28],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,4,7,14,20,25,28,31],[0,2,14,17,20,22,25,28],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[1,4,7,14,20,25,28,31],[0,2,14,17,20,22,25,28],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[1,4,7,14,20,25,28,31],[0,2,14,17,20,22,25,28],[1,4,10,14,17,20,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[1,4,7,14,20,25,28,31],[0,2,14,17,20,22,25,28],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1963 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,14,17,20,22,25,28],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,9,12,18,22,26,30] [2,8,10,13,16,19,23,29] [0,6,11,15,17,21,24,27] [1,4,7,14,20,25,28,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,5,9,12,18,22,26,30],[0,2,14,17,20,22,25,28],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,16,19,23,29],[0,2,14,17,20,22,25,28],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,15,17,21,24,27],[0,2,14,17,20,22,25,28],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (branch1962 sh nf)

theorem branch1964 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,12,17,20,24,27,29],[1,5,8,13,19,23,26,30],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,2,4,20,21,22,26,31] [3,6,10,14,15,16,23,28] [5,8,12,13,17,18,19,29] [0,7,9,11,24,25,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,2,4,20,21,22,26,31],[0,5,12,17,20,24,27,29],[1,5,8,13,19,23,26,30],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,10,14,15,16,23,28],[1,5,8,13,19,23,26,30],[1,4,10,14,17,20,25,29],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[5,8,12,13,17,18,19,29],[0,5,12,17,20,24,27,29],[1,5,8,13,19,23,26,30],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,9,11,24,25,27,30],[0,5,12,17,20,24,27,29],[1,5,8,13,19,23,26,30],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1965 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,13,19,23,26,30],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,12,17,20,24,27,29] [2,7,10,11,14,21,28,30] [1,4,8,16,18,22,23,25] [3,6,9,13,15,19,26,31] (by decide +kernel)
    (branch1964 sh nf)
    (fun h => discard sh (shrink h [[2,7,10,11,14,21,28,30],[1,5,8,13,19,23,26,30],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,8,16,18,22,23,25],[1,5,8,13,19,23,26,30],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,13,15,19,26,31],[1,5,8,13,19,23,26,30],[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1966 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,10,14,17,20,25,29],[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,9,11,16,21,27,31] [4,7,10,12,15,18,24,29] [0,2,14,17,20,22,25,28] [1,5,8,13,19,23,26,30] (by decide +kernel)
    (branch1959 sh nf)
    (branch1961 sh nf)
    (branch1963 sh nf)
    (branch1965 sh nf)

theorem branch2076 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,9,11,14,17,20,23,27],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,10,14,17,20,25,29] [0,7,13,16,19,21,24,28] [3,6,9,12,15,22,26,30] [2,5,8,11,18,23,27,31] (by decide +kernel)
    (branch1966 sh nf)
    (branch2019 sh nf)
    (branch2052 sh nf)
    (branch2075 sh nf)

theorem branch2152 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,7,10,18,25,29,31] [3,9,11,14,17,20,23,27] [2,5,8,13,16,21,26,30] [0,6,12,15,19,22,24,28] (by decide +kernel)
    (branch1957 sh nf)
    (branch2076 sh nf)
    (branch2102 sh nf)
    (branch2151 sh nf)

theorem branch2611 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,8,18,22,26,30,31] [1,5,9,13,17,21,25,29] [2,6,11,14,16,20,23,27] [4,7,10,12,15,19,24,28] (by decide +kernel)
    (branch2152 sh nf)
    (branch2212 sh nf)
    (branch2366 sh nf)
    (branch2610 sh nf)

theorem branch3058 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F) (fe : F [3,4,5,6,7,8,9,10] = true)
    (h : Exclusions 8 F []) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,8,12,16,20,24,28] [2,7,9,13,17,21,25,29] [1,5,10,14,18,22,26,30] [0,4,11,15,19,23,27,31] (by decide +kernel)
    (branch491 sh nf fe)
    (branch1928 sh nf)
    (branch2611 sh nf)
    (branch3057 sh nf)

end Tree37
end EMC.General
