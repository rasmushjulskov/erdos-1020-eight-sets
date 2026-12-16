import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch1929 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,11,12,21,25,28,30],[3,6,9,12,15,21,27,31],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[3,6,9,12,15,21,27,31],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,4,11,12,21,25,28,30],[3,6,9,12,15,21,27,31],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1930 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,12,15,21,27,31],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,3,6,16,19,23,27,31] [0,4,11,12,21,25,28,30] [2,8,10,14,18,20,22,26] [5,7,9,13,15,17,24,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch1929 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1931 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,8,13,18,22,26,29],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,11,13,19,22,27,31] [3,6,8,14,17,20,26,30] [1,4,9,15,18,21,24,28] [2,5,10,12,16,23,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,11,13,19,22,27,31],[1,4,8,13,18,22,26,29],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,14,17,20,26,30],[1,4,8,13,18,22,26,29],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,9,15,18,21,24,28],[1,4,8,13,18,22,26,29],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,12,16,23,25,29],[1,4,8,13,18,22,26,29],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1932 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,9,15,20,23,27,31],[0,5,11,16,19,23,25,30],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[0,3,9,15,20,23,27,31],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,11,12,19,21,25,29],[0,3,9,15,20,23,27,31],[0,5,11,16,19,23,25,30],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,3,9,15,20,23,27,31],[0,5,11,16,19,23,25,30],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,8,15,18,23,26,30],[0,3,9,15,20,23,27,31],[0,5,11,16,19,23,25,30],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch1933 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,11,16,19,23,25,30],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,14,17,22,26,29] [0,3,9,15,20,23,27,31] [1,7,10,12,18,21,24,28] [4,6,11,13,16,19,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch1932 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1934 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,14,16,21,24,28],[2,7,10,14,17,20,24,28],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[3,5,9,14,16,21,24,28],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[2,7,10,14,17,20,24,28],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1935 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,12,17,22,26,31],[2,7,10,14,17,20,24,28],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,16,18,20,21,28,29] [1,6,7,11,14,22,27,31] [2,8,10,13,15,24,25,26] [3,4,5,12,17,19,23,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,7,11,14,22,27,31],[2,6,8,12,17,22,26,31],[2,7,10,14,17,20,24,28],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,5,12,17,19,23,30],[2,7,10,14,17,20,24,28],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1936 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,7,10,14,17,20,24,28],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,10,13,18,20,25,30] [3,5,9,14,16,21,24,28] [0,7,11,15,19,23,27,29] [2,6,8,12,17,22,26,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,10,13,18,20,25,30],[2,7,10,14,17,20,24,28],[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (branch1934 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch1935 sh nf)

theorem branch1937 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,11,15,18,21,23,27],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,9,12,15,21,27,31] [1,4,8,13,18,22,26,29] [0,5,11,16,19,23,25,30] [2,7,10,14,17,20,24,28] (by decide +kernel)
    (branch1930 sh nf)
    (branch1931 sh nf)
    (branch1933 sh nf)
    (branch1936 sh nf)

theorem branch1938 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,15,19,21,25,28],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,11,15,17,21,24,30] [0,7,9,14,19,20,27,28] [3,6,8,12,16,22,26,31] [1,4,10,13,18,23,25,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,11,15,17,21,24,30],[1,7,11,15,19,21,25,28],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,7,9,14,19,20,27,28],[1,7,11,15,19,21,25,28],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,12,16,22,26,31],[1,7,11,15,19,21,25,28],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1939 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,10,12,18,20,24,30],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,11,12,16,20,27,30] [0,5,10,14,18,21,24,31] [3,6,9,13,19,23,25,28] [2,7,8,15,17,22,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,11,12,16,20,27,30],[3,6,10,12,18,20,24,30],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,10,14,18,21,24,31],[3,6,10,12,18,20,24,30],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,13,19,23,25,28],[3,6,10,12,18,20,24,30],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,15,17,22,26,29],[3,6,10,12,18,20,24,30],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch1940 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,8,14,17,22,26,29],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,13,18,22,25,30] [2,7,9,14,17,20,26,31] [1,6,11,15,16,23,24,29] [3,4,8,12,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,13,18,22,25,30],[2,4,8,14,17,22,26,29],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,14,17,20,26,31],[2,4,8,14,17,22,26,29],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,15,16,23,24,29],[2,4,8,14,17,22,26,29],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,12,19,21,27,28],[2,4,8,14,17,22,26,29],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch1941 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,13,16,23,27,31],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,11,12,17,23,24,30] [3,6,9,14,16,22,25,29] [2,7,8,15,18,20,26,31] [1,5,10,13,19,21,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,11,12,17,23,24,30],[0,5,9,13,16,23,27,31],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,9,14,16,22,25,29],[0,5,9,13,16,23,27,31],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,15,18,20,26,31],[0,5,9,13,16,23,27,31],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,13,19,21,27,28],[0,5,9,13,16,23,27,31],[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[1,5,10,14,18,22,26,30]] (by decide +kernel)) (by decide +kernel))

theorem branch1942 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,2,9,14,19,25,28,31],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,7,11,15,19,21,25,28] [3,6,10,12,18,20,24,30] [2,4,8,14,17,22,26,29] [0,5,9,13,16,23,27,31] (by decide +kernel)
    (branch1938 sh nf)
    (branch1939 sh nf)
    (branch1940 sh nf)
    (branch1941 sh nf)

theorem branch1943 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,7,11,15,17,21,25,28],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,13,17,20,26,29] [2,4,9,14,16,21,25,31] [0,6,10,15,19,23,27,30] [1,7,11,12,18,22,24,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,5,8,13,17,20,26,29],[3,7,11,15,17,21,25,28],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,9,14,16,21,25,31],[3,7,11,15,17,21,25,28],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,10,15,19,23,27,30],[3,7,11,15,17,21,25,28],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,11,12,18,22,24,28],[3,7,11,15,17,21,25,28],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1944 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,8,12,20,24,27,30],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,5,8,13,16,21,25,31] [1,4,10,14,18,22,27,28] [2,7,11,12,19,23,24,29] [0,6,9,15,17,20,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[3,5,8,13,16,21,25,31],[0,5,8,12,20,24,27,30],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,14,18,22,27,28],[0,5,8,12,20,24,27,30],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,11,12,19,23,24,29],[0,5,8,12,20,24,27,30],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,9,15,17,20,26,30],[0,5,8,12,20,24,27,30],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1945 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,9,13,16,19,26,31],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,6,11,15,17,21,25,28] [0,4,8,12,18,22,26,30] [3,5,10,13,19,23,27,29] [1,7,9,14,16,20,24,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,6,11,15,17,21,25,28],[1,4,9,13,16,19,26,31],[1,5,8,12,16,22,26,30],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,8,12,18,22,26,30],[1,4,9,13,16,19,26,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,10,13,19,23,27,29],[1,4,9,13,16,19,26,31],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,14,16,20,24,31],[1,4,9,13,16,19,26,31],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1946 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,10,14,18,22,23,29],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,9,15,18,23,27,29] [2,5,11,12,17,21,24,30] [1,4,10,13,19,22,26,28] [3,6,8,14,16,20,25,31] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,7,9,15,18,23,27,29],[2,6,10,14,18,22,23,29],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,11,12,17,21,24,30],[2,6,10,14,18,22,23,29],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,10,13,19,22,26,28],[2,6,10,14,18,22,23,29],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,14,16,20,25,31],[2,6,10,14,18,22,23,29],[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1947 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,12,16,22,26,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,7,11,15,17,21,25,28] [0,5,8,12,20,24,27,30] [1,4,9,13,16,19,26,31] [2,6,10,14,18,22,23,29] (by decide +kernel)
    (branch1943 sh nf)
    (branch1944 sh nf)
    (branch1945 sh nf)
    (branch1946 sh nf)

theorem branch1948 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,11,14,16,21,25,29],[0,4,10,14,20,24,28,30],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[1,7,11,14,16,21,25,29],[0,4,10,14,20,24,28,30],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,7,11,14,16,21,25,29],[0,4,10,14,20,24,28,30],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1949 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,15,19,22,24,28],[0,4,10,14,20,24,28,30],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[3,5,9,15,19,22,24,28],[0,4,10,14,20,24,28,30],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1950 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,4,10,14,20,24,28,30],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,8,12,17,23,27,30] [0,6,10,13,18,20,26,31] [1,7,11,14,16,21,25,29] [3,5,9,15,19,22,24,28] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch1948 sh nf)
    (branch1949 sh nf)

theorem branch1951 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,9,11,15,19,27,31],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,10,13,19,20,25,30] [3,5,9,14,16,22,24,28] [0,7,11,15,18,23,27,31] [2,6,8,12,17,21,26,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1952 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,11,15,19,23,27,31],[1,7,13,16,18,21,23,26],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,11,12,16,20,27,30] [0,5,10,14,18,21,24,31] [3,6,9,13,19,23,25,28] [2,7,8,15,17,22,26,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,11,12,16,20,27,30],[0,7,11,15,19,23,27,31],[1,7,13,16,18,21,23,26],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,5,10,14,18,21,24,31],[1,7,13,16,18,21,23,26],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1953 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,6,8,12,17,22,26,30],[1,7,13,16,18,21,23,26],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,3,9,15,18,22,28,29] [1,4,6,13,16,21,25,26] [0,12,14,17,20,23,24,27] [5,7,8,10,11,19,30,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,4,6,13,16,21,25,26],[2,6,8,12,17,22,26,30]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1954 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,7,13,16,18,21,23,26],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,4,10,13,18,20,25,29] [3,5,9,14,16,21,24,28] [0,7,11,15,19,23,27,31] [2,6,8,12,17,22,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,4,10,13,18,20,25,29],[1,7,13,16,18,21,23,26],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch1952 sh nf)
    (branch1953 sh nf)

theorem branch1955 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,12,17,22,25,29],[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,11,17,21,24,26,27] [1,7,10,12,14,20,28,30] [2,4,9,16,18,22,23,25] [3,5,6,13,15,19,29,31] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1956 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,7,10,13,17,20,24,29],[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,10,14,20,24,28,30] [3,6,9,11,15,19,27,31] [1,7,13,16,18,21,23,26] [2,5,8,12,17,22,25,29] (by decide +kernel)
    (branch1950 sh nf)
    (branch1951 sh nf)
    (branch1954 sh nf)
    (branch1955 sh nf)

theorem branch1957 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,10,18,25,29,31],[0,3,8,18,22,26,30,31],[1,5,10,14,18,22,26,30]]) : size 8 F < B 37 8 :=
  strict_node nf h [3,6,11,15,18,21,23,27] [0,2,9,14,19,25,28,31] [1,5,8,12,16,22,26,30] [4,7,10,13,17,20,24,29] (by decide +kernel)
    (branch1937 sh nf)
    (branch1942 sh nf)
    (branch1947 sh nf)
    (branch1956 sh nf)

end Tree37
end EMC.General
