import Strict

namespace EMC.General
open Cone
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
namespace Tree37
theorem branch1890 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,11,15,18,22,24,28],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,9,15,22,26,29,31] [1,6,11,13,17,18,24,30] [2,7,12,14,16,19,20,23] [3,4,8,10,21,25,27,28] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,9,15,22,26,29,31],[0,9,11,15,18,22,24,28],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,13,17,18,24,30],[0,9,11,15,18,22,24,28],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,12,14,16,19,20,23],[0,9,11,15,18,22,24,28],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,21,25,27,28],[0,9,11,15,18,22,24,28],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch1891 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,5,8,13,19,23,27,30],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,13,18,21,23,26,29] [1,6,9,15,16,22,24,28] [2,4,10,14,17,20,30,31] [3,7,8,11,12,19,25,27] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,13,18,21,23,26,29],[1,5,8,13,19,23,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,9,15,16,22,24,28],[1,5,8,13,19,23,27,30],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,10,14,17,20,30,31],[1,5,8,13,19,23,27,30],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,7,8,11,12,19,25,27],[1,5,8,13,19,23,27,30],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch1892 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,18,22,26,28,31],[2,4,7,16,21,25,29,31],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,7,16,21,25,29,31],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,5,9,18,22,26,28,31],[2,4,7,16,21,25,29,31],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1893 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,6,12,15,17,21,25,27],[2,4,7,16,21,25,29,31],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[2,4,7,16,21,25,29,31],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[1,6,12,15,17,21,25,27],[2,4,7,16,21,25,29,31],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1894 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,8,10,13,14,16,20,24],[2,4,7,16,21,25,29,31],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[3,8,10,13,14,16,20,24],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,11,12,20,22,27,31],[3,8,10,13,14,16,20,24],[2,4,7,16,21,25,29,31],[0,9,13,17,21,25,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,7,14,17,18,25,30],[3,8,10,13,14,16,20,24],[2,4,7,16,21,25,29,31],[0,9,13,17,21,25,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch1895 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,7,16,21,25,29,31],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,9,18,22,26,28,31] [1,6,12,15,17,21,25,27] [2,4,7,11,19,23,29,30] [3,8,10,13,14,16,20,24] (by decide +kernel)
    (branch1892 sh nf)
    (branch1893 sh nf)
    (fun h => discard sh (shrink h [[2,4,7,11,19,23,29,30],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (branch1894 sh nf)

theorem branch1896 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,6,10,12,14,17,20,26],[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,9,16,17,23,29,30] [1,8,12,13,15,19,25,28] [2,4,10,14,18,22,27,31] [3,5,7,11,20,21,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,6,9,16,17,23,29,30],[3,6,10,12,14,17,20,26],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[3,5,7,11,20,21,24,26],[3,6,10,12,14,17,20,26],[0,9,13,17,21,25,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch1897 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,13,17,21,25,27,30],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,11,15,18,22,24,28] [1,5,8,13,19,23,27,30] [2,4,7,16,21,25,29,31] [3,6,10,12,14,17,20,26] (by decide +kernel)
    (branch1890 sh nf)
    (branch1891 sh nf)
    (branch1895 sh nf)
    (branch1896 sh nf)

theorem branch1898 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,13,17,21,25,28,30],[4,6,7,10,14,18,22,28],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[0,9,13,17,21,25,28,30],[4,6,7,10,14,18,22,28],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[4,6,7,10,14,18,22,28],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1899 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,11,14,16,20,23,26],[4,6,7,10,14,18,22,28],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[1,8,11,14,16,20,23,26],[4,6,7,10,14,18,22,28],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[1,8,11,14,16,20,23,26],[4,6,7,10,14,18,22,28],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1900 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,6,10,15,24,29,31],[4,6,7,10,14,18,22,28],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,8,20,21,22,24,29,31] [1,9,12,13,15,19,28,30] [2,5,10,14,16,17,25,27] [3,4,6,7,11,18,23,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,5,10,14,16,17,25,27],[2,5,6,10,15,24,29,31],[4,6,7,10,14,18,22,28],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,6,7,11,18,23,26],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1901 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,7,10,14,18,22,28],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,13,17,21,25,28,30] [1,8,11,14,16,20,23,26] [2,5,6,10,15,24,29,31] [3,4,7,12,18,19,22,27] (by decide +kernel)
    (branch1898 sh nf)
    (branch1899 sh nf)
    (branch1900 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch1902 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,14,18,22,24,27,31],[1,3,11,15,20,24,26,29],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,11,14,23,28,30,31] [1,9,12,13,16,22,24,26] [2,7,8,10,15,17,25,27] [3,4,6,18,19,20,21,29] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,8,10,15,17,25,27],[0,9,14,18,22,24,27,31],[1,3,11,15,20,24,26,29],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1903 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,11,15,20,24,26,29],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,12,17,19,26,29] [1,7,10,11,16,20,23,28] [0,9,14,18,22,24,27,31] [3,4,6,13,15,21,25,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (branch1902 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch1904 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,12,16,19,23,31],[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,18,23,25,28,31] [5,6,8,10,11,15,20,26] [1,4,14,16,19,21,24,27] [2,3,9,12,17,22,29,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1905 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,8,10,12,14,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,13,17,21,25,27,30] [4,6,7,10,14,18,22,28] [1,3,11,15,20,24,26,29] [2,5,8,12,16,19,23,31] (by decide +kernel)
    (branch1897 sh nf)
    (branch1901 sh nf)
    (branch1903 sh nf)
    (branch1904 sh nf)

theorem branch1906 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,4,6,13,20,24,28,30],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,3,10,18,24,27,29,31] [1,5,12,15,20,21,23,25] [2,6,8,11,17,19,26,28] [4,7,9,13,14,16,22,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1907 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,3,9,18,23,27,29,31],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,6,10,15,18,24,25,28] [1,3,7,17,21,22,29,31] [2,4,8,13,19,23,27,30] [5,9,11,12,14,16,20,26] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1908 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,5,9,15,22,26,29,31],[5,7,10,12,15,17,21,25],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,14,17,22,27,28] [3,4,11,12,19,21,25,29] [1,7,9,13,16,20,24,31] [2,6,8,15,18,23,26,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,10,14,17,22,27,28],[5,7,10,12,15,17,21,25],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,16,20,24,31],[0,5,9,15,22,26,29,31],[5,7,10,12,15,17,21,25],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1909 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,11,14,16,18,20,23],[5,7,10,12,15,17,21,25],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,8,13,19,22,26,30] [1,7,9,15,16,20,24,28] [0,6,11,14,18,23,25,31] [3,4,10,12,17,21,27,29] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,8,13,19,22,26,30],[2,8,11,14,16,18,20,23],[5,7,10,12,15,17,21,25],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,15,16,20,24,28],[2,8,11,14,16,18,20,23],[5,7,10,12,15,17,21,25],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,6,11,14,18,23,25,31],[2,8,11,14,16,18,20,23],[5,7,10,12,15,17,21,25],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1910 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,4,7,12,21,24,27,30],[5,7,10,12,15,17,21,25],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,10,11,16,17,27,29],[3,4,7,12,21,24,27,30],[5,7,10,12,15,17,21,25],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[3,4,7,12,21,24,27,30],[5,7,10,12,15,17,21,25],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch1911 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[5,7,10,12,15,17,21,25],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,9,15,22,26,29,31] [1,6,10,13,17,19,25,28] [2,8,11,14,16,18,20,23] [3,4,7,12,21,24,27,30] (by decide +kernel)
    (branch1908 sh nf)
    (fun h => discard sh h (by decide +kernel))
    (branch1909 sh nf)
    (branch1910 sh nf)

theorem branch1912 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,8,11,14,16,19,22,26],[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,17,22,24,28,31] [4,6,8,9,16,19,25,27] [2,3,12,14,20,23,26,29] [1,7,11,13,15,18,21,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1913 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,11,16,20,22,26,29],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,4,6,13,20,24,28,30] [0,3,9,18,23,27,29,31] [5,7,10,12,15,17,21,25] [1,8,11,14,16,19,22,26] (by decide +kernel)
    (branch1906 sh nf)
    (branch1907 sh nf)
    (branch1911 sh nf)
    (branch1912 sh nf)

theorem branch1914 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,7,13,17,21,26,29,31],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [1,5,11,17,20,21,24,27] [3,9,12,15,16,19,22,25] [2,4,6,13,14,18,29,31] [0,7,8,10,23,26,28,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[1,5,11,17,20,21,24,27],[0,7,13,17,21,26,29,31],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,9,12,15,16,19,22,25],[0,7,13,17,21,26,29,31],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,4,6,13,14,18,29,31],[0,7,13,17,21,26,29,31],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1915 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,8,10,14,18,24,27],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,15,22,24,25,28,31],[4,6,8,10,14,18,24,27],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[4,6,8,10,14,18,24,27],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,16,18,19,21,23],[4,6,8,10,14,18,24,27],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[4,6,8,10,14,18,24,27],[1,4,7,13,18,24,28,31],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))

theorem branch1916 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,11,16,20,22,25,28],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [2,5,10,11,16,17,27,29] [0,4,12,22,23,28,30,31] [3,6,8,14,18,19,21,25] [1,7,9,13,15,20,24,26] (by decide +kernel)
    (fun h => discard sh (shrink h [[2,5,10,11,16,17,27,29],[1,3,11,16,20,22,25,28],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[0,4,12,22,23,28,30,31],[1,3,11,16,20,22,25,28],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,6,8,14,18,19,21,25],[1,3,11,16,20,22,25,28],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,7,9,13,15,20,24,26],[1,3,11,16,20,22,25,28],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch1917 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,9,12,15,19,23,30],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,15,22,24,25,28,31],[2,5,9,12,15,19,23,30],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[2,5,9,12,15,19,23,30],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,16,18,19,21,23],[2,5,9,12,15,19,23,30],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[2,5,9,12,15,19,23,30],[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))

theorem branch1918 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,13,18,24,28,31],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,7,13,17,21,26,29,31] [4,6,8,10,14,18,24,27] [1,3,11,16,20,22,25,28] [2,5,9,12,15,19,23,30] (by decide +kernel)
    (branch1914 sh nf)
    (branch1915 sh nf)
    (branch1916 sh nf)
    (branch1917 sh nf)

theorem branch1919 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,4,7,12,21,25,28,30],[0,9,13,17,21,26,28,30],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,9,16,19,24,26,29] [1,5,11,12,20,22,27,31] [2,8,10,13,15,21,23,28] [3,6,7,14,17,18,25,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,4,9,16,19,24,26,29],[1,4,7,12,21,25,28,30],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[2,8,10,13,15,21,23,28],[1,4,7,12,21,25,28,30],[0,9,13,17,21,26,28,30],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1920 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,8,11,14,16,19,23,26],[0,9,13,17,21,26,28,30],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[2,8,11,14,16,19,23,26],[0,9,13,17,21,26,28,30],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,16,18,19,21,23],[2,8,11,14,16,19,23,26],[0,9,13,17,21,26,28,30],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[2,8,11,14,16,19,23,26],[0,9,13,17,21,26,28,30],[2,3,6,15,19,23,27,30],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1921 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[0,9,13,17,21,26,28,30],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,10,15,20,24,29,31] [1,4,7,12,21,25,28,30] [2,8,11,14,16,19,23,26] [3,6,9,13,17,18,22,27] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (branch1919 sh nf)
    (branch1920 sh nf)
    (fun h => discard sh h (by decide +kernel))

theorem branch1922 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[4,6,7,11,14,18,24,27],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,14,18,25,28,29,31] [1,5,10,11,16,20,27,30] [2,6,7,13,15,21,23,26] [3,8,9,12,17,19,22,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,11,16,20,27,30],[4,6,7,11,14,18,24,27],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,7,13,15,21,23,26],[4,6,7,11,14,18,24,27],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1923 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[1,3,10,15,20,22,25,29],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,4,14,18,23,28,29,31] [1,5,10,11,16,20,27,30] [2,6,7,13,15,21,25,26] [3,8,9,12,17,19,22,24] (by decide +kernel)
    (fun h => discard sh h (by decide +kernel))
    (fun h => discard sh (shrink h [[1,5,10,11,16,20,27,30],[1,3,10,15,20,22,25,29],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[2,7,9,13,17,21,25,29]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,6,7,13,15,21,25,26],[1,3,10,15,20,22,25,29],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh h (by decide +kernel))

theorem branch1924 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,5,8,12,16,19,23,31],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,5,15,22,24,25,28,31] [1,6,11,12,17,20,26,29] [2,7,9,16,18,19,21,23] [3,4,8,10,13,14,27,30] (by decide +kernel)
    (fun h => discard sh (shrink h [[0,5,15,22,24,25,28,31],[2,5,8,12,16,19,23,31],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[1,6,11,12,17,20,26,29],[2,5,8,12,16,19,23,31],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[2,7,9,16,18,19,21,23],[2,5,8,12,16,19,23,31],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))
    (fun h => discard sh (shrink h [[3,4,8,10,13,14,27,30],[2,5,8,12,16,19,23,31],[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31]] (by decide +kernel)) (by decide +kernel))

theorem branch1925 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[2,3,6,15,19,23,27,30],[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [0,9,13,17,21,26,28,30] [4,6,7,11,14,18,24,27] [1,3,10,15,20,22,25,29] [2,5,8,12,16,19,23,31] (by decide +kernel)
    (branch1921 sh nf)
    (branch1922 sh nf)
    (branch1923 sh nf)
    (branch1924 sh nf)

theorem branch1926 {F : Fam 37} (sh : Shifted 8 F) (nf : Free 8 F)
    (h : Exclusions 8 F [[3,5,9,11,15,20,24,28],[1,5,10,14,19,23,28,31],[2,7,9,13,17,21,25,29]]) : size 8 F < B 37 8 :=
  strict_node nf h [5,8,10,12,14,17,21,25] [0,9,11,16,20,22,26,29] [1,4,7,13,18,24,28,31] [2,3,6,15,19,23,27,30] (by decide +kernel)
    (branch1905 sh nf)
    (branch1913 sh nf)
    (branch1918 sh nf)
    (branch1925 sh nf)

end Tree37
end EMC.General
