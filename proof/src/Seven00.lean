import UnionCount

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace Tree7

theorem branch0 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,14,19,23,27],[0,9,13,17,20,23,24],[1,4,10,15,19,23,26],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [5,9,10,12,14,19,22] [3,7,8,11,16,17,26] [2,4,6,13,21,23,24] [0,1,15,18,20,25,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch1 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,11,13,17,20,24],[0,9,13,17,20,23,24],[1,4,10,15,19,23,26],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,6,7,13,17,25,27] [0,8,12,14,18,24,26] [4,5,9,11,15,16,22] [1,2,10,19,20,21,23] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch2 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,12,16,21,25],[0,9,13,17,20,23,24],[1,4,10,15,19,23,26],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,13,17,18,20,22] [3,4,10,11,16,19,24] [2,5,7,14,21,23,25] [1,6,9,12,15,26,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch3 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,15,18,22,26],[0,9,13,17,20,23,24],[1,4,10,15,19,23,26],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch4 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,13,17,20,23,24],[1,4,10,15,19,23,26],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,4,8,14,19,23,27] [1,5,11,13,17,20,24] [3,6,9,12,16,21,25] [0,7,10,15,18,22,26] (by decide +kernel)
    (branch0 sh nf)
    (branch1 sh nf)
    (branch2 sh nf)
    (branch3 sh nf)

theorem branch5 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,7,12,19,22,27],[1,4,10,15,19,23,26],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,13,18,20,25,26] [1,4,9,12,17,22,27] [2,5,7,15,16,21,23] [3,6,10,11,14,19,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch6 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,11,16,25,26],[1,4,10,15,19,23,26],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,12,15,21,22,26] [1,4,7,14,18,25,27] [2,5,10,13,17,20,23] [3,6,9,11,16,19,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch7 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,10,14,15,18,21],[1,4,10,15,19,23,26],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,12,18,20,23,27] [1,4,9,14,17,21,25] [2,6,8,11,13,24,26] [3,5,7,15,16,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch8 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,15,19,23,26],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,13,17,20,23,24] [1,6,7,12,19,22,27] [2,5,8,11,16,25,26] [3,4,10,14,15,18,21] (by decide +kernel)
    (branch4 sh nf)
    (branch5 sh nf)
    (branch6 sh nf)
    (branch7 sh nf)

theorem branch9 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,7,16,19,23,25],[0,6,11,14,22,24,25],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,12,14,17,21,27] [1,5,15,16,23,25,26] [2,7,8,11,13,18,22] [3,4,6,10,19,20,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch10 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,12,14,20,24,27],[0,6,11,14,22,24,25],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch11 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,13,18,21,26],[0,6,11,14,22,24,25],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch12 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,10,11,15,17,22],[0,6,11,14,22,24,25],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,5,10,15,16,23,27] [0,6,11,14,17,21,25] [3,4,9,12,18,20,26] [1,7,8,13,19,22,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch13 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,11,14,22,24,25],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,7,16,19,23,25] [1,4,12,14,20,24,27] [2,5,9,13,18,21,26] [3,8,10,11,15,17,22] (by decide +kernel)
    (branch9 sh nf)
    (branch10 sh nf)
    (branch11 sh nf)
    (branch12 sh nf)

theorem branch14 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,15,16,21,23,27],[1,4,10,17,19,26,27],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,5,9,14,16,20,27] [0,7,11,15,19,23,26] [1,6,10,12,17,21,24] [3,4,8,13,18,22,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch15 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,11,20,24,25],[1,4,10,17,19,26,27],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,12,17,19,20,24,25] [1,6,7,8,9,23,27] [2,4,11,13,18,21,26] [3,5,10,14,15,16,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch16 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,12,17,19,26],[1,4,10,17,19,26,27],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,12,17,19,20,24,25] [1,6,7,8,9,23,27] [2,4,11,13,18,21,26] [3,5,10,14,15,16,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch17 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,10,13,14,18,22],[1,4,10,17,19,26,27],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,12,18,20,23,27] [1,4,9,14,17,21,25] [2,6,8,11,13,24,26] [3,5,7,15,16,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch18 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,17,19,26,27],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,15,16,21,23,27] [1,4,9,11,20,24,25] [2,5,8,12,17,19,26] [3,7,10,13,14,18,22] (by decide +kernel)
    (branch14 sh nf)
    (branch15 sh nf)
    (branch16 sh nf)
    (branch17 sh nf)

theorem branch19 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,12,18,22,25,27],[2,5,8,15,16,21,23],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [5,6,9,11,14,22,23] [3,4,10,15,16,24,26] [0,8,13,19,20,21,25] [1,2,7,12,17,18,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch20 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,14,19,24,26],[2,5,8,15,16,21,23],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,14,18,23,27] [2,7,9,12,16,20,24] [1,6,10,15,17,22,25] [3,4,8,13,19,21,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch21 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,7,13,16,20,21],[2,5,8,15,16,21,23],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [5,6,9,11,14,22,23] [3,4,10,15,16,24,26] [0,8,13,19,20,21,25] [1,2,7,12,17,18,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch22 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,9,11,15,17,23],[2,5,8,15,16,21,23],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,15,21,23,24,25] [1,7,10,11,12,14,26] [2,4,8,13,20,22,27] [3,5,6,16,17,18,19] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch23 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,15,16,21,23],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,12,18,22,25,27] [1,4,10,14,19,24,26] [2,5,7,13,16,20,21] [3,8,9,11,15,17,23] (by decide +kernel)
    (branch19 sh nf)
    (branch20 sh nf)
    (branch21 sh nf)
    (branch22 sh nf)

theorem branch24 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,15,21,23,24],[3,7,9,12,13,18,20],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch25 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,13,17,19,20],[3,7,9,12,13,18,20],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,12,17,19,20,24,25] [1,6,7,8,9,23,27] [2,4,11,13,18,21,26] [3,5,10,14,15,16,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch26 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,14,18,25,27],[3,7,9,12,13,18,20],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch27 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,11,16,22,26],[3,7,9,12,13,18,20],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch28 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,12,13,18,20],[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,12,15,21,23,24] [1,6,10,13,17,19,20] [2,4,9,14,18,25,27] [3,5,7,11,16,22,26] (by decide +kernel)
    (branch24 sh nf)
    (branch25 sh nf)
    (branch26 sh nf)
    (branch27 sh nf)

theorem branch29 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,16,21,25],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,11,14,22,24,25] [1,4,10,17,19,26,27] [2,5,8,15,16,21,23] [3,7,9,12,13,18,20] (by decide +kernel)
    (branch13 sh nf)
    (branch18 sh nf)
    (branch23 sh nf)
    (branch28 sh nf)

theorem branch30 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,10,15,19,22,25],[0,5,13,17,22,25,27],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch31 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,17,20,21,27],[0,5,13,17,22,25,27],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [5,9,10,12,14,19,22] [3,7,8,11,16,17,26] [2,4,6,13,21,23,24] [0,1,15,18,20,25,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch32 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,8,9,12,13,18,23],[0,5,13,17,22,25,27],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,4,10,13,17,23,26] [1,5,9,15,18,20,25] [0,7,11,14,19,21,27] [3,6,8,12,16,22,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch33 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,13,17,22,25,27],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,22,25] [2,4,7,17,20,21,27] [5,8,9,12,13,18,23] [1,3,11,14,16,24,26] (by decide +kernel)
    (branch30 sh nf)
    (branch31 sh nf)
    (branch32 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch34 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,15,18,20,23,25],[1,4,11,14,19,21,26],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,13,17,18,20,22] [3,4,10,11,16,19,24] [2,5,7,14,21,23,25] [1,6,9,12,15,26,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch35 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,6,11,12,14,17,22],[1,4,11,14,19,21,26],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,12,13,18,20,21,22] [1,5,8,15,17,23,24] [2,4,10,11,14,16,25] [3,6,7,9,19,26,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch36 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,9,10,16,21,24],[1,4,11,14,19,21,26],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,12,13,18,20,21,22] [1,5,8,15,17,23,24] [2,4,10,11,14,16,25] [3,6,7,9,19,26,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch37 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,14,19,21,26],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,15,18,20,23,25] [1,2,8,13,19,26,27] [4,6,11,12,14,17,22] [3,5,9,10,16,21,24] (by decide +kernel)
    (branch34 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch35 sh nf)
    (branch36 sh nf)

theorem branch38 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,12,15,20,24],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,13,17,21,22,26] [1,3,12,18,20,24,25] [5,7,10,11,14,16,19] [2,4,6,9,15,23,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch39 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,13,17,19,20,27],[3,7,9,10,16,18,23],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,10,12,19,20,25] [2,4,11,13,16,22,27] [3,5,8,14,18,21,24] [1,6,9,15,17,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch40 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,11,16,22,26],[3,7,9,10,16,18,23],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch41 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,14,18,23,24],[3,7,9,10,16,18,23],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,9,14,17,22,25] [2,4,8,13,19,21,27] [1,5,11,15,18,23,24] [3,6,10,12,16,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch42 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,7,12,15,21,25],[3,7,9,10,16,18,23],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,12,17,19,20,24,25] [1,6,7,8,9,23,27] [2,4,11,13,18,21,26] [3,5,10,14,15,16,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch43 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,10,16,18,23],[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,13,17,19,20,27] [1,5,10,11,16,22,26] [2,4,8,14,18,23,24] [3,6,7,12,15,21,25] (by decide +kernel)
    (branch39 sh nf)
    (branch40 sh nf)
    (branch41 sh nf)
    (branch42 sh nf)

theorem branch44 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,13,18,20,27],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,13,17,22,25,27] [1,4,11,14,19,21,26] [2,6,8,12,15,20,24] [3,7,9,10,16,18,23] (by decide +kernel)
    (branch33 sh nf)
    (branch37 sh nf)
    (branch38 sh nf)
    (branch43 sh nf)

theorem branch45 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,13,14,19,23,27],[2,6,10,12,15,22,25],[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch46 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,17,22,24,25],[2,6,10,12,15,22,25],[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch47 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,15,21,26],[2,6,10,12,15,22,25],[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,5,10,15,16,23,27] [0,6,11,14,17,21,25] [3,4,9,12,18,20,26] [1,7,8,13,19,22,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch48 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,12,15,22,25],[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,13,14,19,23,27] [1,4,10,17,22,24,25] [2,7,9,12,16,18,20] [3,6,8,11,15,21,26] (by decide +kernel)
    (branch45 sh nf)
    (branch46 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch47 sh nf)

theorem branch49 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,11,14,17,20],[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,4,10,15,18,22,27] [0,7,8,12,19,21,24] [1,6,9,14,16,20,26] [3,5,11,13,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch50 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,8,16,24,25,27],[1,4,13,16,19,23,27],[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch51 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,15,19,20,26],[1,4,13,16,19,23,27],[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch52 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,9,13,18,21,23],[1,4,13,16,19,23,27],[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch53 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,11,12,14,17,22],[1,4,13,16,19,23,27],[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch54 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,13,16,19,23,27],[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,16,24,25,27] [1,5,10,15,19,20,26] [2,6,9,13,18,21,23] [3,7,11,12,14,17,22] (by decide +kernel)
    (branch50 sh nf)
    (branch51 sh nf)
    (branch52 sh nf)
    (branch53 sh nf)

theorem branch55 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,8,18,21,24,26],[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,4,10,15,19,23,25] [0,7,9,12,16,20,27] [3,6,8,13,17,21,24] [1,5,11,14,18,22,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch56 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,14,17,22,24],[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,6,10,12,15,22,25] [3,7,9,11,14,17,20] [1,4,13,16,19,23,27] [0,5,8,18,21,24,26] (by decide +kernel)
    (branch48 sh nf)
    (branch49 sh nf)
    (branch54 sh nf)
    (branch55 sh nf)

theorem branch57 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,10,13,16,20,24],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,4,10,15,19,23,26] [3,6,8,12,16,21,25] [2,5,9,13,18,20,27] [0,7,11,14,17,22,24] (by decide +kernel)
    (branch8 sh nf)
    (branch29 sh nf)
    (branch44 sh nf)
    (branch56 sh nf)

theorem branch58 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,11,16,18,23,27],[3,9,12,13,15,18,22],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch59 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,15,19,24,26],[3,9,12,13,15,18,22],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch60 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,9,14,17,21,22],[3,9,12,13,15,18,22],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [5,6,7,9,17,20,25] [0,8,10,12,13,22,23] [2,4,11,14,18,21,26] [1,3,15,16,19,24,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch61 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,8,12,13,20,25],[3,9,12,13,15,18,22],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,14,18,23,27] [2,7,9,12,16,20,24] [1,6,10,15,17,22,25] [3,4,8,13,19,21,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch62 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,9,12,13,15,18,22],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,16,18,23,27] [1,4,10,15,19,24,26] [2,6,9,14,17,21,22] [3,7,8,12,13,20,25] (by decide +kernel)
    (branch58 sh nf)
    (branch59 sh nf)
    (branch60 sh nf)
    (branch61 sh nf)

theorem branch63 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,16,19,22,24],[2,6,10,11,19,20,24],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,14,18,23,27] [2,7,9,12,16,20,24] [1,6,10,15,17,22,25] [3,4,8,13,19,21,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch64 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,11,12,15,17,21],[2,6,10,11,19,20,24],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch65 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,8,9,13,14,18,25],[2,6,10,11,19,20,24],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch66 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,7,20,23,26,27],[2,6,10,11,19,20,24],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch67 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,11,19,20,24],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,4,10,16,19,22,24] [5,6,11,12,15,17,21] [2,8,9,13,14,18,25] [0,3,7,20,23,26,27] (by decide +kernel)
    (branch63 sh nf)
    (branch64 sh nf)
    (branch65 sh nf)
    (branch66 sh nf)

theorem branch68 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,6,16,22,26,27],[0,4,8,17,21,25,26],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch69 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,8,17,21,25,26],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,4,7,10,20,24,25] [1,9,11,15,17,19,23] [5,8,12,13,14,18,21] [0,3,6,16,22,26,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch68 sh nf)

theorem branch70 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,7,14,16,23,27],[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,2,8,15,22,23,27] [0,3,13,16,17,25,26] [4,6,10,12,18,20,21] [5,7,9,11,14,19,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch71 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,13,18,21,24,26],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,9,12,13,15,18,22] [2,6,10,11,19,20,24] [0,4,8,17,21,25,26] [1,5,7,14,16,23,27] (by decide +kernel)
    (branch62 sh nf)
    (branch67 sh nf)
    (branch69 sh nf)
    (branch70 sh nf)

theorem branch72 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,10,14,21,26,27],[1,4,9,11,19,25,27],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,6,11,14,17,20,25] [0,7,8,13,18,23,27] [2,4,9,12,16,21,26] [1,5,10,15,19,22,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch73 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,13,19,23,24],[1,4,9,11,19,25,27],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,13,19,20,26,27] [1,4,5,9,17,24,25] [2,8,11,12,16,21,23] [3,7,10,14,15,18,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch74 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,9,15,17,20,22],[1,4,9,11,19,25,27],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,13,18,19,24,27] [4,6,11,12,15,17,25] [2,7,9,10,16,20,21] [1,3,5,14,22,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

end Tree7
end EMC.General
