import Seven00

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace Tree7

theorem branch75 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,11,12,16,18,25],[1,4,9,11,19,25,27],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,13,14,24,25,26] [1,5,12,15,17,21,22] [2,4,7,10,19,23,27] [3,8,9,11,16,18,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch76 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,11,19,25,27],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,21,26,27] [1,4,8,13,19,23,24] [2,7,9,15,17,20,22] [3,6,11,12,16,18,25] (by decide +kernel)
    (branch72 sh nf)
    (branch73 sh nf)
    (branch74 sh nf)
    (branch75 sh nf)

theorem branch77 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,13,17,22,25,27],[2,6,12,14,16,17,22],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,12,13,18,23,24] [1,4,10,16,17,26,27] [2,5,7,11,20,22,25] [3,6,9,14,15,19,21] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch78 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,14,19,21,26],[2,6,12,14,16,17,22],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,12,18,20,23,27] [1,4,9,14,17,21,25] [2,6,8,11,13,24,26] [3,5,7,15,16,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch79 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,12,15,20,24],[2,6,12,14,16,17,22],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,16,18,19,20,25] [1,5,10,14,21,24,27] [2,8,9,11,13,17,26] [3,4,7,12,15,22,23] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch80 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,10,17,21,23,26],[3,7,9,10,16,18,23],[2,6,12,14,16,17,22],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch81 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,12,16,18,24,25],[3,7,9,10,16,18,23],[2,6,12,14,16,17,22],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch82 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,10,16,18,23],[2,6,12,14,16,17,22],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,10,17,21,23,26] [1,4,12,16,18,24,25] [2,5,7,14,15,20,27] [3,6,8,11,13,19,22] (by decide +kernel)
    (branch80 sh nf)
    (branch81 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch83 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,12,14,16,17,22],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,13,17,22,25,27] [1,4,11,14,19,21,26] [2,6,8,12,15,20,24] [3,7,9,10,16,18,23] (by decide +kernel)
    (branch77 sh nf)
    (branch78 sh nf)
    (branch79 sh nf)
    (branch82 sh nf)

theorem branch84 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,13,15,19,25,27],[3,7,8,10,15,20,23],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,9,15,23,24,26] [1,4,10,18,19,25,27] [2,5,12,13,16,20,22] [3,7,8,11,14,17,21] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch85 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,12,16,23,26],[3,7,8,10,15,20,23],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,12,17,19,20,24,25] [1,6,7,8,9,23,27] [2,4,11,13,18,21,26] [3,5,10,14,15,16,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch86 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,17,21,22,24],[3,7,8,10,15,20,23],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,13,19,23,24,27] [1,4,12,16,17,22,25] [2,5,10,11,15,21,26] [3,7,8,9,14,18,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch87 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,11,14,18,20],[3,7,8,10,15,20,23],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,16,18,19,20,25] [1,5,10,14,21,24,27] [2,8,9,11,13,17,26] [3,4,7,12,15,22,23] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch88 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,8,10,15,20,23],[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,13,15,19,25,27] [1,5,10,12,16,23,26] [2,4,7,17,21,22,24] [3,6,9,11,14,18,20] (by decide +kernel)
    (branch84 sh nf)
    (branch85 sh nf)
    (branch86 sh nf)
    (branch87 sh nf)

theorem branch89 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,12,17,21,27],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,13,18,21,24,26] [1,4,9,11,19,25,27] [2,6,12,14,16,17,22] [3,7,8,10,15,20,23] (by decide +kernel)
    (branch71 sh nf)
    (branch76 sh nf)
    (branch83 sh nf)
    (branch88 sh nf)

theorem branch90 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,14,18,20,24],[4,9,12,13,16,20,22],[0,4,8,18,22,25,27],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch91 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,16,23,27],[4,9,12,13,16,20,22],[0,4,8,18,22,25,27],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch92 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,10,15,19,22,26],[4,9,12,13,16,20,22],[0,4,8,18,22,25,27],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch93 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,9,13,17,21,25],[4,9,12,13,16,20,22],[0,4,8,18,22,25,27],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch94 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,9,12,13,16,20,22],[0,4,8,18,22,25,27],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,4,11,14,18,20,24] [3,6,8,12,16,23,27] [0,5,10,15,19,22,26] [2,7,9,13,17,21,25] (by decide +kernel)
    (branch90 sh nf)
    (branch91 sh nf)
    (branch92 sh nf)
    (branch93 sh nf)

theorem branch95 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,3,7,11,18,25,27],[0,4,8,18,22,25,27],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch96 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,1,10,15,21,24,26],[0,4,8,18,22,25,27],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,9,14,19,21,25] [2,6,11,15,17,22,24] [3,4,8,13,16,20,26] [0,5,10,12,18,23,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch97 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,8,14,17,19,23],[0,4,8,18,22,25,27],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,7,9,13,18,20,24] [0,6,8,15,19,22,27] [3,5,10,12,16,23,26] [1,4,11,14,17,21,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch98 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,8,18,22,25,27],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [4,9,12,13,16,20,22] [2,3,7,11,18,25,27] [0,1,10,15,21,24,26] [5,6,8,14,17,19,23] (by decide +kernel)
    (branch94 sh nf)
    (branch95 sh nf)
    (branch96 sh nf)
    (branch97 sh nf)

theorem branch99 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,15,16,20,22,23],[1,6,7,14,17,21,23],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch100 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,7,14,17,21,23],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,7,9,12,17,18,26] [4,6,10,13,14,19,24] [1,3,8,11,21,25,27] [0,5,15,16,20,22,23] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch99 sh nf)

theorem branch101 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,12,16,21,25],[0,5,14,18,20,24,25],[2,9,11,12,15,20,24],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch102 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,10,15,19,23,26],[0,5,14,18,20,24,25],[2,9,11,12,15,20,24],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch103 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,14,18,20,24,25],[2,9,11,12,15,20,24],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,4,8,13,18,22,27] [3,7,9,12,16,21,25] [0,6,10,15,19,23,26] [1,5,11,14,17,20,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch101 sh nf)
    (branch102 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch104 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,10,13,16,21,22],[2,9,11,12,15,20,24],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,13,17,23,25,26] [1,6,9,10,18,22,24] [2,5,8,12,19,20,27] [3,4,11,14,15,16,21] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch105 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,12,17,19,27],[2,9,11,12,15,20,24],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,12,18,20,23,27] [1,4,9,14,17,21,25] [2,6,8,11,13,24,26] [3,5,7,15,16,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch106 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,9,11,15,23,26],[2,9,11,12,15,20,24],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,3,6,17,21,24,27] [2,5,10,14,15,19,23] [0,9,11,12,20,25,26] [4,7,8,13,16,18,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch107 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,9,11,12,15,20,24],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,14,18,20,24,25] [1,7,10,13,16,21,22] [2,6,8,12,17,19,27] [3,4,9,11,15,23,26] (by decide +kernel)
    (branch103 sh nf)
    (branch104 sh nf)
    (branch105 sh nf)
    (branch106 sh nf)

theorem branch108 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,14,15,20,24,25],[3,5,10,13,16,19,26],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,2,8,15,22,23,27] [0,3,13,16,17,25,26] [4,6,10,12,18,20,21] [5,7,9,11,14,19,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch109 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,10,17,26,27],[3,5,10,13,16,19,26],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,17,22,26,27] [1,4,11,16,20,21,23] [2,5,9,12,14,15,25] [3,7,8,13,18,19,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch110 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,11,13,16,19,22],[3,5,10,13,16,19,26],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,12,18,20,23,27] [1,4,9,14,17,21,25] [2,6,8,11,13,24,26] [3,5,7,15,16,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch111 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,9,12,18,21,23],[3,5,10,13,16,19,26],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,14,16,23,24,27] [1,9,11,13,15,19,21] [2,5,8,12,17,18,25] [3,4,7,10,20,22,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch112 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,10,13,16,19,26],[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,14,15,20,24,25] [1,4,8,10,17,26,27] [2,7,11,13,16,19,22] [3,5,9,12,18,21,23] (by decide +kernel)
    (branch108 sh nf)
    (branch109 sh nf)
    (branch110 sh nf)
    (branch111 sh nf)

theorem branch113 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,14,18,23,26],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,18,22,25,27] [1,6,7,14,17,21,23] [2,9,11,12,15,20,24] [3,5,10,13,16,19,26] (by decide +kernel)
    (branch98 sh nf)
    (branch100 sh nf)
    (branch107 sh nf)
    (branch112 sh nf)

theorem branch114 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,4,20,22,24,27],[1,4,9,15,18,23,25],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,8,15,16,23,24] [3,6,9,12,17,21,27] [2,5,10,14,19,20,25] [1,4,11,13,18,22,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch115 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,9,15,17,18,26],[1,4,9,15,18,23,25],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,4,8,15,19,22,24] [0,5,10,14,18,21,25] [1,7,11,13,16,20,26] [3,6,9,12,17,23,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch116 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,8,10,12,14,19,25],[1,4,9,15,18,23,25],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,7,10,12,16,21,26] [2,5,11,13,18,20,25] [0,4,9,15,17,22,27] [1,6,8,14,19,23,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch117 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,11,13,16,21,23],[1,4,9,15,18,23,25],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,8,15,16,23,24] [3,6,9,12,17,21,27] [2,5,10,14,19,20,25] [1,4,11,13,18,22,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch118 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,15,18,23,25],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,2,4,20,22,24,27] [1,6,9,15,17,18,26] [5,8,10,12,14,19,25] [3,7,11,13,16,21,23] (by decide +kernel)
    (branch114 sh nf)
    (branch115 sh nf)
    (branch116 sh nf)
    (branch117 sh nf)

theorem branch119 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,11,12,15,20,22],[0,5,8,14,19,22,27],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch120 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,14,16,24,27],[0,5,8,14,19,22,27],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch121 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,13,18,19,23],[0,5,8,14,19,22,27],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch122 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,10,17,21,25,26],[0,5,8,14,19,22,27],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch123 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,8,14,19,22,27],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [5,6,11,12,15,20,22] [1,4,8,14,16,24,27] [3,7,9,13,18,19,23] [0,2,10,17,21,25,26] (by decide +kernel)
    (branch119 sh nf)
    (branch120 sh nf)
    (branch121 sh nf)
    (branch122 sh nf)

theorem branch124 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,10,16,20,23,27],[0,4,13,16,20,24,27],[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,10,12,16,21,27] [2,6,8,14,19,23,25] [3,4,9,15,18,22,24] [1,5,11,13,17,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch125 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,14,22,25,26],[0,4,13,16,20,24,27],[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,8,15,16,23,24] [3,6,9,12,17,21,27] [2,5,10,14,19,20,25] [1,4,11,13,18,22,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch126 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,13,15,18,24],[0,4,13,16,20,24,27],[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch127 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,9,11,17,19,21],[0,4,13,16,20,24,27],[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch128 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,13,16,20,24,27],[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,3,10,16,20,23,27] [2,4,7,14,22,25,26] [0,8,12,13,15,18,24] [5,6,9,11,17,19,21] (by decide +kernel)
    (branch124 sh nf)
    (branch125 sh nf)
    (branch126 sh nf)
    (branch127 sh nf)

theorem branch129 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,15,17,21,26],[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,5,12,14,15,16,26] [2,3,7,18,22,24,27] [0,4,9,17,21,23,25] [6,8,10,11,13,19,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch130 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,8,11,12,20,22],[2,6,7,11,19,23,25],[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch131 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,7,11,19,23,25],[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [5,7,8,11,12,20,22] [0,2,14,17,19,24,26] [3,6,10,13,16,18,21] [1,4,9,15,23,25,27] (by decide +kernel)
    (branch130 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch132 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,15,18,21,26],[3,8,10,12,14,18,22],[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch133 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,13,17,20,24],[3,8,10,12,14,18,22],[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch134 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,10,12,14,18,22],[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,5,8,15,18,21,26] [1,6,9,12,16,23,27] [0,7,10,13,17,20,24] [2,4,11,14,19,22,25] (by decide +kernel)
    (branch132 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch133 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch135 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,11,13,16,20,24],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,13,16,20,24,27] [1,5,9,15,17,21,26] [2,6,7,11,19,23,25] [3,8,10,12,14,18,22] (by decide +kernel)
    (branch128 sh nf)
    (branch129 sh nf)
    (branch131 sh nf)
    (branch134 sh nf)

theorem branch136 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,10,15,18,25,27],[2,6,10,12,17,21,26],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,2,11,14,21,24,27] [4,7,10,12,13,19,23] [5,6,9,15,16,18,25] [0,3,8,17,20,22,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch137 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,6,19,20,25,27],[1,3,11,16,22,24,26],[2,6,10,12,17,21,26],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch138 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,13,21,22,26],[1,3,11,16,22,24,26],[2,6,10,12,17,21,26],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch139 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,9,10,14,15,17,24],[1,3,11,16,22,24,26],[2,6,10,12,17,21,26],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch140 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,11,16,22,24,26],[2,6,10,12,17,21,26],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,6,19,20,25,27] [1,5,8,13,21,22,26] [2,9,10,14,15,17,24] [3,7,11,12,16,18,23] (by decide +kernel)
    (branch137 sh nf)
    (branch138 sh nf)
    (branch139 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch141 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,7,11,16,23,26],[5,6,9,12,14,19,23],[2,6,10,12,17,21,26],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch142 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,9,12,14,19,23],[2,6,10,12,17,21,26],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,10,12,17,18,19] [1,4,13,15,20,24,27] [2,5,8,14,21,22,25] [3,6,7,11,16,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch141 sh nf)

theorem branch143 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,8,13,17,20,21],[2,6,10,12,17,21,26],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,3,11,18,23,25,26] [4,6,7,13,16,19,22] [2,5,8,12,21,24,27] [0,9,10,14,15,17,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch144 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,12,17,21,26],[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,10,15,18,25,27] [1,3,11,16,22,24,26] [5,6,9,12,14,19,23] [2,7,8,13,17,20,21] (by decide +kernel)
    (branch136 sh nf)
    (branch140 sh nf)
    (branch142 sh nf)
    (branch143 sh nf)

theorem branch145 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,11,15,19,22,25],[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,4,9,15,18,23,25] [0,5,8,14,19,22,27] [3,7,11,13,16,20,24] [2,6,10,12,17,21,26] (by decide +kernel)
    (branch118 sh nf)
    (branch123 sh nf)
    (branch135 sh nf)
    (branch144 sh nf)

theorem branch146 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,9,14,18,22,26]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,7,10,13,16,20,24] [3,5,8,12,17,21,27] [1,4,9,14,18,23,26] [0,6,11,15,19,22,25] (by decide +kernel)
    (branch57 sh nf)
    (branch89 sh nf)
    (branch113 sh nf)
    (branch145 sh nf)

theorem branch147 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,11,14,17,20,25],[1,4,10,14,19,22,25],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch148 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,13,19,23,27],[1,4,10,14,19,22,25],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch149 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,15,18,22,26],[1,4,10,14,19,22,25],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

end Tree7
end EMC.General
