import Seven01

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace Tree7

theorem branch150 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,14,19,22,25],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,11,14,17,20,25] [3,5,8,13,19,23,27] [2,7,10,12,16,21,24] [1,4,9,15,18,22,26] (by decide +kernel)
    (branch147 sh nf)
    (branch148 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch149 sh nf)

theorem branch151 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,13,16,21,24],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,9,14,18,22,27] [3,5,10,13,17,20,25] [2,6,8,15,19,23,26] [1,4,11,12,16,21,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch152 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,12,16,20,25],[3,6,8,12,18,23,27],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,14,18,23,27] [2,7,9,12,16,20,24] [1,6,10,15,17,22,25] [3,4,8,13,19,21,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch153 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,14,19,23,26],[3,6,8,12,18,23,27],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,14,18,23,27] [2,7,9,12,16,20,24] [1,6,10,15,17,22,25] [3,4,8,13,19,21,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch154 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,15,18,22,24],[3,6,8,12,18,23,27],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,14,18,23,27] [2,7,9,12,16,20,24] [1,6,10,15,17,22,25] [3,4,8,13,19,21,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch155 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,11,13,17,21,27],[3,6,8,12,18,23,27],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch156 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,18,23,27],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,6,9,12,16,20,25] [2,4,8,14,19,23,26] [0,7,10,15,18,22,24] [1,5,11,13,17,21,27] (by decide +kernel)
    (branch152 sh nf)
    (branch153 sh nf)
    (branch154 sh nf)
    (branch155 sh nf)

theorem branch157 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,11,14,18,19,22],[2,5,9,15,17,20,26],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch158 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,5,15,20,23,25],[2,5,9,15,17,20,26],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch159 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,17,24,27],[2,5,9,15,17,20,26],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,11,15,17,21,24] [2,5,9,12,16,22,27] [3,4,10,13,19,23,25] [0,6,8,14,18,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch160 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,15,17,20,26],[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,11,14,18,19,22] [1,7,10,13,16,21,26] [2,4,5,15,20,23,25] [3,6,8,12,17,24,27] (by decide +kernel)
    (branch157 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch158 sh nf)
    (branch159 sh nf)

theorem branch161 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,11,14,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,4,10,14,19,22,25] [0,7,11,13,16,21,24] [3,6,8,12,18,23,27] [2,5,9,15,17,20,26] (by decide +kernel)
    (branch150 sh nf)
    (branch151 sh nf)
    (branch156 sh nf)
    (branch160 sh nf)

theorem branch162 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,8,14,16,22,27],[0,5,9,15,18,21,26],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch163 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,10,13,15,19,23],[0,5,9,15,18,21,26],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch164 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,9,11,12,17,20,25],[0,5,9,15,18,21,26],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,6,9,13,19,21,26] [1,7,11,12,16,22,24] [0,5,10,14,17,23,27] [3,4,8,15,18,20,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch165 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,1,6,18,21,24,26],[0,5,9,15,18,21,26],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch166 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,9,15,18,21,26],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,4,8,14,16,22,27] [5,7,10,13,15,19,23] [2,9,11,12,17,20,25] [0,1,6,18,21,24,26] (by decide +kernel)
    (branch162 sh nf)
    (branch163 sh nf)
    (branch164 sh nf)
    (branch165 sh nf)

theorem branch167 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,9,14,19,21,25],[1,4,8,12,19,23,27],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch168 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,8,13,16,23,27],[1,4,8,12,19,23,27],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch169 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,10,12,17,22,26],[1,4,8,12,19,23,27],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch170 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,11,15,18,20,24],[1,4,8,12,19,23,27],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch171 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,12,19,23,27],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,6,9,14,19,21,25] [0,4,8,13,16,23,27] [2,5,10,12,17,22,26] [3,7,11,15,18,20,24] (by decide +kernel)
    (branch167 sh nf)
    (branch168 sh nf)
    (branch169 sh nf)
    (branch170 sh nf)

theorem branch172 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,10,13,16,21,26],[2,6,10,13,17,22,25],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,7,12,13,15,18,19] [0,2,10,16,21,26,27] [4,5,9,11,17,22,25] [1,6,8,14,20,23,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch173 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,9,17,19,23,26],[1,9,12,15,17,18,23],[2,6,10,13,17,22,25],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch174 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,7,16,21,24,25],[1,9,12,15,17,18,23],[2,6,10,13,17,22,25],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch175 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,11,13,15,18,22],[1,9,12,15,17,18,23],[2,6,10,13,17,22,25],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch176 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,9,12,15,17,18,23],[2,6,10,13,17,22,25],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,9,17,19,23,26] [1,5,7,16,21,24,25] [2,6,10,12,14,20,27] [3,8,11,13,15,18,22] (by decide +kernel)
    (branch173 sh nf)
    (branch174 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch175 sh nf)

theorem branch177 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,14,20,22,25],[2,6,10,13,17,22,25],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,6,8,12,17,21,26] [0,5,9,13,19,23,27] [2,7,11,14,16,20,25] [1,4,10,15,18,22,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch178 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,6,11,19,24,27],[2,6,10,13,17,22,25],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,4,6,14,18,26,27] [0,2,7,19,23,24,25] [5,8,9,11,17,20,22] [3,10,12,13,15,16,21] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch179 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,13,17,22,25],[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,10,13,16,21,26] [1,9,12,15,17,18,23] [2,4,7,14,20,22,25] [3,5,6,11,19,24,27] (by decide +kernel)
    (branch172 sh nf)
    (branch176 sh nf)
    (branch177 sh nf)
    (branch178 sh nf)

theorem branch180 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,11,15,19,23,27]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,7,11,14,16,20,24] [0,5,9,15,18,21,26] [1,4,8,12,19,23,27] [2,6,10,13,17,22,25] (by decide +kernel)
    (branch161 sh nf)
    (branch166 sh nf)
    (branch171 sh nf)
    (branch179 sh nf)

theorem branch181 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,9,13,22,23,27],[0,7,12,17,19,22,24],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,5,9,10,15,22,24] [1,6,12,14,17,21,23] [2,7,8,13,16,20,26] [0,4,11,18,19,25,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch182 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,16,18,19,25],[0,7,12,17,19,22,24],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [5,9,10,12,14,19,22] [3,7,8,11,16,17,26] [2,4,6,13,21,23,24] [0,1,15,18,20,25,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch183 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,11,12,15,17,21],[2,4,8,15,20,24,26],[0,7,12,17,19,22,24],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,10,18,20,24,25] [1,6,11,13,16,17,19] [2,7,12,14,15,22,27] [3,5,8,9,21,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch184 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,15,20,24,26],[0,7,12,17,19,22,24],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,4,10,16,19,22,24] [5,6,11,12,15,17,21] [2,8,9,13,14,18,25] [0,3,7,20,23,26,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch183 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch185 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,10,18,21,25,27],[3,7,11,12,14,17,21],[0,7,12,17,19,22,24],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch186 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,11,13,20,24,26],[3,7,11,12,14,17,21],[0,7,12,17,19,22,24],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch187 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,11,12,14,17,21],[0,7,12,17,19,22,24],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,18,21,25,27] [1,6,11,13,20,24,26] [2,4,12,15,16,22,23] [3,7,8,9,14,17,19] (by decide +kernel)
    (branch185 sh nf)
    (branch186 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch188 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,12,17,19,22,24],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,9,13,22,23,27] [1,5,10,16,18,19,25] [2,4,8,15,20,24,26] [3,7,11,12,14,17,21] (by decide +kernel)
    (branch181 sh nf)
    (branch182 sh nf)
    (branch184 sh nf)
    (branch187 sh nf)

theorem branch189 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,8,13,20,21,27],[0,4,9,18,22,24,27],[0,5,14,17,21,24,27],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch190 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,5,11,17,24,26],[0,4,9,18,22,24,27],[0,5,14,17,21,24,27],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,15,16,19,20,24] [1,7,13,14,22,23,25] [2,4,11,12,18,21,27] [3,5,6,8,10,17,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch191 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,9,18,22,24,27],[0,5,14,17,21,24,27],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,12,15,18,23,25] [1,6,8,13,20,21,27] [2,9,10,14,16,19,22] [3,4,5,11,17,24,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch189 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch190 sh nf)

theorem branch192 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,11,12,15,17,21],[1,7,11,14,17,21,26],[0,5,14,17,21,24,27],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch193 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,8,9,13,14,18,25],[1,7,11,14,17,21,26],[0,5,14,17,21,24,27],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch194 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,11,14,17,21,26],[0,5,14,17,21,24,27],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,4,10,16,19,22,24] [5,6,11,12,15,17,21] [2,8,9,13,14,18,25] [0,3,7,20,23,26,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch192 sh nf)
    (branch193 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch195 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,12,16,20,25],[0,5,14,17,21,24,27],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,9,13,22,23,27] [1,5,10,16,18,19,25] [2,4,8,15,20,24,26] [3,7,11,12,14,17,21] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch196 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,13,15,19,23],[0,5,14,17,21,24,27],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,13,15,18,22,24] [1,8,12,14,16,19,25] [2,6,9,11,17,23,26] [3,4,5,10,20,21,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch197 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,14,17,21,24,27],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,9,18,22,24,27] [1,7,11,14,17,21,26] [2,6,10,12,16,20,25] [3,5,8,13,15,19,23] (by decide +kernel)
    (branch191 sh nf)
    (branch194 sh nf)
    (branch195 sh nf)
    (branch196 sh nf)

theorem branch198 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,9,13,23,24,26],[0,5,13,17,22,25,27],[1,7,10,13,16,23,26],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch199 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,3,6,17,21,25,27],[0,5,13,17,22,25,27],[1,7,10,13,16,23,26],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch200 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,13,17,22,25,27],[1,7,10,13,16,23,26],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,9,13,23,24,26] [1,8,11,15,16,18,22] [4,7,10,12,14,19,20] [2,3,6,17,21,25,27] (by decide +kernel)
    (branch198 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch199 sh nf)

theorem branch201 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,14,19,21,26],[1,7,10,13,16,23,26],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,12,18,20,23,27] [1,4,9,14,17,21,25] [2,6,8,11,13,24,26] [3,5,7,15,16,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch202 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,12,15,20,24],[1,7,10,13,16,23,26],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,12,18,19,22,27] [1,5,10,11,13,23,24] [2,4,7,15,21,25,26] [3,6,8,14,16,17,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch203 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,12,16,21,23,27],[3,7,9,10,16,18,23],[1,7,10,13,16,23,26],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,11,15,17,21,24] [2,5,9,12,16,22,27] [3,4,10,13,19,23,25] [0,6,8,14,18,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch204 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,17,18,20,25],[3,7,9,10,16,18,23],[1,7,10,13,16,23,26],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch205 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,10,11,13,14,22],[3,7,9,10,16,18,23],[1,7,10,13,16,23,26],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch206 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,10,16,18,23],[1,7,10,13,16,23,26],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,12,16,21,23,27] [1,5,8,17,18,20,25] [2,4,7,15,19,24,26] [3,6,10,11,13,14,22] (by decide +kernel)
    (branch203 sh nf)
    (branch204 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch205 sh nf)

theorem branch207 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,10,13,16,23,26],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,13,17,22,25,27] [1,4,11,14,19,21,26] [2,6,8,12,15,20,24] [3,7,9,10,16,18,23] (by decide +kernel)
    (branch200 sh nf)
    (branch201 sh nf)
    (branch202 sh nf)
    (branch206 sh nf)

theorem branch208 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,13,20,22,25,27],[2,4,9,12,19,20,25],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,13,15,19,23,27] [1,4,6,17,21,22,25] [2,7,10,14,16,18,24] [3,8,9,11,12,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch209 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,16,17,19,26],[2,4,9,12,19,20,25],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,13,17,20,23,26] [1,6,8,11,19,21,24] [2,4,5,14,18,22,25] [3,7,10,12,15,16,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch210 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,12,14,21,23],[2,4,9,12,19,20,25],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,12,18,20,23,27] [1,4,9,14,17,21,25] [2,6,8,11,13,24,26] [3,5,7,15,16,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch211 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,11,15,18,24],[2,4,9,12,19,20,25],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,12,18,20,23,27] [1,4,9,14,17,21,25] [2,6,8,11,13,24,26] [3,5,7,15,16,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch212 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,12,19,20,25],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,13,20,22,25,27] [1,5,8,16,17,19,26] [2,6,10,12,14,21,23] [3,7,9,11,15,18,24] (by decide +kernel)
    (branch208 sh nf)
    (branch209 sh nf)
    (branch210 sh nf)
    (branch211 sh nf)

theorem branch213 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,11,15,21,22,25],[3,6,8,11,15,18,22],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch214 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,12,14,18,20,24],[3,6,8,11,15,18,22],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,16,18,19,20,25] [1,5,10,14,21,24,27] [2,8,9,11,13,17,26] [3,4,7,12,15,22,23] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch215 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,13,17,23,26],[3,6,8,11,15,18,22],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,16,18,19,20,25] [1,5,10,14,21,24,27] [2,8,9,11,13,17,26] [3,4,7,12,15,22,23] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch216 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,6,10,16,19,27],[3,6,8,11,15,18,22],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,17,18,23,25,27] [1,4,13,16,19,21,24] [2,9,11,14,15,20,22] [3,5,6,8,10,12,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch217 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,15,18,22],[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,11,15,21,22,25] [1,7,12,14,18,20,24] [2,5,8,13,17,23,26] [3,4,6,10,16,19,27] (by decide +kernel)
    (branch213 sh nf)
    (branch214 sh nf)
    (branch215 sh nf)
    (branch216 sh nf)

theorem branch218 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,16,20,25,26],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,14,17,21,24,27] [1,7,10,13,16,23,26] [2,4,9,12,19,20,25] [3,6,8,11,15,18,22] (by decide +kernel)
    (branch197 sh nf)
    (branch207 sh nf)
    (branch212 sh nf)
    (branch217 sh nf)

theorem branch219 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,9,12,14,17,22],[0,5,12,17,24,25,27],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,14,16,21,24,26] [1,6,9,17,19,22,27] [2,4,8,12,18,23,25] [3,7,10,11,13,15,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch220 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,13,15,20,21,25],[0,5,12,17,24,25,27],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,7,8,10,12,21,24] [5,6,11,14,15,17,19] [0,4,13,16,20,22,27] [1,3,9,18,23,25,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch221 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,16,19,23,27],[0,5,12,17,24,25,27],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,12,13,18,20,21,22] [1,5,8,15,17,23,24] [2,4,10,11,14,16,25] [3,6,7,9,19,26,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch222 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,12,17,24,25,27],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,3,7,11,18,24,26] [5,6,9,12,14,17,22] [0,8,13,15,20,21,25] [1,4,10,16,19,23,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch219 sh nf)
    (branch220 sh nf)
    (branch221 sh nf)

theorem branch223 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,3,6,17,21,25,27],[0,6,12,18,22,25,27],[1,8,10,15,18,22,26],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch224 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,12,18,22,25,27],[1,8,10,15,18,22,26],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,9,13,23,24,26] [1,8,11,15,16,18,22] [4,7,10,12,14,19,20] [2,3,6,17,21,25,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch223 sh nf)

end Tree7
end EMC.General
