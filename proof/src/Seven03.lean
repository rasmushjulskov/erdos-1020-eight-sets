import Seven02

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace Tree7

theorem branch225 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,14,19,24,26],[1,8,10,15,18,22,26],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,12,18,20,23,27] [1,4,9,14,17,21,25] [2,6,8,11,13,24,26] [3,5,7,15,16,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch226 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,7,13,16,20,21],[1,8,10,15,18,22,26],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,13,17,20,23,26] [1,6,8,11,19,21,24] [2,4,5,14,18,22,25] [3,7,10,12,15,16,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch227 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,11,16,22,25,27],[3,8,9,11,15,17,23],[1,8,10,15,18,22,26],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch228 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,7,10,17,24,26],[3,8,9,11,15,17,23],[1,8,10,15,18,22,26],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,15,16,19,20,24] [1,7,13,14,22,23,25] [2,4,11,12,18,21,27] [3,5,6,8,10,17,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch229 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,9,13,15,19,20],[3,8,9,11,15,17,23],[1,8,10,15,18,22,26],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch230 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,9,11,15,17,23],[1,8,10,15,18,22,26],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,11,16,22,25,27] [3,4,7,10,17,24,26] [2,6,9,13,15,19,20] [1,5,12,14,18,21,23] (by decide +kernel)
    (branch227 sh nf)
    (branch228 sh nf)
    (branch229 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch231 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,10,15,18,22,26],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,12,18,22,25,27] [1,4,10,14,19,24,26] [2,5,7,13,16,20,21] [3,8,9,11,15,17,23] (by decide +kernel)
    (branch224 sh nf)
    (branch225 sh nf)
    (branch226 sh nf)
    (branch230 sh nf)

theorem branch232 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,15,17,21,23,25],[2,4,6,13,19,21,23],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,10,17,21,26,27] [1,9,13,16,22,23,25] [2,4,7,14,15,19,24] [3,5,6,11,12,18,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch233 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,12,16,19,22,27],[2,4,6,13,19,21,23],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,9,21,24,26,27] [1,8,11,15,19,22,23] [2,4,6,10,14,16,25] [3,7,12,13,17,18,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch234 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,9,11,13,18,24],[2,4,6,13,19,21,23],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,10,17,21,26,27] [1,9,13,16,22,23,25] [2,4,7,14,15,19,24] [3,5,6,11,12,18,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch235 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,5,10,14,20,26],[2,4,6,13,19,21,23],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,10,17,21,26,27] [1,9,13,16,22,23,25] [2,4,7,14,15,19,24] [3,5,6,11,12,18,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch236 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,6,13,19,21,23],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,15,17,21,23,25] [1,6,12,16,19,22,27] [2,7,9,11,13,18,24] [3,4,5,10,14,20,26] (by decide +kernel)
    (branch232 sh nf)
    (branch233 sh nf)
    (branch234 sh nf)
    (branch235 sh nf)

theorem branch237 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,14,17,21,23,27],[3,7,9,11,14,16,20],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,15,16,19,20,24] [1,7,13,14,22,23,25] [2,4,11,12,18,21,27] [3,5,6,8,10,17,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch238 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,13,15,19,20,24],[3,7,9,11,14,16,20],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,14,18,23,27] [2,7,9,12,16,20,24] [1,6,10,15,17,22,25] [3,4,8,13,19,21,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch239 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,6,9,11,18,25],[3,7,9,11,14,16,20],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch240 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,11,14,16,20],[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,14,17,21,23,27] [1,8,13,15,19,20,24] [2,4,7,12,16,22,26] [3,5,6,9,11,18,25] (by decide +kernel)
    (branch237 sh nf)
    (branch238 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch239 sh nf)

theorem branch241 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,13,15,23,27],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,12,17,24,25,27] [1,8,10,15,18,22,26] [2,4,6,13,19,21,23] [3,7,9,11,14,16,20] (by decide +kernel)
    (branch222 sh nf)
    (branch231 sh nf)
    (branch236 sh nf)
    (branch240 sh nf)

theorem branch242 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,14,15,20,22,27],[3,4,8,11,14,18,21],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,12,16,18,19,22] [1,7,11,13,20,25,27] [2,4,10,15,21,23,26] [3,5,6,9,14,17,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch243 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,13,17,18,21,25],[3,4,8,11,14,18,21],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,14,18,20,23,27] [1,9,11,13,17,21,26] [2,6,10,12,16,24,25] [3,4,5,8,15,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch244 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,12,19,24,26],[3,4,8,11,14,18,21],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,5,6,10,12,18,22] [2,4,8,13,15,17,24] [1,9,11,16,20,23,26] [0,7,14,19,21,25,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch245 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,5,6,8,11,13],[3,4,6,8,11,16,23],[3,4,8,11,14,18,21],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,4,5,6,7,8,9] [0,10,12,13,16,22,25] [1,14,18,20,23,26,27] [2,11,15,17,19,21,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch246 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,6,8,11,16,23],[3,4,8,11,14,18,21],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,16,18,21,25,26] [1,10,15,17,19,23,27] [2,9,12,14,20,22,24] [3,4,5,6,8,11,13] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch245 sh nf)

theorem branch247 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,8,11,14,18,21],[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,14,15,20,22,27] [1,7,13,17,18,21,25] [2,5,9,12,19,24,26] [3,4,6,8,11,16,23] (by decide +kernel)
    (branch242 sh nf)
    (branch243 sh nf)
    (branch244 sh nf)
    (branch246 sh nf)

theorem branch248 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,12,17,20,24]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,12,17,19,22,24] [1,6,10,16,20,25,26] [2,5,9,13,15,23,27] [3,4,8,11,14,18,21] (by decide +kernel)
    (branch188 sh nf)
    (branch218 sh nf)
    (branch241 sh nf)
    (branch247 sh nf)

theorem branch249 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,10,15,18,25,27],[0,6,11,13,19,23,25],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,10,12,16,21,27] [2,6,8,14,19,23,25] [3,4,9,15,18,22,24] [1,5,11,13,17,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch250 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,10,14,17,19,22],[1,3,11,16,22,24,26],[0,6,11,13,19,23,25],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch251 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,12,15,16,20,24],[1,3,11,16,22,24,26],[0,6,11,13,19,23,25],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch252 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,7,13,18,23,26],[1,3,11,16,22,24,26],[0,6,11,13,19,23,25],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,11,15,17,21,24] [2,5,9,12,16,22,27] [3,4,10,13,19,23,25] [0,6,8,14,18,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch253 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,8,11,21,25,27],[1,3,11,16,22,24,26],[0,6,11,13,19,23,25],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,10,12,16,21,27] [2,6,8,14,19,23,25] [3,4,9,15,18,22,24] [1,5,11,13,17,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch254 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,11,16,22,24,26],[0,6,11,13,19,23,25],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,10,14,17,19,22] [1,5,12,15,16,20,24] [2,6,7,13,18,23,26] [3,4,8,11,21,25,27] (by decide +kernel)
    (branch250 sh nf)
    (branch251 sh nf)
    (branch252 sh nf)
    (branch253 sh nf)

theorem branch255 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,13,16,20,26],[5,6,9,12,14,19,23],[0,6,11,13,19,23,25],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch256 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,11,15,18,23,25],[5,6,9,12,14,19,23],[0,6,11,13,19,23,25],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch257 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,9,12,14,19,23],[0,6,11,13,19,23,25],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,10,13,16,20,26] [2,4,11,15,18,23,25] [1,6,9,12,17,21,27] [3,5,8,14,19,22,24] (by decide +kernel)
    (branch255 sh nf)
    (branch256 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch258 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,8,13,17,20,21],[0,6,11,13,19,23,25],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,3,13,16,23,24,27] [2,4,8,17,19,20,26] [5,7,10,11,14,15,21] [1,6,9,12,18,22,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch259 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,11,13,19,23,25],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,10,15,18,25,27] [1,3,11,16,22,24,26] [5,6,9,12,14,19,23] [2,7,8,13,17,20,21] (by decide +kernel)
    (branch249 sh nf)
    (branch254 sh nf)
    (branch257 sh nf)
    (branch258 sh nf)

theorem branch260 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,10,15,17,23,26],[0,6,9,15,21,25,26],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch261 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,5,7,12,16,24,25],[0,6,9,15,21,25,26],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,14,18,23,27] [2,7,9,12,16,20,24] [1,6,10,15,17,22,25] [3,4,8,13,19,21,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch262 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,13,18,20,21,27],[0,6,9,15,21,25,26],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch263 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[6,8,9,11,14,19,22],[0,6,9,15,21,25,26],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch264 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,9,15,21,25,26],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,3,10,15,17,23,26] [4,5,7,12,16,24,25] [0,2,13,18,20,21,27] [6,8,9,11,14,19,22] (by decide +kernel)
    (branch260 sh nf)
    (branch261 sh nf)
    (branch262 sh nf)
    (branch263 sh nf)

theorem branch265 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,14,16,20,24],[1,7,10,13,17,20,23],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch266 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,9,12,17,21,26],[1,7,10,13,17,20,23],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch267 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,10,13,17,20,23],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,5,8,13,18,23,25] [1,4,11,14,16,20,24] [2,7,9,12,17,21,26] [0,6,10,15,19,22,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch265 sh nf)
    (branch266 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch268 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,12,18,24,27],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,6,10,11,19,21,24] [0,3,13,14,22,26,27] [4,8,9,12,15,20,23] [2,5,7,16,17,18,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch269 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,15,19,23,25],[3,4,11,14,16,19,22],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch270 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,12,16,21,24],[3,4,11,14,16,19,22],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch271 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,14,18,22,27],[3,4,11,14,16,19,22],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch272 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,13,17,20,26],[3,4,11,14,16,19,22],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch273 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,11,14,16,19,22],[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,4,8,15,19,23,25] [3,6,9,12,16,21,24] [0,7,11,14,18,22,27] [1,5,10,13,17,20,26] (by decide +kernel)
    (branch269 sh nf)
    (branch270 sh nf)
    (branch271 sh nf)
    (branch272 sh nf)

theorem branch274 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,16,20,21,26],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,9,15,21,25,26] [1,7,10,13,17,20,23] [2,5,8,12,18,24,27] [3,4,11,14,16,19,22] (by decide +kernel)
    (branch264 sh nf)
    (branch267 sh nf)
    (branch268 sh nf)
    (branch273 sh nf)

theorem branch275 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,13,16,20,22,24],[2,3,11,15,18,19,23],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch276 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,12,14,19,26],[2,3,11,15,18,19,23],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,14,18,23,27] [2,7,9,12,16,20,24] [1,6,10,15,17,22,25] [3,4,8,13,19,21,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch277 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,3,11,15,18,19,23],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,13,16,20,22,24] [1,4,11,15,18,23,27] [2,6,8,10,17,21,25] [3,7,9,12,14,19,26] (by decide +kernel)
    (branch275 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch276 sh nf)

theorem branch278 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,11,16,22,24,26],[0,6,10,14,22,25,27],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,10,14,18,23,27] [2,4,8,15,17,21,26] [1,6,11,13,16,22,25] [3,5,9,12,19,20,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch279 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,9,12,14,19,23],[0,6,10,14,22,25,27],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch280 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,8,13,17,20,21],[0,6,10,14,22,25,27],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,11,15,17,21,24] [2,5,9,12,16,22,27] [3,4,10,13,19,23,25] [0,6,8,14,18,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch281 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,10,14,22,25,27],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,10,15,18,25,27] [1,3,11,16,22,24,26] [5,6,9,12,14,19,23] [2,7,8,13,17,20,21] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch278 sh nf)
    (branch279 sh nf)
    (branch280 sh nf)

theorem branch282 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,12,17,18,23,25],[4,7,9,12,16,17,21],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch283 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,13,15,21,22,24],[4,7,9,12,16,17,21],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch284 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,9,10,14,20,26],[4,7,9,12,16,17,21],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,11,15,17,21,24] [2,5,9,12,16,22,27] [3,4,10,13,19,23,25] [0,6,8,14,18,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch285 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,11,16,19,27],[4,7,9,12,16,17,21],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,11,15,17,21,24] [2,5,9,12,16,22,27] [3,4,10,13,19,23,25] [0,6,8,14,18,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch286 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,9,12,16,17,21],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,12,17,18,23,25] [1,4,13,15,21,22,24] [2,7,9,10,14,20,26] [3,5,8,11,16,19,27] (by decide +kernel)
    (branch282 sh nf)
    (branch283 sh nf)
    (branch284 sh nf)
    (branch285 sh nf)

theorem branch287 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,11,12,15,18,20],[1,5,8,13,20,24,26],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch288 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,8,14,16,19,26],[1,5,8,13,20,24,26],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,11,15,17,21,24] [2,5,9,12,16,22,27] [3,4,10,13,19,23,25] [0,6,8,14,18,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch289 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,13,17,22,24,27],[1,5,8,13,20,24,26],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch290 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,10,21,23,25],[1,5,8,13,20,24,26],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,9,14,17,22,25] [2,4,8,13,19,21,27] [1,5,11,15,18,23,24] [3,6,10,12,16,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch291 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,13,20,24,26],[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [5,6,11,12,15,18,20] [1,7,8,14,16,19,26] [0,3,13,17,22,24,27] [2,4,9,10,21,23,25] (by decide +kernel)
    (branch287 sh nf)
    (branch288 sh nf)
    (branch289 sh nf)
    (branch290 sh nf)

theorem branch292 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,7,14,18,24,27],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,3,11,15,18,19,23] [0,6,10,14,22,25,27] [4,7,9,12,16,17,21] [1,5,8,13,20,24,26] (by decide +kernel)
    (branch277 sh nf)
    (branch281 sh nf)
    (branch286 sh nf)
    (branch291 sh nf)

theorem branch293 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,12,16,18,24,25],[2,4,9,15,19,22,25],[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch294 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,11,17,23,26],[2,4,9,15,19,22,25],[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch295 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,15,19,22,25],[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,10,15,20,22,27] [1,4,12,16,18,24,25] [2,6,8,11,17,23,26] [3,5,9,13,14,19,21] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch293 sh nf)
    (branch294 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch296 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,14,17,21,24],[1,6,10,14,17,20,24],[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch297 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,14,17,20,24],[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,6,8,12,19,23,25] [0,7,10,14,17,21,24] [2,4,11,15,18,22,27] [3,5,9,13,16,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch296 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch298 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,14,17,21,24,27],[3,5,8,12,18,21,26],[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,11,15,17,21,24] [2,5,9,12,16,22,27] [3,4,10,13,19,23,25] [0,6,8,14,18,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch299 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,10,13,16,23,26],[3,5,8,12,18,21,26],[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

end Tree7
end EMC.General
