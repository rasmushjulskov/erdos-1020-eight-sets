import Seven03

namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace Tree7

theorem branch300 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,15,18,22],[3,5,8,12,18,21,26],[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch301 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,12,18,21,26],[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,14,17,21,24,27] [1,7,10,13,16,23,26] [2,4,9,12,19,20,25] [3,6,8,11,15,18,22] (by decide +kernel)
    (branch298 sh nf)
    (branch299 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch300 sh nf)

theorem branch302 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,13,16,20,24],[0,7,11,13,16,23,27],[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch303 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,13,16,23,27],[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,5,8,14,17,23,25] [2,4,11,15,18,21,27] [1,6,9,12,19,22,26] [0,7,10,13,16,20,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch302 sh nf)

theorem branch304 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,9,12,15,17,22],[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,4,9,15,19,22,25] [1,6,10,14,17,20,24] [3,5,8,12,18,21,26] [0,7,11,13,16,23,27] (by decide +kernel)
    (branch295 sh nf)
    (branch297 sh nf)
    (branch301 sh nf)
    (branch303 sh nf)

theorem branch305 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,13,16,20,22,23],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,11,13,19,23,25] [1,4,10,16,20,21,26] [2,5,7,14,18,24,27] [3,8,9,12,15,17,22] (by decide +kernel)
    (branch259 sh nf)
    (branch274 sh nf)
    (branch292 sh nf)
    (branch304 sh nf)

theorem branch306 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,15,19,23,26],[5,7,9,13,14,17,24],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,11,13,16,21,24] [3,5,8,15,17,22,26] [2,6,9,12,18,20,27] [0,4,10,14,19,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch307 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,14,17,22,25],[5,7,9,13,14,17,24],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch308 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,13,16,21,24],[5,7,9,13,14,17,24],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch309 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,18,20,27],[5,7,9,13,14,17,24],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,10,12,19,20,25] [2,4,11,13,16,22,27] [3,5,8,14,18,21,24] [1,6,9,15,17,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch310 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,9,13,14,17,24],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,4,9,15,19,23,26] [0,7,11,14,17,22,25] [1,5,10,13,16,21,24] [3,6,8,12,18,20,27] (by decide +kernel)
    (branch306 sh nf)
    (branch307 sh nf)
    (branch308 sh nf)
    (branch309 sh nf)

theorem branch311 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,10,17,20,23,26],[1,2,6,19,23,26,27],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch312 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,9,11,13,15,18,24],[1,2,6,19,23,26,27],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch313 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,14,19,21,22],[1,2,6,19,23,26,27],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch314 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,12,16,25,27],[1,2,6,19,23,26,27],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,14,18,23,27] [2,7,9,12,16,20,24] [1,6,10,15,17,22,25] [3,4,8,13,19,21,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch315 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,2,6,19,23,26,27],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,10,17,20,23,26] [1,9,11,13,15,18,24] [2,6,8,14,19,21,22] [3,5,7,12,16,25,27] (by decide +kernel)
    (branch311 sh nf)
    (branch312 sh nf)
    (branch313 sh nf)
    (branch314 sh nf)

theorem branch316 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,11,16,20,21,25],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,10,12,16,21,27] [2,6,8,14,19,23,25] [3,4,9,15,18,22,24] [1,5,11,13,17,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch317 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,14,18,22,24],[4,8,10,12,15,18,22],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch318 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,15,19,21,25],[4,8,10,12,15,18,22],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch319 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,13,16,23,27],[4,8,10,12,15,18,22],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch320 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,8,10,12,15,18,22],[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,11,14,18,22,24] [1,4,10,15,19,21,25] [3,5,8,13,16,23,27] [2,6,9,12,17,20,26] (by decide +kernel)
    (branch317 sh nf)
    (branch318 sh nf)
    (branch319 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch321 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,14,16,20,21,26],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [5,7,9,13,14,17,24] [1,2,6,19,23,26,27] [0,3,11,16,20,21,25] [4,8,10,12,15,18,22] (by decide +kernel)
    (branch310 sh nf)
    (branch315 sh nf)
    (branch316 sh nf)
    (branch320 sh nf)

theorem branch322 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,8,14,17,21,26],[0,6,12,18,22,25,26],[1,4,7,13,22,25,27],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch323 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,10,15,23,24,27],[0,6,12,18,22,25,26],[1,4,7,13,22,25,27],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch324 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,13,19,20,25],[0,6,12,18,22,25,26],[1,4,7,13,22,25,27],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch325 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,11,12,16,18,22],[0,6,12,18,22,25,26],[1,4,7,13,22,25,27],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,14,18,23,27] [2,7,9,12,16,20,24] [1,6,10,15,17,22,25] [3,4,8,13,19,21,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch326 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,12,18,22,25,26],[1,4,7,13,22,25,27],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,6,8,14,17,21,26] [0,3,10,15,23,24,27] [2,4,9,13,19,20,25] [5,7,11,12,16,18,22] (by decide +kernel)
    (branch322 sh nf)
    (branch323 sh nf)
    (branch324 sh nf)
    (branch325 sh nf)

theorem branch327 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,10,16,24,27],[1,4,7,13,22,25,27],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,13,17,20,23,26] [1,6,8,11,19,21,24] [2,4,5,14,18,22,25] [3,7,10,12,15,16,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch328 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,11,14,15,20,21],[1,4,7,13,22,25,27],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,15,19,21,22,25] [1,8,10,13,14,17,24] [2,4,9,12,16,23,26] [3,6,7,11,18,20,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch329 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,13,19,21,24,27],[3,7,8,13,17,19,23],[1,4,7,13,22,25,27],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch330 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,8,13,17,19,23],[1,4,7,13,22,25,27],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,7,13,19,21,24,27] [1,6,12,14,15,17,22] [2,4,9,11,16,23,26] [3,5,8,10,18,20,25] (by decide +kernel)
    (branch329 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch331 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,7,13,22,25,27],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,12,18,22,25,26] [1,4,9,10,16,24,27] [2,5,11,14,15,20,21] [3,7,8,13,17,19,23] (by decide +kernel)
    (branch326 sh nf)
    (branch327 sh nf)
    (branch328 sh nf)
    (branch330 sh nf)

theorem branch332 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,10,12,16,24,26],[2,6,9,11,18,19,24],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch333 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,15,19,20,27],[2,6,9,11,18,19,24],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,4,6,15,21,23,25] [2,8,9,12,16,18,19] [0,3,14,20,24,26,27] [5,7,10,11,13,17,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch334 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,11,15,16,18,22],[0,9,13,17,21,22,25],[2,6,9,11,18,19,24],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch335 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,10,12,14,19,20],[0,9,13,17,21,22,25],[2,6,9,11,18,19,24],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch336 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,13,17,21,22,25],[2,6,9,11,18,19,24],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,9,13,23,24,26] [1,8,11,15,16,18,22] [4,7,10,12,14,19,20] [2,3,6,17,21,25,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch334 sh nf)
    (branch335 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch337 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,7,11,14,18,23],[2,6,9,11,18,19,24],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,15,17,18,22,23] [1,6,10,13,14,20,26] [2,4,9,11,19,24,25] [3,5,7,12,16,21,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch338 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,9,11,18,19,24],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,3,10,12,16,24,26] [2,4,8,15,19,20,27] [0,9,13,17,21,22,25] [5,6,7,11,14,18,23] (by decide +kernel)
    (branch332 sh nf)
    (branch333 sh nf)
    (branch336 sh nf)
    (branch337 sh nf)

theorem branch339 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,15,18,21,25],[0,10,13,15,18,19,26],[3,8,10,12,15,17,23],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,10,15,16,20,25] [3,7,9,14,17,23,26] [1,6,11,12,19,21,24] [2,5,8,13,18,22,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch340 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,16,22,26],[0,10,13,15,18,19,26],[3,8,10,12,15,17,23],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,11,15,17,21,24] [2,5,9,12,16,22,27] [3,4,10,13,19,23,25] [0,6,8,14,18,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch341 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,13,19,20,24],[0,10,13,15,18,19,26],[3,8,10,12,15,17,23],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch342 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,14,17,23,27],[0,10,13,15,18,19,26],[3,8,10,12,15,17,23],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch343 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,13,15,18,19,26],[3,8,10,12,15,17,23],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,4,11,15,18,21,25] [3,6,8,12,16,22,26] [2,5,9,13,19,20,24] [0,7,10,14,17,23,27] (by decide +kernel)
    (branch339 sh nf)
    (branch340 sh nf)
    (branch341 sh nf)
    (branch342 sh nf)

theorem branch344 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,14,15,16,24,27],[1,6,9,14,16,21,24],[3,8,10,12,15,17,23],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch345 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,9,14,16,21,24],[3,8,10,12,15,17,23],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [4,5,7,11,17,20,25] [1,3,12,13,19,22,26] [0,9,14,15,16,24,27] [2,6,8,10,18,21,23] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch344 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch346 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,12,20,22,25],[3,8,10,12,15,17,23],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,12,18,20,23,27] [1,4,9,14,17,21,25] [2,6,8,11,13,24,26] [3,5,7,15,16,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch347 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,13,18,22,24,27],[3,5,7,11,17,23,27],[3,8,10,12,15,17,23],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch348 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,11,17,23,27],[3,8,10,12,15,17,23],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,13,18,22,24,27] [2,5,9,12,15,19,25] [1,4,10,16,17,21,26] [3,6,7,11,14,20,23] (by decide +kernel)
    (branch347 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch349 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,10,12,15,17,23],[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,13,15,18,19,26] [1,6,9,14,16,21,24] [2,4,8,12,20,22,25] [3,5,7,11,17,23,27] (by decide +kernel)
    (branch343 sh nf)
    (branch345 sh nf)
    (branch346 sh nf)
    (branch348 sh nf)

theorem branch350 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,14,19,24,26],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,14,16,20,21,26] [1,4,7,13,22,25,27] [2,6,9,11,18,19,24] [3,8,10,12,15,17,23] (by decide +kernel)
    (branch321 sh nf)
    (branch331 sh nf)
    (branch338 sh nf)
    (branch349 sh nf)

theorem branch351 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,11,18,20,23,27],[0,9,12,14,21,24,27],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,8,14,18,23,26] [3,5,9,13,17,21,24] [0,6,11,12,19,22,27] [2,4,10,15,16,20,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch352 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,16,21,24,25],[0,9,12,14,21,24,27],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,5,6,7,20,21,25] [2,8,12,13,17,18,23] [1,9,11,14,16,19,24] [0,4,10,15,22,26,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch353 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,10,13,15,19,22],[0,9,12,14,21,24,27],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,13,17,20,24,25] [1,4,12,15,18,21,23] [2,7,8,10,16,19,26] [3,5,9,11,14,22,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch354 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,12,14,21,24,27],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,11,18,20,23,27] [1,4,9,16,21,24,25] [2,6,7,12,14,17,26] [3,8,10,13,15,19,22] (by decide +kernel)
    (branch351 sh nf)
    (branch352 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch353 sh nf)

theorem branch355 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,14,17,21,25,26],[1,4,13,16,18,22,26],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [3,6,8,15,17,20,24] [0,7,11,14,19,23,27] [1,5,10,13,18,22,26] [2,4,9,12,16,21,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch356 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,8,12,20,22,24],[1,4,13,16,18,22,26],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,13,17,20,23,26] [1,6,8,11,19,21,24] [2,4,5,14,18,22,25] [3,7,10,12,15,16,27] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch357 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,11,16,18,27],[1,4,13,16,18,22,26],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,9,21,24,26,27] [1,8,11,15,19,22,23] [2,4,6,10,14,16,25] [3,7,12,13,17,18,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch358 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,10,13,15,19,23],[1,4,13,16,18,22,26],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,10,12,18,20,23,27] [1,4,9,14,17,21,25] [2,6,8,11,13,24,26] [3,5,7,15,16,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch359 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,13,16,18,22,26],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,4,14,17,21,25,26] [1,6,8,12,20,22,24] [2,5,9,11,16,18,27] [3,7,10,13,15,19,23] (by decide +kernel)
    (branch355 sh nf)
    (branch356 sh nf)
    (branch357 sh nf)
    (branch358 sh nf)

theorem branch360 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,7,10,17,19,25],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,13,18,22,25,27] [1,6,10,17,19,24,26] [2,5,9,11,15,16,21] [3,4,7,12,14,20,23] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch361 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,13,18,23,25,27],[3,6,8,11,15,20,23],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,16,18,19,20,25] [1,5,10,14,21,24,27] [2,8,9,11,13,17,26] [3,4,7,12,15,22,23] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch362 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,12,17,20,22,26],[3,6,8,11,15,20,23],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch363 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,11,15,16,21],[3,6,8,11,15,20,23],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,15,16,19,20,24] [1,7,13,14,22,23,25] [2,4,11,12,18,21,27] [3,5,6,8,10,17,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch364 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,15,20,23],[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,13,18,23,25,27] [1,5,12,17,20,22,26] [2,6,8,11,15,16,21] [3,4,7,10,14,19,24] (by decide +kernel)
    (branch361 sh nf)
    (branch362 sh nf)
    (branch363 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch365 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,12,17,25,27],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,12,14,21,24,27] [1,4,13,16,18,22,26] [2,5,7,10,17,19,25] [3,6,8,11,15,20,23] (by decide +kernel)
    (branch354 sh nf)
    (branch359 sh nf)
    (branch360 sh nf)
    (branch364 sh nf)

theorem branch366 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,12,15,18,24,26],[3,6,8,11,15,18,21],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,11,15,17,21,24] [2,5,9,12,16,22,27] [3,4,10,13,19,23,25] [0,6,8,14,18,20,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch367 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,11,16,17,21,25],[3,6,8,11,15,18,21],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,11,13,19,23,27] [1,7,9,12,16,20,22] [2,4,10,15,18,25,26] [3,5,6,14,17,21,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch368 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,14,20,22,27],[3,6,8,11,15,18,21],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,14,15,16,26,27] [1,6,11,19,21,22,25] [2,4,8,10,18,20,24] [3,5,7,12,13,17,23] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch369 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,6,10,11,15,24],[3,5,8,10,13,19,23],[3,6,8,11,15,18,21],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch370 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,10,13,19,23],[3,6,8,11,15,18,21],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,8,13,17,21,26,27] [1,9,12,16,18,20,25] [2,4,7,14,19,22,23] [3,5,6,10,11,15,24] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch369 sh nf)

theorem branch371 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,15,18,21],[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,12,15,18,24,26] [1,6,11,16,17,21,25] [2,4,7,14,20,22,27] [3,5,8,10,13,19,23] (by decide +kernel)
    (branch366 sh nf)
    (branch367 sh nf)
    (branch368 sh nf)
    (branch370 sh nf)

theorem branch372 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,13,16,21,25]]) : size 7 F ≤ B 33 7 :=
  node nf h [0,9,13,16,20,22,23] [1,5,10,14,19,24,26] [2,4,7,12,17,25,27] [3,6,8,11,15,18,21] (by decide +kernel)
    (branch305 sh nf)
    (branch350 sh nf)
    (branch365 sh nf)
    (branch371 sh nf)

theorem branch373 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F []) : size 7 F ≤ B 33 7 :=
  node nf h [1,7,9,14,18,22,26] [0,4,11,15,19,23,27] [3,5,8,12,17,20,24] [2,6,10,13,16,21,25] (by decide +kernel)
    (branch146 sh nf)
    (branch180 sh nf)
    (branch248 sh nf)
    (branch372 sh nf)

end Tree7
end EMC.General
