import Link06

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch294 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,12,17,21,25],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,14,17,22,24,27] [1,5,9,12,20,23,26] [2,6,8,13,16,18,21] [3,4,7,11,15,19,25] (by decide +kernel)
    (branch292 sh nf)
    (branch293 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,7,11,15,19,25],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch295 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,13,16,19,23,27] [1,4,8,15,18,22,26] [2,6,9,11,14,20,24] [3,5,7,12,17,21,25] (by decide +kernel)
    (branch289 sh nf)
    (branch290 sh nf)
    (branch291 sh nf)
    (branch294 sh nf)

theorem branch296 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,15,17,20,24] [3,5,8,13,18,22,26] [1,6,9,12,16,21,25] [2,4,10,14,19,23,27] (by decide +kernel)
    (branch256 sh nf)
    (branch275 sh nf)
    (branch280 sh nf)
    (branch295 sh nf)

theorem branch297 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,9,14,16,22,26],[0,9,11,15,19,23,27],[3,7,9,11,14,17,21],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,14,19,22,27] [1,5,10,13,16,23,25] [2,6,8,15,18,20,24] [3,4,9,12,17,21,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,11,14,19,22,27],[3,5,9,14,16,22,26],[3,7,9,11,14,17,21],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,16,23,25],[3,5,9,14,16,22,26],[0,9,11,15,19,23,27],[3,7,9,11,14,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,12,17,21,26],[0,9,11,15,19,23,27],[3,7,9,11,14,17,21],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch298 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,11,15,19,23,27],[3,7,9,11,14,17,21],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,10,13,17,20,25] [1,6,8,12,18,23,27] [3,5,9,14,16,22,26] [2,4,11,15,19,21,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,10,13,17,20,25],[3,7,9,11,14,17,21],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch297 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch299 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,8,12,16,20,24],[3,7,9,11,14,17,21],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,7,15,21,25,26] [0,11,12,13,14,17,20] [2,6,8,10,16,18,22] [1,5,9,19,23,24,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,7,15,21,25,26],[1,6,8,12,16,20,24],[3,7,9,11,14,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,11,12,13,14,17,20],[1,6,8,12,16,20,24],[3,7,9,11,14,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,10,16,18,22],[1,6,8,12,16,20,24],[3,7,9,11,14,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,19,23,24,27],[1,6,8,12,16,20,24],[3,7,9,11,14,17,21]] (by decide +kernel)) (by decide +kernel))

theorem branch300 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,13,17,21,25],[3,7,9,11,14,17,21],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,14,18,20,21,27] [1,5,8,15,19,22,25] [2,4,11,12,17,23,26] [3,6,7,10,13,16,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,8,15,19,22,25],[3,5,7,13,17,21,25],[3,7,9,11,14,17,21],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch301 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,13,18,21,25],[2,4,10,14,18,22,26],[3,7,9,11,14,17,21],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[3,7,9,11,14,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch302 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,10,14,18,22,26],[3,7,9,11,14,17,21],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,17,20,24,26] [1,6,10,12,16,19,22] [2,4,9,11,15,23,27] [3,5,7,13,18,21,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,12,16,19,22],[2,4,10,14,18,22,26],[3,7,9,11,14,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch301 sh nf)

theorem branch303 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,11,14,17,21],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,11,15,19,23,27] [1,6,8,12,16,20,24] [3,5,7,13,17,21,25] [2,4,10,14,18,22,26] (by decide +kernel)
    (branch298 sh nf)
    (branch299 sh nf)
    (branch300 sh nf)
    (branch302 sh nf)

theorem branch304 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,15,20,25],[2,5,9,14,19,23,26],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,9,12,18,22,26] [3,4,10,14,16,21,25] [2,5,8,15,17,20,24] [0,7,11,13,19,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch305 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,10,15,18,21,26],[5,7,9,11,14,18,22],[2,5,9,14,19,23,26],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[5,7,9,11,14,18,22],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[2,4,10,15,18,21,26],[5,7,9,11,14,18,22],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[2,4,10,15,18,21,26],[5,7,9,11,14,18,22],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch306 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,9,11,14,18,22],[2,5,9,14,19,23,26],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,8,12,17,20,24] [0,7,11,14,16,23,25] [1,5,9,13,19,22,27] [2,4,10,15,18,21,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch305 sh nf)

theorem branch307 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,15,18,21,26],[1,2,13,16,19,23,26],[2,5,9,14,19,23,26],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[1,2,13,16,19,23,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[0,7,11,15,18,21,26],[1,2,13,16,19,23,26],[2,5,9,14,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,7,11,15,18,21,26],[1,2,13,16,19,23,26],[2,5,9,14,19,23,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[0,7,11,15,18,21,26],[1,2,13,16,19,23,26],[2,5,9,14,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch308 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,2,13,16,19,23,26],[2,5,9,14,19,23,26],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,9,12,16,20,24] [0,7,11,15,18,21,26] [2,5,8,13,19,22,25] [1,4,10,14,17,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch307 sh nf)
    (fun h => finish sh (shorten h [[2,5,8,13,19,22,25],[1,2,13,16,19,23,26],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch309 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,10,17,21,24,27],[2,5,9,14,19,23,26],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,11,15,19,20,24] [2,7,9,12,17,21,26] [0,6,10,14,18,22,27] [3,5,8,13,16,23,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,14,18,22,27],[0,4,10,17,21,24,27],[2,5,9,14,19,23,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,8,13,16,23,25],[0,4,10,17,21,24,27],[2,5,9,14,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch310 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,14,19,23,26],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,8,12,15,20,25] [5,7,9,11,14,18,22] [1,2,13,16,19,23,26] [0,4,10,17,21,24,27] (by decide +kernel)
    (branch304 sh nf)
    (branch306 sh nf)
    (branch308 sh nf)
    (branch309 sh nf)

theorem branch311 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,18,20,23,27],[0,7,11,13,16,18,22],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[1,4,11,18,20,23,27],[0,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[1,4,11,18,20,23,27],[0,7,11,13,16,18,22],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[1,4,11,18,20,23,27],[0,7,11,13,16,18,22],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch312 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,13,16,18,22],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,7,9,12,14,17,24] [1,4,11,18,20,23,27] [2,6,8,13,15,21,25] [0,5,10,16,19,22,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch311 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,10,16,19,22,26],[0,7,11,13,16,18,22],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch313 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,10,14,18,22,26],[3,6,8,12,15,21,25],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,7,19,24,25,27] [1,2,12,18,21,23,26] [4,6,9,13,15,16,20] [3,8,10,11,14,17,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch314 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,8,12,16,20,25],[3,6,8,12,15,21,25],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,7,15,21,25,26] [0,11,12,13,14,17,20] [2,6,8,10,16,18,22] [1,5,9,19,23,24,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,7,15,21,25,26],[1,6,8,12,16,20,25],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,11,12,13,14,17,20],[1,6,8,12,16,20,25],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,10,16,18,22],[1,6,8,12,16,20,25],[0,6,13,16,20,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,19,23,24,27],[1,6,8,12,16,20,25],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch315 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,15,19,23,27],[3,6,8,12,15,21,25],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,7,18,24,25,27] [1,4,12,16,21,23,26] [2,6,9,13,15,19,20] [3,8,10,11,14,17,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,9,13,15,19,20],[2,5,9,15,19,23,27],[3,6,8,12,15,21,25],[0,6,13,16,20,24,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch316 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,13,17,21,24],[3,6,8,12,15,21,25],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,9,12,17,23,26] [3,5,11,13,19,20,24] [2,4,10,15,18,22,27] [0,7,8,14,16,21,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,9,12,17,23,26],[0,7,11,13,17,21,24],[3,6,8,12,15,21,25],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,10,15,18,22,27],[0,7,11,13,17,21,24],[3,6,8,12,15,21,25],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,8,14,16,21,25],[0,7,11,13,17,21,24],[3,6,8,12,15,21,25],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch317 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,15,21,25],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,10,14,18,22,26] [1,6,8,12,16,20,25] [2,5,9,15,19,23,27] [0,7,11,13,17,21,24] (by decide +kernel)
    (branch313 sh nf)
    (branch314 sh nf)
    (branch315 sh nf)
    (branch316 sh nf)

theorem branch318 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,14,17,20,24],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,10,12,19,20,24] [0,7,11,14,18,22,25] [2,6,9,13,16,21,27] [3,5,8,15,17,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,4,10,12,19,20,24],[1,4,11,14,17,20,24],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,8,15,17,23,26],[1,4,11,14,17,20,24],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch319 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,15,19,22,26],[2,5,8,15,19,23,27],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,14,16,23,24] [0,6,10,15,18,21,25] [2,5,11,12,19,20,26] [1,7,9,13,17,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,14,16,23,24],[0,7,10,15,19,22,26],[2,5,8,15,19,23,27],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,15,18,21,25],[2,5,8,15,19,23,27],[1,4,10,17,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,17,22,27],[0,7,10,15,19,22,26],[2,5,8,15,19,23,27],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch320 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,13,17,21,25],[2,5,8,15,19,23,27],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,15,19,21,27] [3,7,9,12,16,23,24] [2,4,10,13,18,20,25] [1,5,8,14,17,22,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,11,15,19,21,27],[2,5,9,13,17,21,25],[2,5,8,15,19,23,27],[1,4,10,17,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,8,14,17,22,26],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch321 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,16,23,27],[2,5,8,15,19,23,27],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,8,15,18,21,24] [1,7,9,14,16,20,25] [0,6,11,12,19,22,27] [2,4,10,13,17,23,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,14,16,20,25],[3,6,8,12,16,23,27],[2,5,8,15,19,23,27],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,12,19,22,27],[3,6,8,12,16,23,27],[2,5,8,15,19,23,27],[1,4,10,17,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch322 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,15,19,23,27],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,10,15,19,22,26] [1,4,11,14,18,20,24] [2,5,9,13,17,21,25] [3,6,8,12,16,23,27] (by decide +kernel)
    (branch319 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch320 sh nf)
    (branch321 sh nf)

theorem branch323 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,14,18,22,26],[3,6,9,12,16,22,26],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,13,15,18,21,22] [1,4,9,16,20,24,25] [2,5,8,10,17,26,27] [3,7,11,12,14,19,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,13,15,18,21,22],[3,5,8,14,18,22,26],[3,6,9,12,16,22,26],[1,4,10,17,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,16,20,24,25],[3,5,8,14,18,22,26],[3,6,9,12,16,22,26],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,10,17,26,27],[3,5,8,14,18,22,26],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch324 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,11,13,17,21,25],[3,6,9,12,16,22,26],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,6,9,12,16,22,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,9,11,13,17,21,25],[3,6,9,12,16,22,26],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch325 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,12,16,22,26],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,8,14,18,22,26] [2,4,7,16,19,23,27] [1,6,10,12,15,20,24] [0,9,11,13,17,21,25] (by decide +kernel)
    (branch323 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,12,15,20,24],[3,6,9,12,16,22,26],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (branch324 sh nf)

theorem branch326 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,13,18,22,25],[0,7,10,13,18,21,25],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,6,8,13,18,22,25],[0,7,10,13,18,21,25],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[3,6,8,13,18,22,25],[0,7,10,13,18,21,25],[1,4,10,17,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[3,6,8,13,18,22,25],[0,7,10,13,18,21,25],[1,4,10,17,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[3,6,8,13,18,22,25],[0,7,10,13,18,21,25],[1,4,10,17,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch327 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,13,18,21,25],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,10,14,16,23,27] [3,6,8,13,18,22,25] [2,7,9,12,17,21,26] [0,5,11,15,19,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,4,10,14,16,23,27],[0,7,10,13,18,21,25],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (branch326 sh nf)
    (fun h => finish sh (shorten h [[2,7,9,12,17,21,26],[0,7,10,13,18,21,25],[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,11,15,19,20,24],[0,7,10,13,18,21,25],[1,4,10,17,20,24,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch328 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,17,20,24,27],[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,11,14,17,20,24] [2,5,8,15,19,23,27] [3,6,9,12,16,22,26] [0,7,10,13,18,21,25] (by decide +kernel)
    (branch318 sh nf)
    (branch322 sh nf)
    (branch325 sh nf)
    (branch327 sh nf)

theorem branch329 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,13,16,20,24,27],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,9,14,19,23,26] [0,7,11,13,16,18,22] [3,6,8,12,15,21,25] [1,4,10,17,20,24,27] (by decide +kernel)
    (branch310 sh nf)
    (branch312 sh nf)
    (branch317 sh nf)
    (branch328 sh nf)

theorem branch330 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,7,19,23,25,27],[0,8,13,17,21,24,27],[2,5,8,12,18,22,25],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,13,16,23,27] [3,4,10,15,18,20,24] [2,7,8,12,17,21,26] [1,5,9,14,19,22,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,11,13,16,23,27],[2,5,8,12,18,22,25],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,14,19,22,25],[0,5,7,19,23,25,27],[0,8,13,17,21,24,27],[2,5,8,12,18,22,25],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch331 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,13,17,21,24,27],[2,5,8,12,18,22,25],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,7,19,23,25,27] [1,2,13,17,21,24,26] [4,6,9,12,15,18,20] [3,8,10,11,14,16,22] (by decide +kernel)
    (branch330 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch332 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,6,9,10,14,18,22],[2,5,8,12,18,22,25],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,20,21,24,26] [1,5,11,13,19,22,23] [2,4,8,14,16,18,27] [3,6,7,10,15,17,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,8,14,16,18,27],[4,6,9,10,14,18,22],[2,5,8,12,18,22,25],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch333 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,12,16,19,23,26],[2,5,8,12,18,22,25],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,13,19,22,23,27] [1,4,5,16,20,21,26] [2,6,10,11,15,18,25] [3,7,9,12,14,17,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,5,16,20,21,26],[1,3,12,16,19,23,26],[2,5,8,12,18,22,25],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch334 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,12,18,22,25],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,13,17,21,24,27] [4,6,9,10,14,18,22] [1,3,12,16,19,23,26] [2,5,7,11,15,20,25] (by decide +kernel)
    (branch331 sh nf)
    (branch332 sh nf)
    (branch333 sh nf)
    (fun h => finish sh (shorten h [[2,5,7,11,15,20,25],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch335 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,13,16,20,24],[0,10,13,16,19,23,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,11,15,23,24,27] [1,4,8,17,19,21,26] [2,9,10,12,13,16,18] [3,6,7,14,20,22,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,11,15,23,24,27],[1,4,10,13,16,20,24],[0,10,13,16,19,23,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,8,17,19,21,26],[1,4,10,13,16,20,24],[0,10,13,16,19,23,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,9,10,12,13,16,18],[1,4,10,13,16,20,24],[0,10,13,16,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,7,14,20,22,25],[1,4,10,13,16,20,24],[0,10,13,16,19,23,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

end EMC.General.Mixed
