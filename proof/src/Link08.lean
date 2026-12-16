import Link07

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch336 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,14,17,21,25],[0,10,13,16,19,23,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,13,15,18,23,24] [1,4,7,17,19,22,27] [2,5,8,11,20,25,26] [3,9,10,12,14,16,21] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,13,15,18,23,24],[2,5,9,14,17,21,25],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch337 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,11,13,15,17,21],[0,7,11,15,19,22,26],[0,10,13,16,19,23,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[0,10,11,13,15,17,21],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[0,10,11,13,15,17,21],[0,7,11,15,19,22,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,10,11,13,15,17,21],[0,7,11,15,19,22,26],[1,4,10,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[0,10,11,13,15,17,21],[0,7,11,15,19,22,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch338 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,15,19,22,26],[0,10,13,16,19,23,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,11,13,15,17,21] [1,5,9,14,19,22,25] [2,4,7,16,20,23,27] [3,6,8,12,18,24,26] (by decide +kernel)
    (branch337 sh nf)
    (fun h => finish sh (shorten h [[1,5,9,14,19,22,25],[0,7,11,15,19,22,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,16,20,23,27],[0,7,11,15,19,22,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,8,12,18,24,26],[0,7,11,15,19,22,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch339 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,9,10,12,14,17,21],[3,6,8,12,18,23,27],[0,10,13,16,19,23,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,6,8,12,18,23,27],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[3,9,10,12,14,17,21],[3,6,8,12,18,23,27],[0,10,13,16,19,23,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch340 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,18,23,27],[0,10,13,16,19,23,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,13,15,18,22,25] [1,4,7,16,20,23,27] [2,5,8,11,19,24,26] [3,9,10,12,14,17,21] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,13,15,18,22,25],[3,6,8,12,18,23,27],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch339 sh nf)

theorem branch341 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,13,16,19,23,26],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,10,13,16,20,24] [2,5,9,14,17,21,25] [0,7,11,15,19,22,26] [3,6,8,12,18,23,27] (by decide +kernel)
    (branch335 sh nf)
    (branch336 sh nf)
    (branch338 sh nf)
    (branch340 sh nf)

theorem branch342 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,12,17,24,27],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,19,20,26,27] [1,3,10,12,16,18,25] [5,6,9,11,15,17,22] [2,4,7,13,21,23,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,3,10,12,16,18,25],[1,5,8,12,17,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[5,6,9,11,15,17,22],[1,5,8,12,17,24,27],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch343 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,14,18,21,25],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,2,13,16,18,20,23] [0,10,14,17,19,25,27] [3,7,8,11,15,22,26] [4,5,6,9,12,21,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[4,5,6,9,12,21,24],[2,4,7,14,18,21,25],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch344 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,12,19,20,22,23],[3,6,9,11,15,20,22],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,6,9,11,15,20,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,10,12,19,20,22,23],[3,6,9,11,15,20,22],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch345 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,11,15,20,22],[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,12,19,20,22,23] [1,5,8,13,17,26,27] [2,6,9,11,14,18,25] [3,4,7,15,16,21,24] (by decide +kernel)
    (branch344 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch346 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,15,19,23,26],[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,13,16,19,23,26] [1,5,8,12,17,24,27] [2,4,7,14,18,21,25] [3,6,9,11,15,20,22] (by decide +kernel)
    (branch341 sh nf)
    (branch342 sh nf)
    (branch343 sh nf)
    (branch345 sh nf)

theorem branch347 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,13,16,19,23],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,7,9,11,14,17,21] [0,6,13,16,20,24,27] [2,5,8,12,18,22,25] [1,4,10,15,19,23,26] (by decide +kernel)
    (branch303 sh nf)
    (branch329 sh nf)
    (branch334 sh nf)
    (branch346 sh nf)

theorem branch348 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,8,14,20,24,26] [0,5,11,17,21,25,27] [3,7,9,12,15,18,22] [2,6,10,13,16,19,23] (by decide +kernel)
    (branch124 sh nf)
    (branch246 sh nf)
    (branch296 sh nf)
    (branch347 sh nf)

theorem branch349 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,12,15,18,20,23],[0,4,10,18,22,25,27],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[0,6,12,15,18,20,23],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[0,6,12,15,18,20,23],[0,4,10,18,22,25,27],[1,6,10,13,17,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,6,12,15,18,20,23],[0,4,10,18,22,25,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[0,6,12,15,18,20,23],[0,4,10,18,22,25,27],[1,6,10,13,17,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch350 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,10,13,14,17,22],[0,4,10,18,22,25,27],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[4,7,10,13,14,17,22],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[4,7,10,13,14,17,22],[0,4,10,18,22,25,27],[1,6,10,13,17,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch351 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,10,18,22,25,27],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,12,15,18,20,23] [1,3,9,16,21,24,26] [2,5,8,11,19,25,27] [4,7,10,13,14,17,22] (by decide +kernel)
    (branch349 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch350 sh nf)

theorem branch352 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,9,10,13,14,18,22],[1,3,12,16,20,24,26],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,13,19,20,26],[3,9,10,13,14,18,22],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,16,23,27],[3,9,10,13,14,18,22],[1,3,12,16,20,24,26],[1,6,10,13,17,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch353 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,12,16,20,24,26],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,12,15,17,20,23] [1,4,7,16,21,24,26] [2,5,8,11,19,25,27] [3,9,10,13,14,18,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,12,15,17,20,23],[1,3,12,16,20,24,26],[1,6,10,13,17,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch352 sh nf)

theorem branch354 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,13,15,19,23],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,14,17,20,26,27] [1,8,11,12,13,18,22] [2,5,10,15,19,23,24] [3,6,7,9,16,21,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,7,9,16,21,25],[2,6,8,13,15,19,23],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))

theorem branch355 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,11,13,15,19,23],[5,7,9,11,14,17,21],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[0,9,11,13,15,19,23],[5,7,9,11,14,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[0,9,11,13,15,19,23],[5,7,9,11,14,17,21],[1,6,10,13,17,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch356 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,10,14,18,22,25],[5,7,9,11,14,17,21],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,8,12,16,20,24] [0,7,10,13,19,23,27] [1,5,11,14,17,22,25] [2,4,9,15,18,21,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,6,8,12,16,20,24],[3,4,10,14,18,22,25],[5,7,9,11,14,17,21],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,13,19,23,27],[3,4,10,14,18,22,25],[5,7,9,11,14,17,21],[1,6,10,13,17,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,9,15,18,21,26],[5,7,9,11,14,17,21],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch357 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,17,20,24,26],[5,7,9,11,14,17,21],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,9,11,19,24,27] [3,5,10,13,16,18,25] [1,6,7,12,20,22,26] [2,4,14,15,17,21,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch358 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,9,11,14,17,21],[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,7,12,16,21,27] [0,9,11,13,15,19,23] [3,4,10,14,18,22,25] [2,5,8,17,20,24,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch355 sh nf)
    (branch356 sh nf)
    (branch357 sh nf)

theorem branch359 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,10,18,22,25,27] [1,3,12,16,20,24,26] [2,6,8,13,15,19,23] [5,7,9,11,14,17,21] (by decide +kernel)
    (branch351 sh nf)
    (branch353 sh nf)
    (branch354 sh nf)
    (branch358 sh nf)

theorem branch360 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,8,10,12,15,17,20],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,11,13,17,20,27] [3,5,8,10,18,22,25] [2,4,7,16,19,24,26] [0,9,12,14,15,21,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,11,13,17,20,27],[5,8,10,12,15,17,20],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,8,10,18,22,25],[5,8,10,12,15,17,20],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,16,19,24,26],[5,8,10,12,15,17,20],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,9,12,14,15,21,23],[5,8,10,12,15,17,20],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch361 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,7,19,22,25,27],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,9,15,19,22,25] [3,4,8,13,17,23,27] [2,5,10,12,16,21,26] [1,7,11,14,18,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,9,15,19,22,25],[1,3,7,19,22,25,27],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,13,17,23,27],[1,3,7,19,22,25,27],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,10,12,16,21,26],[1,3,7,19,22,25,27],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,11,14,18,20,24],[1,3,7,19,22,25,27],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch362 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,13,16,23,26],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,11,12,14,17,21,23] [1,8,13,15,16,18,24] [2,4,6,10,19,20,27] [3,5,7,9,22,25,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,11,12,14,17,21,23],[2,4,9,13,16,23,26],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,8,13,15,16,18,24],[2,4,9,13,16,23,26],[0,5,10,16,20,23,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,6,10,19,20,27],[0,5,10,16,20,23,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,7,9,22,25,26],[2,4,9,13,16,23,26],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch363 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,11,14,18,21,24],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,13,16,23,27] [3,4,10,15,18,20,24] [2,7,8,12,17,21,26] [1,5,9,14,19,22,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,11,13,16,23,27],[0,6,11,14,18,21,24],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,10,15,18,20,24],[0,6,11,14,18,21,24],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,8,12,17,21,26],[0,6,11,14,18,21,24],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,14,19,22,25],[0,6,11,14,18,21,24],[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch364 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,10,16,20,23,25],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [5,8,10,12,15,17,20] [1,3,7,19,22,25,27] [2,4,9,13,16,23,26] [0,6,11,14,18,21,24] (by decide +kernel)
    (branch360 sh nf)
    (branch361 sh nf)
    (branch362 sh nf)
    (branch363 sh nf)

theorem branch365 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,11,18,23,25,27],[1,8,11,14,17,19,25],[1,4,8,17,21,24,27],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[0,3,11,18,23,25,27],[1,4,8,17,21,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch366 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,11,14,17,19,25],[1,4,8,17,21,24,27],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,3,11,18,23,25,27] [1,5,8,12,20,24,26] [4,7,10,13,15,17,21] [2,6,9,14,16,19,22] (by decide +kernel)
    (branch365 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch367 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,13,16,21,25],[4,7,9,12,15,18,22],[1,4,8,17,21,24,27],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[2,5,9,13,16,21,25],[4,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[2,5,9,13,16,21,25],[4,7,9,12,15,18,22],[1,4,8,17,21,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[2,5,9,13,16,21,25],[4,7,9,12,15,18,22],[1,4,8,17,21,24,27],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[2,5,9,13,16,21,25],[4,7,9,12,15,18,22],[1,4,8,17,21,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch368 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,9,12,15,18,22],[1,4,8,17,21,24,27],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,15,19,23,27] [2,5,9,13,16,21,25] [3,4,7,12,18,22,26] [1,8,11,14,17,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,10,15,19,23,27],[4,7,9,12,15,18,22],[1,4,8,17,21,24,27],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch367 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch369 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,6,10,20,24,27],[1,4,8,17,21,24,27],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,9,18,21,23,25] [1,6,12,16,17,20,24] [2,4,10,13,14,22,27] [3,7,8,11,15,19,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch370 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,8,13,16,21,26],[0,3,13,16,21,23,26],[1,4,8,17,21,24,27],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,4,8,13,16,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[3,4,8,13,16,21,26],[0,3,13,16,21,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch371 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,13,16,21,23,26],[1,4,8,17,21,24,27],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,15,19,23,27] [2,5,9,12,18,20,25] [3,4,8,13,16,21,26] [1,7,11,14,17,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,10,15,19,23,27],[0,3,13,16,21,23,26],[1,4,8,17,21,24,27],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,12,18,20,25],[0,3,13,16,21,23,26],[1,4,8,17,21,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch370 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch372 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,17,21,24,27],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,8,11,14,17,19,25] [4,7,9,12,15,18,22] [2,5,6,10,20,24,27] [0,3,13,16,21,23,26] (by decide +kernel)
    (branch366 sh nf)
    (branch368 sh nf)
    (branch369 sh nf)
    (branch371 sh nf)

theorem branch373 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,9,12,18,23,24],[0,5,10,16,21,24,27],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[1,7,9,12,18,23,24],[0,9,12,15,18,20,24],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[1,7,9,12,18,23,24],[0,5,10,16,21,24,27],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[1,7,9,12,18,23,24],[0,5,10,16,21,24,27],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[1,7,9,12,18,23,24],[0,5,10,16,21,24,27],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch374 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,10,16,21,24,27],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,10,14,19,22,27] [3,5,8,13,17,20,25] [0,6,11,15,16,21,26] [1,7,9,12,18,23,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,15,16,21,26],[0,5,10,16,21,24,27],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch373 sh nf)

theorem branch375 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,12,17,22,26],[1,4,12,17,20,23,25],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,10,15,17,21,26] [2,7,9,12,19,20,24] [3,4,8,14,18,23,25] [0,5,11,13,16,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,10,15,17,21,26],[3,5,8,12,17,22,26],[1,4,12,17,20,23,25],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,11,13,16,22,27],[3,5,8,12,17,22,26],[1,4,12,17,20,23,25],[2,9,12,13,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch376 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,11,14,16,21,24],[1,4,12,17,20,23,25],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,14,18,20,25] [1,7,9,15,19,21,26] [2,5,10,12,16,22,27] [0,6,11,13,17,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,14,18,20,25],[2,4,11,14,16,21,24],[1,4,12,17,20,23,25],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,13,17,23,24],[2,4,11,14,16,21,24],[1,4,12,17,20,23,25],[2,9,12,13,15,18,22],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch377 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,12,17,20,23,25],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,15,19,23,27] [3,5,8,12,17,22,26] [1,7,9,13,18,20,25] [2,4,11,14,16,21,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,10,15,19,23,27],[1,4,12,17,20,23,25],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch375 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch376 sh nf)

end EMC.General.Mixed
