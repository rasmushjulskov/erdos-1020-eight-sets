import Link08

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch378 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,9,13,14,18,22],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,8,12,17,21,25] [1,6,9,15,19,22,26] [0,7,11,13,18,20,24] [2,4,10,14,16,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,8,12,17,21,25],[2,7,9,13,14,18,22],[0,9,12,15,18,20,24],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,9,15,19,22,26],[2,7,9,13,14,18,22],[0,9,12,15,18,20,24],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,13,18,20,24],[2,7,9,13,14,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,10,14,16,23,27],[2,7,9,13,14,18,22],[0,9,12,15,18,20,24],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch379 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,15,19,26],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,9,12,17,21,25] [0,7,10,15,19,20,26] [1,6,11,14,18,23,24] [2,5,8,13,16,22,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,19,20,26],[3,6,8,11,15,19,26],[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch380 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,12,15,18,20,24],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,16,21,24,27] [1,4,12,17,20,23,25] [2,7,9,13,14,18,22] [3,6,8,11,15,19,26] (by decide +kernel)
    (branch374 sh nf)
    (branch377 sh nf)
    (branch378 sh nf)
    (branch379 sh nf)

theorem branch381 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,3,9,15,20,24,27],[1,6,8,14,19,23,26],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,11,12,16,22,26] [2,5,9,13,18,21,24] [0,7,10,15,19,23,27] [3,4,8,14,17,20,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,13,18,21,24],[2,3,9,15,20,24,27],[1,6,8,14,19,23,26],[2,9,12,13,15,18,22],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,19,23,27],[2,3,9,15,20,24,27],[1,6,8,14,19,23,26],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,14,17,20,25],[2,3,9,15,20,24,27],[1,6,8,14,19,23,26],[2,9,12,13,15,18,22],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch382 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,6,8,10,14,21,26],[1,6,8,14,19,23,26],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,9,11,19,24,27] [3,5,10,13,16,18,25] [1,6,7,12,20,22,26] [2,4,14,15,17,21,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,9,11,19,24,27],[4,6,8,10,14,21,26],[1,6,8,14,19,23,26],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,7,12,20,22,26],[4,6,8,10,14,21,26],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch383 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,11,13,17,19,23],[1,6,8,14,19,23,26],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,9,11,19,24,27] [3,5,10,13,16,18,25] [1,6,7,12,20,22,26] [2,4,14,15,17,21,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,9,11,19,24,27],[1,7,11,13,17,19,23],[1,6,8,14,19,23,26],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,7,12,20,22,26],[1,7,11,13,17,19,23],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch384 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,8,14,19,23,26],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,3,9,15,20,24,27] [4,6,8,10,14,21,26] [1,7,11,13,17,19,23] [0,5,12,16,18,22,25] (by decide +kernel)
    (branch381 sh nf)
    (branch382 sh nf)
    (branch383 sh nf)
    (fun h => finish sh (shorten h [[0,5,12,16,18,22,25],[1,6,8,14,19,23,26],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch385 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,11,14,18,20,25],[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,11,15,23,24,27] [1,4,8,17,19,21,26] [2,9,10,12,13,16,18] [3,6,7,14,20,22,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,11,15,23,24,27],[0,9,11,14,18,20,25],[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,8,17,19,21,26],[0,9,11,14,18,20,25],[2,4,10,13,17,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,9,10,12,13,16,18],[0,9,11,14,18,20,25],[2,4,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch386 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,13,16,19,21,24],[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,19,20,23,25] [1,7,9,15,17,24,26] [2,5,11,12,13,18,22] [3,4,8,14,16,21,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,12,13,18,22],[1,4,13,16,19,21,24],[2,4,10,13,17,21,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch387 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,12,15,23,27],[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,7,12,13,16,22,26],[2,5,8,12,15,23,27],[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[2,5,8,12,15,23,27],[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[2,5,8,12,15,23,27],[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[2,5,8,12,15,23,27],[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))

theorem branch388 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,7,10,17,22,26],[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,13,17,19,25,26] [1,4,12,15,20,22,24] [2,8,10,11,14,21,23] [3,5,7,9,16,18,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,12,15,20,22,24],[3,6,7,10,17,22,26],[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,7,9,16,18,27],[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))

theorem branch389 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,10,13,17,21,25],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,11,14,18,20,25] [1,4,13,16,19,21,24] [2,5,8,12,15,23,27] [3,6,7,10,17,22,26] (by decide +kernel)
    (branch385 sh nf)
    (branch386 sh nf)
    (branch387 sh nf)
    (branch388 sh nf)

theorem branch390 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,13,17,21,23,26],[3,5,7,11,16,22,27],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[1,3,13,17,21,23,26],[3,5,7,11,16,22,27],[2,9,12,13,15,18,22],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[1,3,13,17,21,23,26],[3,5,7,11,16,22,27],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))

theorem branch391 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,9,11,14,16,20],[3,5,7,11,16,22,27],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,16,19,20,23] [1,4,11,15,25,26,27] [2,5,9,13,14,21,22] [3,6,7,10,17,18,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,13,14,21,22],[5,7,9,11,14,16,20],[3,5,7,11,16,22,27],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch392 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,11,16,22,27],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,10,18,22,25,27] [1,3,13,17,21,23,26] [2,6,8,12,15,19,24] [5,7,9,11,14,16,20] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch390 sh nf)
    (fun h => finish sh (shorten h [[2,6,8,12,15,19,24],[3,5,7,11,16,22,27],[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))
    (branch391 sh nf)

theorem branch393 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,9,12,13,15,18,22],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,15,18,20,24] [1,6,8,14,19,23,26] [2,4,10,13,17,21,25] [3,5,7,11,16,22,27] (by decide +kernel)
    (branch380 sh nf)
    (branch384 sh nf)
    (branch389 sh nf)
    (branch392 sh nf)

theorem branch394 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,10,15,19,24,27],[3,6,7,11,14,19,26],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,9,15,18,22,27] [2,5,8,13,19,23,26] [3,4,11,12,17,20,24] [1,6,10,14,16,21,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,9,15,18,22,27],[0,6,10,15,19,24,27],[3,6,7,11,14,19,26],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,13,19,23,26],[0,6,10,15,19,24,27],[3,6,7,11,14,19,26],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,17,20,24],[0,6,10,15,19,24,27],[3,6,7,11,14,19,26],[2,5,9,15,18,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,14,16,21,25],[0,6,10,15,19,24,27],[3,6,7,11,14,19,26],[2,5,9,15,18,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch395 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,12,16,21,25],[3,6,7,11,14,19,26],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,10,11,17,19,22] [1,3,13,14,24,26,27] [4,5,8,9,12,21,23] [0,6,15,16,18,20,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,7,10,11,17,19,22],[2,5,9,12,16,21,25],[3,6,7,11,14,19,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,3,13,14,24,26,27],[2,5,9,12,16,21,25],[3,6,7,11,14,19,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[4,5,8,9,12,21,23],[2,5,9,12,16,21,25],[3,6,7,11,14,19,26],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,15,16,18,20,25],[2,5,9,12,16,21,25],[3,6,7,11,14,19,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch396 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,8,14,18,20,23],[3,6,7,11,14,19,26],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,11,19,21,23,24] [1,6,8,12,22,25,26] [2,4,10,14,17,18,27] [3,7,9,13,15,16,20] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,7,9,13,15,16,20],[3,4,8,14,18,20,23],[3,6,7,11,14,19,26],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))

theorem branch397 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,11,13,17,22,26],[3,6,7,11,14,19,26],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,3,6,8,25,26,27] [1,4,13,16,21,23,24] [5,7,10,11,14,17,19] [0,9,12,15,18,20,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch398 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,7,11,14,19,26],[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,15,19,24,27] [2,5,9,12,16,21,25] [3,4,8,14,18,20,23] [1,7,11,13,17,22,26] (by decide +kernel)
    (branch394 sh nf)
    (branch395 sh nf)
    (branch396 sh nf)
    (branch397 sh nf)

theorem branch399 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,15,18,22,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,16,20,23,25] [1,4,8,17,21,24,27] [2,9,12,13,15,18,22] [3,6,7,11,14,19,26] (by decide +kernel)
    (branch364 sh nf)
    (branch372 sh nf)
    (branch393 sh nf)
    (branch398 sh nf)

theorem branch400 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,12,15,18,21,26],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,12,17,21,25] [1,6,10,13,18,22,27] [2,5,9,15,19,20,26] [0,7,11,14,16,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,12,17,21,25],[0,7,12,15,18,21,26],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,13,18,22,27],[0,7,12,15,18,21,26],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,15,19,20,26],[0,7,12,15,18,21,26],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,14,16,23,24],[0,7,12,15,18,21,26],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch401 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,9,13,19,23,27],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,11,16,19,22,27] [1,6,10,13,20,21,23] [2,7,12,14,17,18,24] [3,5,8,9,15,25,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,11,16,19,22,27],[1,6,9,13,19,23,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,13,20,21,23],[1,6,9,13,19,23,27],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,12,14,17,18,24],[1,6,9,13,19,23,27],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,8,9,15,25,26],[1,6,9,13,19,23,27],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch402 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,10,14,17,22,25],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,13,15,16,23,25] [1,5,6,18,19,22,27] [2,4,8,11,20,24,26] [3,9,10,12,14,17,21] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,13,15,16,23,25],[2,5,10,14,17,22,25],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,6,18,19,22,27],[2,5,10,14,17,22,25],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,8,11,20,24,26],[2,5,10,14,17,22,25],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,9,10,12,14,17,21],[2,5,10,14,17,22,25],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch403 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,8,11,16,20,24],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,17,19,20,23] [1,5,6,14,21,26,27] [2,8,11,13,15,22,25] [3,4,7,10,16,18,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,12,17,19,20,23],[3,4,8,11,16,20,24],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,6,14,21,26,27],[3,4,8,11,16,20,24],[0,4,11,16,20,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,8,11,13,15,22,25],[3,4,8,11,16,20,24],[0,4,11,16,20,24,27],[3,4,7,12,19,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,7,10,16,18,24],[0,4,11,16,20,24,27]] (by decide +kernel)) (by decide +kernel))

theorem branch404 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,11,16,20,24,27],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,12,15,18,21,26] [1,6,9,13,19,23,27] [2,5,10,14,17,22,25] [3,4,8,11,16,20,24] (by decide +kernel)
    (branch400 sh nf)
    (branch401 sh nf)
    (branch402 sh nf)
    (branch403 sh nf)

theorem branch405 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,12,14,16,19,23],[1,6,9,13,19,23,26],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,11,16,21,25,26] [1,4,12,15,19,24,27] [2,8,9,13,14,18,23] [3,6,7,10,17,20,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch406 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,9,11,15,17,21],[1,6,9,13,19,23,26],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,9,15,18,23,25] [1,6,12,16,17,20,22] [2,4,11,14,19,21,27] [3,5,7,10,13,24,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch407 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,6,10,20,25,27],[1,6,9,13,19,23,26],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,15,19,23,26] [1,7,9,12,16,22,27] [2,5,10,14,18,20,24] [3,4,8,13,17,21,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,11,15,19,23,26],[2,4,6,10,20,25,27],[1,6,9,13,19,23,26],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,10,14,18,20,24],[2,4,6,10,20,25,27],[1,6,9,13,19,23,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,13,17,21,25],[2,4,6,10,20,25,27],[1,6,9,13,19,23,26],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch408 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,13,18,22,24,26],[1,6,9,13,19,23,26],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,13,15,18,21,22] [0,4,9,16,20,24,25] [2,5,8,10,17,26,27] [3,7,11,12,14,19,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,9,16,20,24,25],[1,6,9,13,19,23,26],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch409 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,9,13,19,23,26],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,8,12,14,16,19,23] [5,7,9,11,15,17,21] [2,4,6,10,20,25,27] [0,3,13,18,22,24,26] (by decide +kernel)
    (branch405 sh nf)
    (branch406 sh nf)
    (branch407 sh nf)
    (branch408 sh nf)

theorem branch410 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,11,14,17,20,25],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,13,15,18,21,22] [1,4,9,16,20,25,26] [2,5,8,10,17,24,27] [3,7,11,12,14,19,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,13,15,18,21,22],[1,6,11,14,17,20,25],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch411 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,12,16,20,23,26],[4,7,9,13,15,18,21],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[1,4,12,16,20,23,26],[4,7,9,13,15,18,21],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[1,4,12,16,20,23,26],[4,7,9,13,15,18,21],[2,5,8,15,18,22,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch412 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,10,14,21,27],[4,7,9,13,15,18,21],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,16,19,20,23] [1,4,11,15,25,26,27] [2,5,9,13,14,21,22] [3,6,7,10,17,18,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,12,16,19,20,23],[3,6,8,10,14,21,27],[4,7,9,13,15,18,21],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,13,14,21,22],[3,6,8,10,14,21,27],[4,7,9,13,15,18,21],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,7,10,17,18,24],[3,6,8,10,14,21,27],[4,7,9,13,15,18,21],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))

theorem branch413 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,9,13,15,18,21],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,13,17,18,22,25] [1,4,12,16,20,23,26] [2,7,9,11,15,19,24] [3,6,8,10,14,21,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch411 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch412 sh nf)

theorem branch414 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,9,14,15,16,22],[2,5,8,10,16,23,26],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,10,15,19,21,27],[3,8,9,14,15,16,22],[2,5,8,10,16,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,12,16,22,24],[3,8,9,14,15,16,22],[0,7,12,16,20,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch415 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,10,16,23,26],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,11,19,21,23,24] [1,6,7,12,20,25,26] [2,4,10,13,17,18,27] [3,8,9,14,15,16,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch414 sh nf)

theorem branch416 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,8,11,12,15,18,22],[0,3,12,19,22,24,27],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[4,8,11,12,15,18,22],[0,3,12,19,22,24,27],[2,5,8,15,18,22,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[4,8,11,12,15,18,22],[0,3,12,19,22,24,27],[2,5,8,15,18,22,25],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch417 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,12,19,22,24,27],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,16,20,23,26] [1,6,7,13,19,24,27] [2,3,9,14,17,21,25] [4,8,11,12,15,18,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,16,20,23,26],[0,3,12,19,22,24,27],[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch416 sh nf)

theorem branch418 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,15,18,22,25],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,11,14,17,20,25] [4,7,9,13,15,18,21] [2,5,8,10,16,23,26] [0,3,12,19,22,24,27] (by decide +kernel)
    (branch410 sh nf)
    (branch413 sh nf)
    (branch415 sh nf)
    (branch417 sh nf)

theorem branch419 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,12,16,18,22,26],[3,7,10,12,14,17,21],[3,4,7,12,19,24,27],[0,7,12,16,20,24,27],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,9,15,18,22,25] [3,4,7,12,16,21,24] [2,5,10,13,19,23,26] [1,6,11,14,17,20,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,9,15,18,22,25],[0,6,12,16,18,22,26],[3,7,10,12,14,17,21],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,7,12,16,21,24],[0,6,12,16,18,22,26],[3,7,10,12,14,17,21],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,10,13,19,23,26],[0,6,12,16,18,22,26],[3,7,10,12,14,17,21],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,11,14,17,20,27],[0,6,12,16,18,22,26],[3,7,10,12,14,17,21],[3,4,7,12,19,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

end EMC.General.Mixed
