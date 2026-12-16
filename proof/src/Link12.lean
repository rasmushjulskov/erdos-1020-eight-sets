import Link11

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch504 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,10,12,14,17,22],[2,5,9,12,17,22,26],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,16,19,22,25] [1,5,8,14,17,24,27] [2,6,10,13,15,18,21] [3,4,7,11,20,23,26] (by decide +kernel)
    (branch496 sh nf)
    (branch497 sh nf)
    (branch500 sh nf)
    (branch503 sh nf)

theorem branch505 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,12,16,20,24,27],[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,11,12,14,17,21,23] [1,8,13,15,16,18,24] [2,4,6,10,19,20,27] [3,5,7,9,22,25,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,11,12,14,17,21,23],[0,6,12,16,20,24,27],[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,8,13,15,16,18,24],[0,6,12,16,20,24,27],[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,6,10,19,20,27],[0,6,12,16,20,24,27],[1,3,9,16,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,7,9,22,25,26],[0,6,12,16,20,24,27],[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch506 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,9,11,13,15,17,22],[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,12,18,19,22,26] [1,5,10,13,16,20,25] [2,4,8,14,21,23,24] [3,6,9,11,15,17,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,12,18,19,22,26],[2,9,11,13,15,17,22],[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,16,20,25],[2,9,11,13,15,17,22],[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[0,9,16,20,22,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch507 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,7,10,19,23,26],[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[3,4,7,10,19,23,26],[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[3,4,7,10,19,23,26],[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[0,9,16,20,22,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch508 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,12,16,20,24,27] [1,5,8,14,18,21,25] [2,9,11,13,15,17,22] [3,4,7,10,19,23,26] (by decide +kernel)
    (branch505 sh nf)
    (fun h => finish sh (shorten h [[1,5,8,14,18,21,25],[1,3,9,16,20,24,27],[2,5,9,12,17,22,26],[0,9,16,20,22,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch506 sh nf)
    (branch507 sh nf)

theorem branch509 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,11,13,14,16,20],[2,6,8,11,15,19,25],[2,5,9,12,17,22,26],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[3,8,11,13,14,16,20],[2,6,8,11,15,19,25],[2,5,9,12,17,22,26],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[3,8,11,13,14,16,20],[2,6,8,11,15,19,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[3,8,11,13,14,16,20],[2,6,8,11,15,19,25],[2,5,9,12,17,22,26],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))

theorem branch510 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,11,15,19,25],[2,5,9,12,17,22,26],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,12,15,19,21,22] [1,4,7,17,23,25,27] [2,5,6,9,18,24,26] [3,8,11,13,14,16,20] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch509 sh nf)

theorem branch511 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,12,17,22,26],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,13,18,21,23,26] [5,7,10,12,14,17,22] [1,3,9,16,20,24,27] [2,6,8,11,15,19,25] (by decide +kernel)
    (branch491 sh nf)
    (branch504 sh nf)
    (branch508 sh nf)
    (branch510 sh nf)

theorem branch512 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,12,18,21,24,26],[0,6,12,15,19,22,25],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[1,4,12,18,21,24,26],[1,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[1,4,12,18,21,24,26],[0,6,12,15,19,22,25],[1,6,10,13,16,19,23],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[1,4,12,18,21,24,26],[0,6,12,15,19,22,25],[1,6,10,13,16,19,23],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[1,4,12,18,21,24,26],[0,6,12,15,19,22,25],[1,6,10,13,16,19,23],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch513 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,12,15,19,22,25],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,7,19,23,25,27] [1,4,12,18,21,24,26] [2,6,10,13,15,16,20] [3,8,9,11,14,17,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,7,19,23,25,27],[0,6,12,15,19,22,25],[1,6,10,13,16,19,23],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch512 sh nf)
    (fun h => finish sh (shorten h [[2,6,10,13,15,16,20],[0,6,12,15,19,22,25],[1,6,10,13,16,19,23],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,8,9,11,14,17,22],[0,6,12,15,19,22,25],[1,6,10,13,16,19,23],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch514 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,9,10,12,14,15,21],[1,4,10,16,20,24,27],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,9,14,19,22,26] [1,4,10,15,16,23,27] [2,5,11,13,18,21,25] [3,6,8,12,17,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,9,14,19,22,26],[3,9,10,12,14,15,21],[1,4,10,16,20,24,27],[1,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,10,15,16,23,27],[3,9,10,12,14,15,21],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,13,18,21,25],[3,9,10,12,14,15,21],[1,4,10,16,20,24,27],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,8,12,17,20,24],[3,9,10,12,14,15,21],[1,4,10,16,20,24,27],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27]] (by decide +kernel)) (by decide +kernel))

theorem branch515 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,16,20,24,27],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,13,16,17,23,25] [1,4,6,18,19,22,27] [2,5,8,11,20,24,26] [3,9,10,12,14,15,21] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,13,16,17,23,25],[1,4,10,16,20,24,27],[1,6,10,13,16,19,23],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,6,18,19,22,27],[1,4,10,16,20,24,27],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,11,20,24,26],[1,4,10,16,20,24,27],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch514 sh nf)

theorem branch516 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,12,15,20,24,26],[2,5,8,14,18,23,26],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,19,20,26,27] [1,3,10,12,16,18,25] [5,6,9,11,15,17,22] [2,4,7,13,21,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,14,19,20,26,27],[1,4,12,15,20,24,26],[2,5,8,14,18,23,26],[1,6,10,13,16,19,23],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,3,10,12,16,18,25],[2,5,8,14,18,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[5,6,9,11,15,17,22],[1,4,12,15,20,24,26],[2,5,8,14,18,23,26],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,13,21,23,24],[1,4,12,15,20,24,26],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch517 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,14,18,23,26],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,16,21,23,27] [1,4,12,15,20,24,26] [3,5,8,10,17,19,25] [2,6,9,13,14,18,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,11,16,21,23,27],[2,5,8,14,18,23,26],[1,6,10,13,16,19,23],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch516 sh nf)
    (fun h => finish sh (shorten h [[3,5,8,10,17,19,25],[2,5,8,14,18,23,26],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,9,13,14,18,22],[2,5,8,14,18,23,26],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch518 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,11,13,17,21],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,9,13,19,22,27] [3,4,10,14,16,23,26] [1,6,8,12,17,20,24] [0,7,11,15,18,21,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,5,9,13,19,22,27],[3,7,9,11,13,17,21],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,10,14,16,23,26],[3,7,9,11,13,17,21],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,8,12,17,20,24],[3,7,9,11,13,17,21],[1,6,10,13,16,19,23],[0,9,16,20,22,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,15,18,21,25],[3,7,9,11,13,17,21],[1,6,10,13,16,19,23]] (by decide +kernel)) (by decide +kernel))

theorem branch519 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,13,16,19,23],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,12,15,19,22,25] [1,4,10,16,20,24,27] [2,5,8,14,18,23,26] [3,7,9,11,13,17,21] (by decide +kernel)
    (branch513 sh nf)
    (branch515 sh nf)
    (branch517 sh nf)
    (branch518 sh nf)

theorem branch520 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,8,16,18,23,26],[0,3,12,18,22,25,27],[0,7,11,14,18,21,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,13,17,23,27],[0,6,8,16,18,23,26],[0,3,12,18,22,25,27],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,14,18,21,25],[0,6,8,16,18,23,26],[0,3,12,18,22,25,27],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[0,6,8,16,18,23,26],[0,3,12,18,22,25,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,16,22,24],[0,6,8,16,18,23,26],[0,3,12,18,22,25,27],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch521 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,9,11,12,15,17,20],[0,3,12,18,22,25,27],[0,7,11,14,18,21,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,9,11,12,15,17,20],[0,3,12,18,22,25,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[3,9,11,12,15,17,20],[0,3,12,18,22,25,27],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[3,9,11,12,15,17,20],[0,3,12,18,22,25,27],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[3,9,11,12,15,17,20],[0,3,12,18,22,25,27],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch522 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,12,18,22,25,27],[0,7,11,14,18,21,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,8,16,18,23,26] [1,5,7,14,22,24,27] [2,4,10,13,19,21,25] [3,9,11,12,15,17,20] (by decide +kernel)
    (branch520 sh nf)
    (fun h => finish sh (shorten h [[1,5,7,14,22,24,27],[0,3,12,18,22,25,27],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,10,13,19,21,25],[0,3,12,18,22,25,27],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch521 sh nf)

theorem branch523 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,13,15,19,23],[0,7,11,14,18,21,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,11,13,19,22,26] [1,6,8,15,16,21,25] [0,7,9,12,17,20,24] [2,5,10,14,18,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,11,13,19,22,26],[1,6,10,13,15,19,23],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,8,15,16,21,25],[1,6,10,13,15,19,23],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,17,20,24],[1,6,10,13,15,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,10,14,18,23,27],[1,6,10,13,15,19,23],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch524 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,11,16,20,23,27],[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,10,15,19,23,25] [2,7,8,14,17,20,24] [0,6,11,13,16,22,26] [3,4,9,12,18,21,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,5,10,15,19,23,25],[2,4,11,16,20,23,27],[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,8,14,17,20,24],[2,4,11,16,20,23,27],[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,13,16,22,26],[2,4,11,16,20,23,27],[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,12,18,21,27],[2,4,11,16,20,23,27],[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch525 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,14,19,22,26],[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,11,13,17,22,25] [0,6,10,15,19,23,26] [3,4,8,14,18,21,24] [1,7,9,12,16,20,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,5,11,13,17,22,25],[3,5,8,14,19,22,26],[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,15,19,23,26],[3,5,8,14,19,22,26],[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,14,18,21,24],[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,12,16,20,27],[3,5,8,14,19,22,26],[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch526 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,11,16,20,23,27] [3,5,8,14,19,22,26] [0,6,10,13,17,21,24] [1,7,9,12,15,18,25] (by decide +kernel)
    (branch524 sh nf)
    (branch525 sh nf)
    (fun h => finish sh (shorten h [[0,6,10,13,17,21,24],[5,7,9,11,14,17,21],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,12,15,18,25],[5,7,9,11,14,17,21],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch527 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,8,10,12,14,18,20],[2,4,8,16,20,24,26],[0,7,11,14,18,21,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,13,17,23,27],[5,8,10,12,14,18,20],[2,4,8,16,20,24,26],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,14,18,21,25],[5,8,10,12,14,18,20],[2,4,8,16,20,24,26],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[5,8,10,12,14,18,20],[2,4,8,16,20,24,26],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,16,22,24],[5,8,10,12,14,18,20],[2,4,8,16,20,24,26],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch528 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,13,19,21,24,26],[2,4,8,16,20,24,26],[0,7,11,14,18,21,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,13,17,23,27],[0,3,13,19,21,24,26],[2,4,8,16,20,24,26],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,14,18,21,25],[0,3,13,19,21,24,26],[2,4,8,16,20,24,26],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[0,3,13,19,21,24,26],[2,4,8,16,20,24,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,16,22,24],[0,3,13,19,21,24,26],[2,4,8,16,20,24,26],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch529 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,16,20,24,26],[0,7,11,14,18,21,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [5,8,10,12,14,18,20] [0,3,13,19,21,24,26] [2,4,7,15,16,23,25] [1,6,9,11,17,22,27] (by decide +kernel)
    (branch527 sh nf)
    (branch528 sh nf)
    (fun h => finish sh (shorten h [[2,4,7,15,16,23,25],[0,7,11,14,18,21,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,9,11,17,22,27],[2,4,8,16,20,24,26],[0,7,11,14,18,21,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch530 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,14,18,21,25],[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,3,12,18,22,25,27] [1,6,10,13,15,19,23] [5,7,9,11,14,17,21] [2,4,8,16,20,24,26] (by decide +kernel)
    (branch522 sh nf)
    (branch523 sh nf)
    (branch526 sh nf)
    (branch529 sh nf)

theorem branch531 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,16,20,22,24,27],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,15,20,24,27] [2,5,9,12,17,22,26] [1,6,10,13,16,19,23] [0,7,11,14,18,21,25] (by decide +kernel)
    (branch486 sh nf)
    (branch511 sh nf)
    (branch519 sh nf)
    (branch530 sh nf)

theorem branch532 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,14,16,20,23,27],[1,4,10,13,17,21,26],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,13,15,16,22,25] [1,4,6,18,19,23,27] [2,5,8,11,20,24,26] [3,9,10,12,14,17,21] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,13,15,16,22,25],[1,4,10,13,17,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,6,18,19,23,27],[0,9,14,16,20,23,27],[1,4,10,13,17,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,11,20,24,26],[0,9,14,16,20,23,27],[1,4,10,13,17,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,9,10,12,14,17,21],[0,9,14,16,20,23,27],[1,4,10,13,17,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch533 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,7,12,19,22,25],[1,4,10,13,17,21,26],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,3,9,14,16,24,25] [4,6,8,15,17,19,21] [5,7,10,11,12,13,20] [0,1,18,22,23,26,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,3,9,14,16,24,25],[2,5,7,12,19,22,25],[1,4,10,13,17,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[4,6,8,15,17,19,21],[2,5,7,12,19,22,25],[1,4,10,13,17,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[5,7,10,11,12,13,20],[2,5,7,12,19,22,25],[1,4,10,13,17,21,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,1,18,22,23,26,27],[2,5,7,12,19,22,25],[1,4,10,13,17,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch534 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,10,13,15,17,21],[1,4,10,13,17,21,26],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,13,14,16,21,22,23] [1,4,8,17,19,24,27] [2,5,9,10,12,15,20] [3,6,7,11,18,25,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,13,14,16,21,22,23],[3,6,10,13,15,17,21],[1,4,10,13,17,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,8,17,19,24,27],[3,6,10,13,15,17,21],[1,4,10,13,17,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,10,12,15,20],[1,4,10,13,17,21,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,7,11,18,25,26],[3,6,10,13,15,17,21],[1,4,10,13,17,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch535 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,13,17,21,26],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,14,16,20,23,27] [1,4,8,11,18,24,26] [2,5,7,12,19,22,25] [3,6,10,13,15,17,21] (by decide +kernel)
    (branch532 sh nf)
    (fun h => finish sh (shorten h [[1,4,8,11,18,24,26],[1,4,10,13,17,21,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch533 sh nf)
    (branch534 sh nf)

theorem branch536 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,10,14,18,23,24],[0,8,12,16,20,24,27],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,13,17,23,27],[0,8,12,16,20,24,27],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,14,18,21,25],[3,4,10,14,18,23,24],[0,8,12,16,20,24,27],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[2,6,8,12,15,18,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,16,22,24],[3,4,10,14,18,23,24],[0,8,12,16,20,24,27],[2,6,8,12,15,18,23]] (by decide +kernel)) (by decide +kernel))

theorem branch537 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,16,20,24,27],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,15,17,20,26] [1,6,8,13,16,21,25] [2,5,9,12,19,22,27] [3,4,10,14,18,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,11,15,17,20,26],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,8,13,16,21,25],[0,8,12,16,20,24,27],[2,6,8,12,15,18,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,12,19,22,27],[0,8,12,16,20,24,27],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (branch536 sh nf)

theorem branch538 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,14,18,22,25],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,16,19,21,25,26] [1,6,10,11,12,20,27] [2,4,9,14,17,18,24] [3,5,7,13,15,22,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,16,19,21,25,26],[1,5,10,14,18,22,25],[2,6,8,12,15,18,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,11,12,20,27],[1,5,10,14,18,22,25],[2,6,8,12,15,18,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,9,14,17,18,24],[1,5,10,14,18,22,25],[2,6,8,12,15,18,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,7,13,15,22,23],[1,5,10,14,18,22,25],[2,6,8,12,15,18,23]] (by decide +kernel)) (by decide +kernel))

theorem branch539 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,15,17,22,27],[2,4,9,15,19,23,26],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,15,16,19,20,24] [1,7,13,14,22,23,25] [2,4,11,12,18,21,27] [3,5,6,8,10,17,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,15,16,19,20,24],[1,5,9,15,17,22,27],[2,6,8,12,15,18,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,13,14,22,23,25],[1,5,9,15,17,22,27],[2,4,9,15,19,23,26],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,11,12,18,21,27],[1,5,9,15,17,22,27],[2,4,9,15,19,23,26],[2,6,8,12,15,18,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,6,8,10,17,26],[1,5,9,15,17,22,27],[2,6,8,12,15,18,23]] (by decide +kernel)) (by decide +kernel))

theorem branch540 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,15,19,23,26],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,7,14,19,21,24] [1,5,9,15,17,22,27] [3,6,8,10,13,18,25] [0,11,12,16,20,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,4,7,14,19,21,24],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (branch539 sh nf)
    (fun h => finish sh (shorten h [[3,6,8,10,13,18,25],[2,4,9,15,19,23,26],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,11,12,16,20,23,26],[2,4,9,15,19,23,26],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))

theorem branch541 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,7,11,13,17,21],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,9,15,18,23,24] [0,6,10,12,19,21,26] [1,7,8,14,17,20,25] [3,4,11,13,16,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,5,9,15,18,23,24],[3,6,7,11,13,17,21],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,12,19,21,26],[3,6,7,11,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,8,14,17,20,25],[3,6,7,11,13,17,21],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,13,16,22,27],[3,6,7,11,13,17,21],[2,6,8,12,15,18,23],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))

theorem branch542 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,12,15,18,23],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,16,20,24,27] [1,5,10,14,18,22,25] [2,4,9,15,19,23,26] [3,6,7,11,13,17,21] (by decide +kernel)
    (branch537 sh nf)
    (branch538 sh nf)
    (branch540 sh nf)
    (branch541 sh nf)

theorem branch543 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,14,18,22,26],[0,5,12,19,22,25,27],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,10,15,19,21,27],[2,5,9,14,18,22,26],[3,5,7,11,14,19,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,12,16,22,24],[3,5,7,11,14,19,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch544 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,12,19,22,25,27],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,16,19,20,25] [1,7,11,13,17,21,24] [2,5,9,14,18,22,26] [3,4,6,10,15,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch543 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch545 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,10,13,17,21,23],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,9,11,15,22,23] [2,3,10,13,19,25,26] [4,6,8,12,14,17,21] [0,7,16,18,20,24,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,5,9,11,15,22,23],[3,5,7,11,14,19,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,3,10,13,19,25,26],[1,7,10,13,17,21,23],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

end EMC.General.Mixed
