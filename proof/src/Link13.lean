import Link12

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch546 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,14,18,24,26],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,13,16,23,26,27] [1,6,11,14,17,20,25] [2,4,7,12,18,22,24] [3,5,9,10,15,19,21] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,11,14,17,20,25],[2,4,8,14,18,24,26],[3,5,7,11,14,19,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,12,18,22,24],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,9,10,15,19,21],[2,4,8,14,18,24,26],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))

theorem branch547 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,11,12,15,21,24,26],[3,6,9,11,15,16,20],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,13,17,23,27],[0,11,12,15,21,24,26],[3,6,9,11,15,16,20],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,14,18,21,25],[0,11,12,15,21,24,26],[3,6,9,11,15,16,20],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[3,5,7,11,14,19,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,16,22,24],[0,11,12,15,21,24,26],[3,6,9,11,15,16,20],[3,5,7,11,14,19,25]] (by decide +kernel)) (by decide +kernel))

theorem branch548 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,11,15,16,20],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,11,12,15,21,24,26] [1,5,9,13,20,25,27] [2,6,8,14,17,18,23] [3,4,7,10,16,19,22] (by decide +kernel)
    (branch547 sh nf)
    (fun h => finish sh (shorten h [[1,5,9,13,20,25,27],[3,6,9,11,15,16,20],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,14,17,18,23],[3,6,9,11,15,16,20],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,7,10,16,19,22],[3,6,9,11,15,16,20],[3,5,7,11,14,19,25],[1,6,11,15,19,23,26]] (by decide +kernel)) (by decide +kernel))

theorem branch549 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,11,14,19,25],[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,12,19,22,25,27] [1,7,10,13,17,21,23] [2,4,8,14,18,24,26] [3,6,9,11,15,16,20] (by decide +kernel)
    (branch544 sh nf)
    (branch545 sh nf)
    (branch546 sh nf)
    (branch548 sh nf)

theorem branch550 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,11,15,19,23,26],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,16,20,22,24,27] [1,4,10,13,17,21,26] [2,6,8,12,15,18,23] [3,5,7,11,14,19,25] (by decide +kernel)
    (branch531 sh nf)
    (branch535 sh nf)
    (branch542 sh nf)
    (branch549 sh nf)

theorem branch551 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,9,16,22,25,27],[0,6,13,15,19,23,26],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,11,12,14,17,21,23] [1,8,13,15,16,18,24] [2,4,6,10,19,20,27] [3,5,7,9,22,25,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,11,12,14,17,21,23],[0,4,9,16,22,25,27],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,8,13,15,16,18,24],[0,4,9,16,22,25,27],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,6,10,19,20,27],[0,4,9,16,22,25,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,7,9,22,25,26],[0,4,9,16,22,25,27],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch552 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,11,14,17,20,23],[0,6,13,15,19,23,26],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,8,11,18,21,25] [5,6,10,12,13,15,24] [0,3,14,16,19,23,27] [1,4,9,17,20,22,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,7,8,11,18,21,25],[1,7,11,14,17,20,23],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[5,6,10,12,13,15,24],[1,7,11,14,17,20,23],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,3,14,16,19,23,27],[1,7,11,14,17,20,23],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,17,20,22,26],[1,7,11,14,17,20,23],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch553 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,10,16,20,24,27],[2,8,12,13,15,18,21],[0,6,13,15,19,23,26],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,9,12,16,21,27],[0,6,10,16,20,24,27],[2,8,12,13,15,18,21],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[2,8,12,13,15,18,21],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,11,13,17,22,26],[0,6,10,16,20,24,27],[2,8,12,13,15,18,21],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,14,19,20,24],[0,6,10,16,20,24,27],[2,8,12,13,15,18,21],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch554 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,11,14,18,21,25],[2,8,12,13,15,18,21],[0,6,13,15,19,23,26],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,7,15,21,25,26] [0,11,12,13,14,17,20] [2,6,8,10,16,18,22] [1,5,9,19,23,24,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,7,15,21,25,26],[1,7,11,14,18,21,25],[2,8,12,13,15,18,21],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,11,12,13,14,17,20],[1,7,11,14,18,21,25],[2,8,12,13,15,18,21],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,10,16,18,22],[1,7,11,14,18,21,25],[0,6,13,15,19,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,19,23,24,27],[1,7,11,14,18,21,25],[2,8,12,13,15,18,21],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch555 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,8,12,13,15,18,21],[0,6,13,15,19,23,26],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,9,12,17,19,26] [0,6,10,16,20,24,27] [3,5,8,13,15,22,23] [1,7,11,14,18,21,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,4,9,12,17,19,26],[2,8,12,13,15,18,21],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch553 sh nf)
    (fun h => finish sh (shorten h [[3,5,8,13,15,22,23],[2,8,12,13,15,18,21],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch554 sh nf)

theorem branch556 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,6,10,19,24,26],[0,6,13,15,19,23,26],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,8,11,17,19,25] [5,6,10,12,13,15,23] [0,3,14,16,21,24,27] [1,4,9,18,20,22,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,7,8,11,17,19,25],[3,5,6,10,19,24,26],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[5,6,10,12,13,15,23],[3,5,6,10,19,24,26],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,3,14,16,21,24,27],[3,5,6,10,19,24,26],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,18,20,22,26],[3,5,6,10,19,24,26],[0,6,13,15,19,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch557 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,13,15,19,23,26],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,9,16,22,25,27] [1,7,11,14,17,20,23] [2,8,12,13,15,18,21] [3,5,6,10,19,24,26] (by decide +kernel)
    (branch551 sh nf)
    (branch552 sh nf)
    (branch555 sh nf)
    (branch556 sh nf)

theorem branch558 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,12,16,19,22,25],[1,3,12,16,20,24,27],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,9,16,20,23,26] [1,7,10,13,15,24,27] [2,6,12,14,17,18,21] [3,4,8,11,19,22,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,9,16,20,23,26],[0,6,12,16,19,22,25],[1,3,12,16,20,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,15,24,27],[0,6,12,16,19,22,25],[1,3,12,16,20,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,12,14,17,18,21],[0,6,12,16,19,22,25],[1,3,12,16,20,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,11,19,22,25],[0,6,12,16,19,22,25],[1,3,12,16,20,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch559 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,15,18,23,26],[1,3,12,16,20,24,27],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,3,11,17,21,26,27] [1,4,8,12,20,24,25] [5,6,9,13,15,18,23] [2,7,10,14,16,19,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,3,11,17,21,26,27],[1,5,8,15,18,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch560 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,9,19,23,25,26],[2,4,7,11,20,24,27],[1,3,12,16,20,24,27],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[2,4,7,11,20,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,5,9,19,23,25,26],[2,4,7,11,20,24,27],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch561 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,11,20,24,27],[1,3,12,16,20,24,27],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,8,11,13,17,22,24] [0,5,9,19,23,25,26] [4,6,7,12,14,16,27] [2,3,10,15,18,20,21] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch560 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch562 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,7,11,20,25,27],[3,9,10,13,14,17,21],[1,3,12,16,20,24,27],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[3,4,7,11,20,25,27],[3,9,10,13,14,17,21],[1,3,12,16,20,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[3,4,7,11,20,25,27],[3,9,10,13,14,17,21],[1,3,12,16,20,24,27],[0,9,13,17,21,24,27],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch563 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,9,10,13,14,17,21],[1,3,12,16,20,24,27],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,15,18,22,24] [1,6,10,14,17,21,26] [2,5,9,13,16,19,23] [3,4,7,11,20,25,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,12,15,18,22,24],[3,9,10,13,14,17,21],[1,3,12,16,20,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch562 sh nf)

theorem branch564 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,12,16,20,24,27],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,12,16,19,22,25] [1,5,8,15,18,23,26] [2,4,7,11,20,24,27] [3,9,10,13,14,17,21] (by decide +kernel)
    (branch558 sh nf)
    (branch559 sh nf)
    (branch561 sh nf)
    (branch563 sh nf)

theorem branch565 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,8,10,12,14,16,22],[2,5,8,10,17,21,25],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,16,19,20,23] [1,4,11,15,25,26,27] [2,5,9,13,14,21,22] [3,6,7,10,17,18,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,12,16,19,20,23],[4,8,10,12,14,16,22],[2,5,8,10,17,21,25],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch566 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,10,17,21,25],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,7,18,23,25,27] [1,3,11,17,20,24,26] [2,6,9,13,15,19,21] [4,8,10,12,14,16,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch565 sh nf)

theorem branch567 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,12,14,18,21,24],[4,7,9,11,14,18,22],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,17,22,23,25] [1,7,10,12,19,24,26] [2,5,9,14,15,20,21] [3,4,8,13,16,18,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,11,17,22,23,25],[0,9,12,14,18,21,24],[4,7,9,11,14,18,22],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,12,19,24,26],[0,9,12,14,18,21,24],[4,7,9,11,14,18,22],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,15,20,21],[0,9,12,14,18,21,24],[4,7,9,11,14,18,22],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,13,16,18,27],[0,9,12,14,18,21,24],[4,7,9,11,14,18,22],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch568 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,9,10,14,16,17,22],[1,6,11,15,19,22,26],[4,7,9,11,14,18,22],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[1,9,10,14,16,17,22],[4,7,9,11,14,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[1,9,10,14,16,17,22],[4,7,9,11,14,18,22],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch569 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,11,15,19,22,26],[4,7,9,11,14,18,22],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,15,18,20,23,25] [1,9,10,14,16,17,22] [2,7,8,12,13,21,27] [3,5,6,11,19,24,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch568 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch570 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,13,16,20,25],[4,7,9,11,14,18,22],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,13,14,15,23,25] [1,6,11,17,19,24,26] [2,5,8,12,16,18,22] [3,4,7,10,20,21,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,13,14,15,23,25],[2,5,8,13,16,20,25],[4,7,9,11,14,18,22],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,12,16,18,22],[4,7,9,11,14,18,22],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch571 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,7,10,17,23,27],[4,7,9,11,14,18,22],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,18,19,21,27] [1,4,10,16,24,25,26] [2,6,8,13,17,20,23] [3,5,9,12,14,15,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,11,18,19,21,27],[3,4,7,10,17,23,27],[4,7,9,11,14,18,22],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,9,12,14,15,22],[3,4,7,10,17,23,27],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch572 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,9,11,14,18,22],[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,14,18,21,24] [1,6,11,15,19,22,26] [2,5,8,13,16,20,25] [3,4,7,10,17,23,27] (by decide +kernel)
    (branch567 sh nf)
    (branch569 sh nf)
    (branch570 sh nf)
    (branch571 sh nf)

theorem branch573 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,13,17,21,24,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,13,15,19,23,26] [1,3,12,16,20,24,27] [2,5,8,10,17,21,25] [4,7,9,11,14,18,22] (by decide +kernel)
    (branch557 sh nf)
    (branch564 sh nf)
    (branch566 sh nf)
    (branch572 sh nf)

theorem branch574 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,13,15,19,22,25],[1,8,11,14,16,19,23],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,11,15,23,24,27] [1,4,8,17,19,21,26] [2,9,10,12,13,16,18] [3,6,7,14,20,22,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,11,15,23,24,27],[0,6,13,15,19,22,25],[1,8,11,14,16,19,23],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,8,17,19,21,26],[0,6,13,15,19,22,25],[1,8,11,14,16,19,23],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,9,10,12,13,16,18],[0,6,13,15,19,22,25],[1,8,11,14,16,19,23],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,7,14,20,22,25],[0,6,13,15,19,22,25],[1,8,11,14,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch575 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,11,18,23,26],[1,8,11,14,16,19,23],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,11,12,16,24,25] [2,5,7,15,18,23,27] [1,3,6,17,19,20,26] [4,8,10,13,14,21,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,11,12,16,24,25],[2,5,8,11,18,23,26],[1,8,11,14,16,19,23],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,3,6,17,19,20,26],[2,5,8,11,18,23,26],[1,8,11,14,16,19,23],[0,9,14,17,21,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch576 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,9,10,12,14,17,21],[1,8,11,14,16,19,23],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,12,17,21,24,25] [1,4,9,14,20,26,27] [2,7,10,11,15,19,23] [3,6,8,13,16,18,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,12,17,21,24,25],[3,9,10,12,14,17,21],[1,8,11,14,16,19,23],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch577 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,11,14,16,19,23],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,13,15,19,22,25] [1,4,7,16,20,24,27] [2,5,8,11,18,23,26] [3,9,10,12,14,17,21] (by decide +kernel)
    (branch574 sh nf)
    (fun h => finish sh (shorten h [[1,4,7,16,20,24,27],[1,8,11,14,16,19,23],[0,9,14,17,21,24,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch575 sh nf)
    (branch576 sh nf)

theorem branch578 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,13,17,20,24,27],[4,7,9,13,15,17,21],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,11,12,14,17,21,23] [1,8,13,15,16,18,24] [2,4,6,10,19,20,27] [3,5,7,9,22,25,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,11,12,14,17,21,23],[0,4,13,17,20,24,27],[4,7,9,13,15,17,21],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,8,13,15,16,18,24],[0,4,13,17,20,24,27],[4,7,9,13,15,17,21],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,6,10,19,20,27],[0,4,13,17,20,24,27],[4,7,9,13,15,17,21],[1,6,12,16,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,7,9,22,25,26],[0,4,13,17,20,24,27],[4,7,9,13,15,17,21],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch579 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,9,10,14,16,19,23],[4,7,9,13,15,17,21],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,14,16,20,24,26] [1,4,12,13,17,23,25] [2,7,9,11,15,18,27] [3,6,8,10,19,21,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,14,16,20,24,26],[1,9,10,14,16,19,23],[4,7,9,13,15,17,21],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,12,13,17,23,25],[1,9,10,14,16,19,23],[4,7,9,13,15,17,21],[0,9,14,17,21,24,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch580 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,12,15,21,25],[4,7,9,13,15,17,21],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[2,6,8,12,15,21,25],[4,7,9,13,15,17,21],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[2,6,8,12,15,21,25],[4,7,9,13,15,17,21],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[2,6,8,12,15,21,25],[4,7,9,13,15,17,21],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch581 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,11,18,22,26],[4,7,9,13,15,17,21],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,13,17,19,25,26] [1,4,12,15,20,22,24] [2,8,10,11,14,21,23] [3,5,7,9,16,18,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,13,17,19,25,26],[3,5,7,11,18,22,26],[4,7,9,13,15,17,21],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,12,15,20,22,24],[3,5,7,11,18,22,26],[4,7,9,13,15,17,21],[0,9,14,17,21,24,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,7,9,16,18,27],[4,7,9,13,15,17,21],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch582 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,9,13,15,17,21],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,13,17,20,24,27] [1,9,10,14,16,19,23] [2,6,8,12,15,21,25] [3,5,7,11,18,22,26] (by decide +kernel)
    (branch578 sh nf)
    (branch579 sh nf)
    (branch580 sh nf)
    (branch581 sh nf)

theorem branch583 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,11,17,21,25,27],[2,5,6,10,20,24,26],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,13,14,17,20,22] [1,4,8,19,23,24,26] [2,7,12,15,16,18,25] [3,6,9,10,11,21,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,13,14,17,20,22],[2,5,6,10,20,24,26],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,12,15,16,18,25],[0,5,11,17,21,25,27],[2,5,6,10,20,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,9,10,11,21,27],[0,5,11,17,21,25,27],[2,5,6,10,20,24,26],[0,9,14,17,21,24,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch584 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,6,10,20,24,26],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,11,17,21,25,27] [1,3,9,16,20,24,26] [2,7,10,12,15,19,23] [4,6,8,13,14,18,22] (by decide +kernel)
    (branch583 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch585 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,12,15,17,21,23],[0,3,12,18,22,25,27],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,14,18,20,25] [1,7,9,15,19,21,26] [2,5,10,12,16,22,27] [0,6,11,13,17,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,14,18,20,25],[0,9,12,15,17,21,23],[0,3,12,18,22,25,27],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,15,19,21,26],[0,9,12,15,17,21,23],[0,3,12,18,22,25,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,10,12,16,22,27],[0,9,12,15,17,21,23],[0,3,12,18,22,25,27],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,13,17,23,24],[0,9,12,15,17,21,23],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch586 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,7,11,20,24,26],[0,3,12,18,22,25,27],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,7,12,13,16,22,26],[2,5,7,11,20,24,26],[0,3,12,18,22,25,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[2,5,7,11,20,24,26],[0,3,12,18,22,25,27],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[2,5,7,11,20,24,26],[0,3,12,18,22,25,27],[0,9,14,17,21,24,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[2,5,7,11,20,24,26],[0,3,12,18,22,25,27],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch587 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,10,13,14,18,22],[0,3,12,18,22,25,27],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,14,18,20,25] [1,7,9,15,19,21,26] [2,5,10,12,16,22,27] [0,6,11,13,17,23,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,15,19,21,26],[3,8,10,13,14,18,22],[0,3,12,18,22,25,27],[0,9,14,17,21,24,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,13,17,23,24],[3,8,10,13,14,18,22],[0,3,12,18,22,25,27],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

end EMC.General.Mixed
