import Link13

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch588 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,12,18,22,25,27],[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,15,17,21,23] [1,4,6,16,19,25,27] [2,5,7,11,20,24,26] [3,8,10,13,14,18,22] (by decide +kernel)
    (branch585 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch586 sh nf)
    (branch587 sh nf)

theorem branch589 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,14,17,21,24,26],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,8,11,14,16,19,23] [4,7,9,13,15,17,21] [2,5,6,10,20,24,26] [0,3,12,18,22,25,27] (by decide +kernel)
    (branch577 sh nf)
    (branch582 sh nf)
    (branch584 sh nf)
    (branch588 sh nf)

theorem branch590 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,15,20,22,24,27],[1,4,7,13,20,25,27],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,12,16,20,24,27] [1,5,10,13,17,22,26] [2,6,9,11,15,23,25] [3,4,8,14,18,19,21] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,17,22,26],[0,6,15,20,22,24,27],[1,4,7,13,20,25,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch591 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,10,13,16,19,21],[1,4,7,13,20,25,27],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,13,14,16,18,20,25] [1,6,10,15,19,21,23] [2,4,5,9,22,24,26] [3,7,8,11,12,17,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,13,14,16,18,20,25],[2,7,10,13,16,19,21],[1,4,7,13,20,25,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,19,21,23],[2,7,10,13,16,19,21],[1,4,7,13,20,25,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,5,9,22,24,26],[2,7,10,13,16,19,21],[1,4,7,13,20,25,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,7,8,11,12,17,27],[2,7,10,13,16,19,21],[1,4,7,13,20,25,27],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch592 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,7,13,20,25,27],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,15,20,22,24,27] [1,4,8,12,17,23,26] [2,7,10,13,16,19,21] [3,5,9,11,14,18,25] (by decide +kernel)
    (branch590 sh nf)
    (fun h => finish sh (shorten h [[1,4,8,12,17,23,26],[1,4,7,13,20,25,27],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch591 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch593 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,7,12,16,22,26],[2,6,10,12,15,18,22],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,7,12,13,16,22,26],[2,5,7,12,16,22,26],[2,6,10,12,15,18,22],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[2,5,7,12,16,22,26],[2,6,10,12,15,18,22],[1,6,12,16,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[2,5,7,12,16,22,26],[2,6,10,12,15,18,22],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch594 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,14,19,25],[2,6,10,12,15,18,22],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[3,6,8,11,14,19,25],[2,6,10,12,15,18,22],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[3,6,8,11,14,19,25],[2,6,10,12,15,18,22],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch595 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,13,17,21,23,27],[2,6,10,12,15,18,22],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,14,18,19,20,25] [1,5,11,16,17,22,26] [2,8,9,10,12,15,27] [3,4,7,13,21,23,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,11,16,17,22,26],[0,9,13,17,21,23,27],[2,6,10,12,15,18,22],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch596 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,12,15,18,22],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,7,12,16,22,26] [1,4,10,15,18,20,24] [3,6,8,11,14,19,25] [0,9,13,17,21,23,27] (by decide +kernel)
    (branch593 sh nf)
    (fun h => finish sh (shorten h [[1,4,10,15,18,20,24],[2,6,10,12,15,18,22],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (branch594 sh nf)
    (branch595 sh nf)

theorem branch597 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,13,18,22,24,26],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,12,15,19,21,22] [1,4,6,17,24,26,27] [2,5,7,9,20,23,25] [3,8,11,13,14,16,18] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,10,12,15,19,21,22],[0,8,13,18,22,24,26],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,6,17,24,26,27],[0,8,13,18,22,24,26],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,7,9,20,23,25],[0,8,13,18,22,24,26],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,8,11,13,14,16,18],[0,8,13,18,22,24,26],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch598 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,15,17,21,25],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,19,20,24,25,27] [1,5,11,13,15,21,26] [2,4,7,10,16,17,22] [3,8,9,12,14,18,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,19,20,24,25,27],[1,5,10,15,17,21,25],[3,5,8,11,16,19,23],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,11,13,15,21,26],[3,5,8,11,16,19,23],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,10,16,17,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,8,9,12,14,18,23],[1,5,10,15,17,21,25],[3,5,8,11,16,19,23],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch599 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,9,12,14,16,20],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,17,19,24,25] [1,8,10,14,15,22,26] [2,6,7,13,16,21,27] [3,4,5,11,18,20,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,12,17,19,24,25],[4,7,9,12,14,16,20],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,8,10,14,15,22,26],[4,7,9,12,14,16,20],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,7,13,16,21,27],[4,7,9,12,14,16,20],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,5,11,18,20,23],[4,7,9,12,14,16,20],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch600 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,13,18,22,24,26] [1,5,10,15,17,21,25] [2,3,6,11,19,23,27] [4,7,9,12,14,16,20] (by decide +kernel)
    (branch597 sh nf)
    (branch598 sh nf)
    (fun h => finish sh (shorten h [[2,3,6,11,19,23,27],[3,5,8,11,16,19,23],[1,6,12,16,20,23,26],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (branch599 sh nf)

theorem branch601 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,12,16,20,23,26],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,14,17,21,24,26] [1,4,7,13,20,25,27] [2,6,10,12,15,18,22] [3,5,8,11,16,19,23] (by decide +kernel)
    (branch589 sh nf)
    (branch592 sh nf)
    (branch596 sh nf)
    (branch600 sh nf)

theorem branch602 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,10,15,19,25],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,19,23,24,27] [1,4,13,16,22,25,26] [3,5,9,10,11,17,21] [2,6,7,12,15,18,20] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,14,19,23,24,27],[2,4,8,10,15,19,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,13,16,22,25,26],[2,4,8,10,15,19,25],[3,6,9,12,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,9,10,11,17,21],[2,4,8,10,15,19,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,7,12,15,18,20],[2,4,8,10,15,19,25]] (by decide +kernel)) (by decide +kernel))

theorem branch603 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,9,12,17,20,22,26],[3,5,7,11,14,18,22],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,13,16,17,18,21,22] [1,5,7,14,20,24,26] [2,4,8,11,19,23,25] [3,6,9,10,12,15,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,13,16,17,18,21,22],[1,9,12,17,20,22,26],[3,5,7,11,14,18,22],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,7,14,20,24,26],[3,5,7,11,14,18,22],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,8,11,19,23,25],[1,9,12,17,20,22,26],[3,5,7,11,14,18,22],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,9,10,12,15,27],[1,9,12,17,20,22,26],[3,5,7,11,14,18,22],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch604 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,8,11,13,15,18],[3,5,7,11,14,18,22],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,12,15,22,23,25,26] [1,7,13,16,18,20,21] [2,6,8,9,14,17,24] [3,4,5,10,11,19,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,12,15,22,23,25,26],[3,4,8,11,13,15,18],[3,5,7,11,14,18,22],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,13,16,18,20,21],[3,4,8,11,13,15,18],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,9,14,17,24],[3,4,8,11,13,15,18]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,5,10,11,19,27],[3,4,8,11,13,15,18],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch605 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,11,14,18,22],[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,14,19,23,25,27] [1,9,12,17,20,22,26] [2,5,6,10,16,21,24] [3,4,8,11,13,15,18] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,14,19,23,25,27],[3,5,7,11,14,18,22],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (branch603 sh nf)
    (fun h => finish sh (shorten h [[2,5,6,10,16,21,24],[3,5,7,11,14,18,22],[2,4,9,14,18,22,25]] (by decide +kernel)) (by decide +kernel))
    (branch604 sh nf)

theorem branch606 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,14,18,22,25],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,13,17,21,24,27] [1,6,12,16,20,23,26] [2,4,8,10,15,19,25] [3,5,7,11,14,18,22] (by decide +kernel)
    (branch573 sh nf)
    (branch601 sh nf)
    (branch602 sh nf)
    (branch605 sh nf)

theorem branch607 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,6,12,15,20,22],[0,8,13,17,21,24,27],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,15,16,19,20,24] [1,7,13,14,22,23,25] [2,4,11,12,18,21,27] [3,5,6,8,10,17,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,15,16,19,20,24],[3,4,6,12,15,20,22],[0,8,13,17,21,24,27],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,13,14,22,23,25],[3,4,6,12,15,20,22],[0,8,13,17,21,24,27],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,11,12,18,21,27],[0,8,13,17,21,24,27],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,6,8,10,17,26],[3,4,6,12,15,20,22],[0,8,13,17,21,24,27],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))

theorem branch608 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,13,17,21,24,27],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,11,13,18,24,26] [1,7,10,16,17,21,27] [2,5,9,14,19,23,25] [3,4,6,12,15,20,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,11,13,18,24,26],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,16,17,21,27],[0,8,13,17,21,24,27],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,19,23,25],[0,8,13,17,21,24,27],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (branch607 sh nf)

theorem branch609 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,7,11,17,21,25],[1,7,11,16,20,23,26],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,15,21,22,25,27] [2,7,9,11,17,23,26] [1,8,12,13,18,20,24] [3,4,5,10,14,16,19] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,15,21,22,25,27],[3,4,7,11,17,21,25],[1,7,11,16,20,23,26],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,9,11,17,23,26],[3,4,7,11,17,21,25],[1,7,11,16,20,23,26],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,8,12,13,18,20,24],[3,4,7,11,17,21,25],[1,7,11,16,20,23,26],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,5,10,14,16,19],[1,7,11,16,20,23,26]] (by decide +kernel)) (by decide +kernel))

theorem branch610 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,11,16,20,23,26],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,14,18,24,26] [1,6,10,15,19,20,23] [2,5,8,13,16,22,27] [3,4,7,11,17,21,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,12,14,18,24,26],[1,7,11,16,20,23,26],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,19,20,23],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,13,16,22,27],[1,7,11,16,20,23,26],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (branch609 sh nf)

theorem branch611 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,14,17,21,24,27],[2,5,10,14,18,22,25],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,15,16,19,20,24] [1,7,13,14,22,23,25] [2,4,11,12,18,21,27] [3,5,6,8,10,17,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,15,16,19,20,24],[0,10,14,17,21,24,27],[2,5,10,14,18,22,25],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,13,14,22,23,25],[0,10,14,17,21,24,27],[2,5,10,14,18,22,25],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,11,12,18,21,27],[0,10,14,17,21,24,27],[2,5,10,14,18,22,25],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,6,8,10,17,26],[0,10,14,17,21,24,27],[2,5,10,14,18,22,25],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))

theorem branch612 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,13,16,19,23,26],[2,5,10,14,18,22,25],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,8,9,12,17,22,27] [2,5,6,15,18,21,23] [3,4,7,11,13,24,26] [0,10,14,16,19,20,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,8,9,12,17,22,27],[2,5,10,14,18,22,25],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,15,18,21,23],[1,8,13,16,19,23,26],[2,5,10,14,18,22,25],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,7,11,13,24,26],[1,8,13,16,19,23,26],[2,5,10,14,18,22,25],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,10,14,16,19,20,25],[1,8,13,16,19,23,26],[2,5,10,14,18,22,25],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))

theorem branch613 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,6,9,12,15,20],[2,5,10,14,18,22,25],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,7,12,13,16,22,26],[3,5,6,9,12,15,20]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[3,5,6,9,12,15,20]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[3,5,6,9,12,15,20]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[3,5,6,9,12,15,20],[2,5,10,14,18,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch614 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,10,14,18,22,25],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,14,17,21,24,27] [1,8,13,16,19,23,26] [2,4,7,11,18,22,25] [3,5,6,9,12,15,20] (by decide +kernel)
    (branch611 sh nf)
    (branch612 sh nf)
    (fun h => finish sh (shorten h [[2,4,7,11,18,22,25],[3,5,8,10,13,17,21]] (by decide +kernel)) (by decide +kernel))
    (branch613 sh nf)

theorem branch615 {F : Fam 33} (sh : Shifted 7 F) (nt : NoThree F)
    (h : Exclusions 7 F [[1,12,15,18,21,24,27],[3,4,5,6,10,12,16],[3,4,6,9,12,15,19],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  three nt h [2,11,15,17,20,23,25] [1,13,14,16,18,22,28] [0,12,19,21,24,26,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,11,15,17,20,23,25],[1,12,15,18,21,24,27],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,13,14,16,18,22,28],[1,12,15,18,21,24,27],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,12,19,21,24,26,27],[1,12,15,18,21,24,27],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))

theorem branch616 {F : Fam 33} (sh : Shifted 7 F) (nt : NoThree F)
    (h : Exclusions 7 F [[0,13,16,19,22,25,28],[3,4,5,6,10,12,16],[3,4,6,9,12,15,19],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  three nt h [2,11,15,19,20,25,26] [1,12,13,17,23,27,28] [0,14,16,18,21,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,11,15,19,20,25,26],[0,13,16,19,22,25,28],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,12,13,17,23,27,28],[0,13,16,19,22,25,28],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,14,16,18,21,22,24],[0,13,16,19,22,25,28],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))

theorem branch617 {F : Fam 33} (sh : Shifted 7 F) (nt : NoThree F)
    (h : Exclusions 7 F [[1,13,16,19,22,25,27],[2,11,14,17,20,23,26],[3,4,5,6,10,12,16],[3,4,6,9,12,15,19],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  three nt h [2,11,14,15,17,21,25] [0,16,18,19,22,26,27] [1,12,13,20,23,24,28] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,11,14,15,17,21,25],[1,13,16,19,22,25,27],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,16,18,19,22,26,27],[1,13,16,19,22,25,27],[2,11,14,17,20,23,26],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,12,13,20,23,24,28],[1,13,16,19,22,25,27],[2,11,14,17,20,23,26],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))

theorem branch618 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,14,18,21,23,26,28],[2,11,14,17,20,23,26],[3,4,5,6,10,12,16],[3,4,6,9,12,15,19],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,17,20,22,23,24] [1,11,14,15,16,19,26] [2,6,12,18,21,25,27] [3,4,5,7,8,9,13] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,10,17,20,22,23,24],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,11,14,15,16,19,26],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,12,18,21,25,27],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,5,7,8,9,13],[0,14,18,21,23,26,28],[2,11,14,17,20,23,26],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))

theorem branch619 {F : Fam 33} (sh : Shifted 7 F) (nt : NoThree F)
    (h : Exclusions 7 F [[3,4,5,6,7,8,10],[2,11,12,15,17,20,24],[2,11,14,17,20,23,26],[3,4,5,6,10,12,16],[3,4,6,9,12,15,19],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  three nt h [2,11,12,13,14,19,20] [0,15,22,24,25,26,28] [1,16,17,18,21,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,11,12,13,14,19,20],[3,4,5,6,7,8,10]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,15,22,24,25,26,28],[3,4,5,6,7,8,10],[2,11,12,15,17,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,16,17,18,21,23,27],[3,4,5,6,7,8,10],[2,11,12,15,17,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch620 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F) (nt : NoThree F)
    (h : Exclusions 7 F [[2,11,12,15,17,20,24],[2,11,14,17,20,23,26],[3,4,5,6,10,12,16],[3,4,6,9,12,15,19],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,12,16,19,23,26,27] [1,11,14,15,18,20,22] [2,9,13,17,21,24,25] [3,4,5,6,7,8,10] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,12,16,19,23,26,27],[2,11,12,15,17,20,24],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,11,14,15,18,20,22],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,9,13,17,21,24,25],[2,11,12,15,17,20,24],[3,4,5,6,10,12,16]] (by decide +kernel)) (by decide +kernel))
    (branch619 sh nt)

theorem branch621 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F) (nt : NoThree F)
    (h : Exclusions 7 F [[2,11,14,17,20,23,26],[3,4,5,6,10,12,16],[3,4,6,9,12,15,19],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  three nt h [1,13,16,19,22,25,27] [0,14,18,21,23,26,28] [2,11,12,15,17,20,24] (by decide +kernel)
    (branch617 sh nt)
    (branch618 sh nf)
    (branch620 sh nf nt)

theorem branch622 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F) (nt : NoThree F)
    (h : Exclusions 7 F [[3,4,5,6,10,12,16],[3,4,6,9,12,15,19],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  three nt h [1,12,15,18,21,24,27] [0,13,16,19,22,25,28] [2,11,14,17,20,23,26] (by decide +kernel)
    (branch615 sh nt)
    (branch616 sh nt)
    (branch621 sh nf nt)

theorem branch623 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F) (nt : NoThree F)
    (h : Exclusions 7 F [[3,4,6,9,12,15,19],[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,15,19,22,24,27] [1,9,13,17,20,23,26] [2,7,11,14,18,21,25] [3,4,5,6,10,12,16] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,15,19,22,24,27],[3,4,6,9,12,15,19]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,9,13,17,20,23,26],[3,4,6,9,12,15,19]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,11,14,18,21,25],[3,4,6,9,12,15,19]] (by decide +kernel)) (by decide +kernel))
    (branch622 sh nf nt)

theorem branch624 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F) (nt : NoThree F)
    (h : Exclusions 7 F [[3,5,8,10,13,17,21],[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,13,17,21,24,27] [1,7,11,16,20,23,26] [2,5,10,14,18,22,25] [3,4,6,9,12,15,19] (by decide +kernel)
    (branch608 sh nf)
    (branch610 sh nf)
    (branch614 sh nf)
    (branch623 sh nf nt)

theorem branch625 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F) (nt : NoThree F)
    (h : Exclusions 7 F [[3,6,9,12,16,20,24]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,12,16,20,24,27] [1,6,11,15,19,23,26] [2,4,9,14,18,22,25] [3,5,8,10,13,17,21] (by decide +kernel)
    (branch434 sh nf)
    (branch550 sh nf)
    (branch606 sh nf)
    (branch624 sh nf nt)

theorem branch626 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,14,18,23,25],[0,2,9,17,21,24,26],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,9,14,16,20,26] [3,6,10,12,17,23,24] [2,7,11,13,18,21,25] [0,4,8,15,19,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,5,9,14,16,20,26],[1,4,9,14,18,23,25],[0,2,9,17,21,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,10,12,17,23,24],[1,4,9,14,18,23,25],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,11,13,18,21,25],[1,4,9,14,18,23,25],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,8,15,19,22,27],[1,4,9,14,18,23,25],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch627 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,12,15,17,20,24],[0,2,9,17,21,24,26],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,8,13,18,20,24] [3,6,10,12,16,21,25] [1,5,9,15,17,22,26] [0,7,11,14,19,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,4,8,13,18,20,24],[2,7,12,15,17,20,24],[0,2,9,17,21,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,10,12,16,21,25],[2,7,12,15,17,20,24],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,15,17,22,26],[2,7,12,15,17,20,24],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,14,19,23,27],[2,7,12,15,17,20,24],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch628 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,16,21,26],[0,2,9,17,21,24,26],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,9,14,19,21,25] [2,6,11,15,17,22,24] [3,4,8,13,16,20,26] [0,5,10,12,18,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,7,9,14,19,21,25],[3,6,8,11,16,21,26],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,11,15,17,22,24],[3,6,8,11,16,21,26],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,13,16,20,26],[3,6,8,11,16,21,26],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,10,12,18,23,27],[3,6,8,11,16,21,26],[0,2,9,17,21,24,26]] (by decide +kernel)) (by decide +kernel))

theorem branch629 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,10,13,19,22,27],[0,2,9,17,21,24,26],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,9,14,16,20,26] [3,6,10,12,17,23,24] [2,7,11,13,18,21,25] [0,4,8,15,19,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,5,9,14,16,20,26],[0,5,10,13,19,22,27],[0,2,9,17,21,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,10,12,17,23,24],[0,5,10,13,19,22,27],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,11,13,18,21,25],[0,5,10,13,19,22,27],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,8,15,19,22,27],[0,5,10,13,19,22,27],[0,2,9,17,21,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

end EMC.General.Mixed
