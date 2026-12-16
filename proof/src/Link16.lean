import Link15

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch672 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,13,19,24,26],[1,4,10,17,20,23,27],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,11,12,16,22,26] [2,5,9,13,18,21,24] [0,7,10,15,19,23,27] [3,4,8,14,17,20,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,11,12,16,22,26],[1,4,9,13,19,24,26],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,13,18,21,24],[1,4,9,13,19,24,26],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,19,23,27],[1,4,9,13,19,24,26],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch673 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,11,14,16,20,22],[1,4,10,17,20,23,27],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,16,19,21,25] [1,6,9,14,18,22,26] [2,5,11,13,15,17,24] [3,4,7,10,20,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch674 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,10,17,21,27],[1,4,10,17,20,23,27],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,11,12,16,22,26] [2,5,9,13,18,21,24] [0,7,10,15,19,23,27] [3,4,8,14,17,20,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,19,23,27],[3,5,7,10,17,21,27],[1,4,10,17,20,23,27],[4,7,10,12,16,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch675 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,17,20,23,27],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,15,18,23,25] [1,4,9,13,19,24,26] [2,6,11,14,16,20,22] [3,5,7,10,17,21,27] (by decide +kernel)
    (branch671 sh nf)
    (branch672 sh nf)
    (branch673 sh nf)
    (branch674 sh nf)

theorem branch676 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,9,12,14,17,21,22],[2,6,9,13,15,18,24],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,7,19,24,25,27] [1,4,12,18,21,23,26] [2,6,9,13,15,16,20] [3,8,10,11,14,17,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,9,13,15,16,20],[1,9,12,14,17,21,22],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,8,10,11,14,17,22],[1,9,12,14,17,21,22],[2,6,9,13,15,18,24],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch677 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,9,13,15,18,24],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,10,15,18,23,27] [1,9,12,14,17,21,22] [2,4,6,13,19,24,26] [3,5,7,11,16,20,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch676 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch678 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,12,16,18,22,25],[3,5,7,11,16,21,25],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,16,19,20,23] [1,4,11,15,25,26,27] [2,5,9,13,14,21,22] [3,6,7,10,17,18,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,13,14,21,22],[0,9,12,16,18,22,25],[3,5,7,11,16,21,25],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch679 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,11,15,19,21,24],[3,5,7,11,16,21,25],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,13,15,20,23,26] [1,5,6,16,18,21,24] [2,7,9,10,17,19,25] [3,4,11,12,14,22,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,6,16,18,21,24],[3,5,7,11,16,21,25],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch680 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,6,13,20,23,26],[3,5,7,11,16,21,25],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,7,12,13,16,22,26],[2,4,6,13,20,23,26],[3,5,7,11,16,21,25],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch681 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,11,16,21,25],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,16,18,22,25] [1,7,11,15,19,21,24] [2,4,6,13,20,23,26] [3,5,8,10,14,17,27] (by decide +kernel)
    (branch678 sh nf)
    (branch679 sh nf)
    (branch680 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch682 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,14,19,22,26] [1,4,10,17,20,23,27] [2,6,9,13,15,18,24] [3,5,7,11,16,21,25] (by decide +kernel)
    (branch669 sh nf)
    (branch675 sh nf)
    (branch677 sh nf)
    (branch681 sh nf)

theorem branch683 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,9,17,21,24,26] [1,3,6,14,20,25,27] [5,8,11,13,15,18,22] [4,7,10,12,16,19,23] (by decide +kernel)
    (branch630 sh nf)
    (branch635 sh nf)
    (branch663 sh nf)
    (branch682 sh nf)

theorem branch684 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,6,15,22,26,27],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,11,13,18,20,24] [1,5,9,15,19,21,25] [0,7,10,14,17,22,26] [2,4,8,12,16,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,15,19,21,25],[0,2,6,15,22,26,27],[0,5,9,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,14,17,22,26],[0,2,6,15,22,26,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch685 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,14,18,21,25],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,10,17,21,24,26] [1,4,6,12,20,25,27] [5,8,9,13,15,18,23] [3,7,11,14,16,19,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,6,12,20,25,27],[1,5,9,14,18,21,25],[0,5,9,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch686 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,13,17,21,23,26],[4,7,10,12,17,20,23],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[4,7,10,12,17,20,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch687 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,11,20,25,27],[4,7,10,12,17,20,23],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,8,13,18,20,24] [3,6,10,12,16,21,25] [1,5,9,15,17,22,26] [0,7,11,14,19,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,4,8,13,18,20,24],[1,4,8,11,20,25,27],[4,7,10,12,17,20,23],[0,5,9,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,15,17,22,26],[1,4,8,11,20,25,27],[4,7,10,12,17,20,23],[0,5,9,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,14,19,23,27],[1,4,8,11,20,25,27],[4,7,10,12,17,20,23],[0,5,9,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch688 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,9,12,15,18,24],[4,7,10,12,17,20,23],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,9,13,16,20,25] [1,5,10,15,17,21,27] [0,8,11,14,18,23,26] [3,4,7,12,19,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch689 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,10,14,16,19,22],[4,7,10,12,17,20,23],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,13,16,19,21,23] [1,7,8,11,14,26,27] [2,4,9,12,20,22,25] [3,5,6,15,17,18,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,8,11,14,26,27],[3,6,10,14,16,19,22],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch690 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,10,12,17,20,23],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,13,17,21,23,26] [1,4,8,11,20,25,27] [5,7,9,12,15,18,24] [3,6,10,14,16,19,22] (by decide +kernel)
    (branch686 sh nf)
    (branch687 sh nf)
    (branch688 sh nf)
    (branch689 sh nf)

theorem branch691 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,12,16,20,24],[3,8,11,13,16,19,24],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,6,14,25,26,27] [1,8,11,15,19,21,24] [2,7,10,13,16,17,23] [3,5,9,12,18,20,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,6,14,25,26,27],[3,6,9,12,16,20,24],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,10,13,16,17,23],[3,6,9,12,16,20,24],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch692 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,11,19,25,27],[3,8,11,13,16,19,24],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[2,4,7,11,19,25,27],[3,8,11,13,16,19,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch693 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,13,15,18,22,26],[3,8,11,13,16,19,24],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,11,17,21,26,27] [1,4,8,12,20,24,25] [5,6,9,13,15,18,23] [3,7,10,14,16,19,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,2,11,17,21,26,27],[0,5,13,15,18,22,26],[3,8,11,13,16,19,24],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,8,12,20,24,25],[0,5,13,15,18,22,26],[3,8,11,13,16,19,24],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch694 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,10,14,17,21,23],[3,8,11,13,16,19,24],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,8,11,23,25,27] [1,3,13,17,19,20,24] [2,5,12,15,16,18,21] [4,7,9,10,14,22,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch695 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,11,13,16,19,24],[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,9,12,16,20,24] [2,4,7,11,19,25,27] [0,5,13,15,18,22,26] [1,8,10,14,17,21,23] (by decide +kernel)
    (branch691 sh nf)
    (branch692 sh nf)
    (branch693 sh nf)
    (branch694 sh nf)

theorem branch696 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,9,17,21,25,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,6,15,22,26,27] [1,5,9,14,18,21,25] [4,7,10,12,17,20,23] [3,8,11,13,16,19,24] (by decide +kernel)
    (branch684 sh nf)
    (branch685 sh nf)
    (branch690 sh nf)
    (branch695 sh nf)

theorem branch697 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,8,17,22,26,27],[1,3,6,12,20,24,26],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,5,11,14,17,22,24],[0,4,8,17,22,26,27],[1,3,6,12,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,8,12,18,21,25],[0,4,8,17,22,26,27],[1,3,6,12,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,13,19,20,26],[0,4,8,17,22,26,27],[1,3,6,12,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,16,23,27],[0,4,8,17,22,26,27],[1,3,6,12,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch698 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,12,14,16,19,23],[1,3,6,12,20,24,26],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,8,13,18,20,24] [3,6,10,12,16,21,25] [1,5,9,15,17,22,26] [0,7,11,14,19,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,4,8,13,18,20,24],[3,6,12,14,16,19,23],[1,3,6,12,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,10,12,16,21,25],[3,6,12,14,16,19,23],[1,3,6,12,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,15,17,22,26],[3,6,12,14,16,19,23],[1,3,6,12,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,14,19,23,27],[3,6,12,14,16,19,23],[1,3,6,12,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch699 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,6,12,20,24,26],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,17,22,26,27] [1,5,9,11,18,21,25] [2,7,10,13,15,20,24] [3,6,12,14,16,19,23] (by decide +kernel)
    (branch697 sh nf)
    (fun h => finish sh (shorten h [[1,5,9,11,18,21,25],[1,3,6,12,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,10,13,15,20,24],[1,3,6,12,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (branch698 sh nf)

theorem branch700 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,11,15,21,25],[0,7,13,17,22,26,27],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,16,19,21,25] [1,7,8,13,18,22,26] [2,5,11,14,15,17,23] [3,4,6,10,20,24,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,14,15,17,23],[3,6,9,11,15,21,25],[0,7,13,17,22,26,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch701 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,12,18,23,27],[0,7,13,17,22,26,27],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,14,25,26,27] [1,6,11,15,19,21,24] [2,7,10,13,16,17,23] [3,5,9,12,18,20,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,10,13,16,17,23],[2,4,7,12,18,23,27],[0,7,13,17,22,26,27],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch702 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,13,16,20,25],[0,5,13,16,19,22,26],[0,7,13,17,22,26,27],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[2,6,10,13,16,20,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[2,6,10,13,16,20,25],[0,5,13,16,19,22,26],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,11,12,19,22,24],[2,6,10,13,16,20,25],[0,5,13,16,19,22,26],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,17,23,25],[2,6,10,13,16,20,25],[0,5,13,16,19,22,26],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch703 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,13,16,19,22,26],[0,7,13,17,22,26,27],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,10,13,16,20,25] [1,5,9,15,17,21,27] [0,7,11,14,18,23,26] [3,4,8,12,19,22,24] (by decide +kernel)
    (branch702 sh nf)
    (fun h => finish sh (shorten h [[1,5,9,15,17,21,27],[0,5,13,16,19,22,26],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,14,18,23,26],[0,5,13,16,19,22,26],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,12,19,22,24],[0,5,13,16,19,22,26],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch704 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,10,15,18,24,27],[1,8,10,14,17,20,24],[0,7,13,17,22,26,27],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[1,8,10,14,17,20,24],[4,7,10,13,15,18,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,16,22,24],[0,8,10,15,18,24,27],[1,8,10,14,17,20,24],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch705 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,3,7,17,19,23,25],[1,8,10,14,17,20,24],[0,7,13,17,22,26,27],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[2,3,7,17,19,23,25],[1,8,10,14,17,20,24],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch706 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,10,14,17,20,24],[0,7,13,17,22,26,27],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,12,13,16,21,22] [0,8,10,15,18,24,27] [2,3,7,17,19,23,25] [4,6,9,11,14,20,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch704 sh nf)
    (branch705 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch707 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,13,17,22,26,27],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,9,11,15,21,25] [2,4,7,12,18,23,27] [0,5,13,16,19,22,26] [1,8,10,14,17,20,24] (by decide +kernel)
    (branch700 sh nf)
    (branch701 sh nf)
    (branch703 sh nf)
    (branch706 sh nf)

theorem branch708 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,14,18,21,25],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,13,15,21,26,27] [1,7,8,11,17,22,25] [2,4,6,16,18,19,23] [3,5,10,12,14,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,13,15,21,26,27],[1,4,9,14,18,21,25],[4,7,10,13,15,18,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,8,11,17,22,25],[1,4,9,14,18,21,25],[4,7,10,13,15,18,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,6,16,18,19,23],[1,4,9,14,18,21,25],[4,7,10,13,15,18,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,10,12,14,20,24],[1,4,9,14,18,21,25],[4,7,10,13,15,18,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch709 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,14,17,21,25,27],[2,6,10,12,15,19,23],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,7,12,13,16,22,26],[0,8,14,17,21,25,27],[2,6,10,12,15,19,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[2,6,10,12,15,19,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[0,8,14,17,21,25,27],[2,6,10,12,15,19,23],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[0,8,14,17,21,25,27],[2,6,10,12,15,19,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch710 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,13,16,20,26],[2,6,10,12,15,19,23],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,19,20,24,25,27] [1,5,11,13,15,21,26] [2,4,7,10,16,17,22] [3,8,9,12,14,18,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,19,20,24,25,27],[1,6,10,13,16,20,26],[2,6,10,12,15,19,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,10,16,17,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,8,9,12,14,18,23],[1,6,10,13,16,20,26],[2,6,10,12,15,19,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch711 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,12,15,19,23],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,17,21,25,27] [1,6,10,13,16,20,26] [2,4,7,12,18,23,24] [3,5,9,11,15,19,22] (by decide +kernel)
    (branch709 sh nf)
    (branch710 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch712 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,13,17,23,26,27],[3,5,8,11,16,20,24],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[3,5,8,11,16,20,24],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[0,8,13,17,23,26,27],[3,5,8,11,16,20,24],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch713 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,11,16,20,24],[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,13,17,23,26,27] [1,6,11,14,16,20,25] [2,4,7,12,19,22,24] [3,5,9,10,15,18,21] (by decide +kernel)
    (branch712 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,9,10,15,18,21],[3,5,8,11,16,20,24],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

end EMC.General.Mixed
