import Link14

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch630 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,9,17,21,24,26],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,9,14,18,23,25] [2,7,12,15,17,20,24] [3,6,8,11,16,21,26] [0,5,10,13,19,22,27] (by decide +kernel)
    (branch626 sh nf)
    (branch627 sh nf)
    (branch628 sh nf)
    (branch629 sh nf)

theorem branch631 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,13,18,22,25],[1,3,6,14,20,25,27],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,10,12,16,23,26] [3,5,8,15,18,21,24] [2,7,9,13,17,20,27] [0,4,11,14,19,22,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,11,14,19,22,25],[1,5,9,13,18,22,25],[1,3,6,14,20,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch632 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,12,14,17,20,24],[1,3,6,14,20,25,27],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,8,13,18,20,24] [3,6,10,12,16,21,25] [1,5,9,14,17,22,26] [0,7,11,15,19,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,4,8,13,18,20,24],[1,3,6,14,20,25,27],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch633 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,15,21,27],[1,3,6,14,20,25,27],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,13,19,20,26],[3,6,8,11,15,21,27],[1,3,6,14,20,25,27],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,16,23,27],[3,6,8,11,15,21,27],[1,3,6,14,20,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch634 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,10,16,19,23,26],[1,3,6,14,20,25,27],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,9,14,16,20,26] [3,6,10,12,17,23,24] [2,7,11,13,18,21,25] [0,4,8,15,19,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,5,9,14,16,20,26],[0,4,10,16,19,23,26],[1,3,6,14,20,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,10,12,17,23,24],[0,4,10,16,19,23,26],[1,3,6,14,20,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,11,13,18,21,25],[0,4,10,16,19,23,26],[1,3,6,14,20,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,8,15,19,22,27],[1,3,6,14,20,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch635 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,6,14,20,25,27],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,9,13,18,22,25] [2,7,12,14,17,20,24] [3,6,8,11,15,21,27] [0,4,10,16,19,23,26] (by decide +kernel)
    (branch631 sh nf)
    (branch632 sh nf)
    (branch633 sh nf)
    (branch634 sh nf)

theorem branch636 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,16,19,21,25],[3,6,9,12,16,20,24],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,9,16,17,22,27] [1,5,10,12,20,24,26] [2,3,13,15,18,21,23] [4,6,8,11,14,19,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch637 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,16,20,22,24],[1,6,9,14,20,22,26],[3,6,9,12,16,20,24],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[2,4,9,16,20,22,24],[1,6,9,14,20,22,26],[3,6,9,12,16,20,24],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[2,4,9,16,20,22,24],[1,6,9,14,20,22,26],[3,6,9,12,16,20,24],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch638 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,9,14,20,22,26],[3,6,9,12,16,20,24],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,14,18,21,26] [1,6,11,13,15,19,27] [2,4,9,16,20,22,24] [3,5,7,10,17,23,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch637 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch639 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,10,13,15,18,23],[3,6,9,12,16,20,24],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,11,16,17,22,26] [1,10,12,13,14,20,21] [2,4,7,15,19,23,27] [3,5,6,8,18,24,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,11,16,17,22,26],[2,5,10,13,15,18,23],[3,6,9,12,16,20,24],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,15,19,23,27],[2,5,10,13,15,18,23],[3,6,9,12,16,20,24],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,6,8,18,24,25],[2,5,10,13,15,18,23],[3,6,9,12,16,20,24],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch640 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,12,14,22,24,26],[3,4,7,11,17,24,27],[3,6,9,12,16,20,24],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[1,4,12,14,22,24,26],[3,4,7,11,17,24,27],[3,6,9,12,16,20,24],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch641 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,7,11,17,24,27],[3,6,9,12,16,20,24],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,16,20,23,27] [1,4,12,14,22,24,26] [2,6,8,10,17,19,25] [3,5,9,13,15,18,21] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch640 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,9,13,15,18,21],[3,4,7,11,17,24,27],[3,6,9,12,16,20,24],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch642 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,12,16,20,24],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,16,19,21,25] [1,6,9,14,20,22,26] [2,5,10,13,15,18,23] [3,4,7,11,17,24,27] (by decide +kernel)
    (branch636 sh nf)
    (branch638 sh nf)
    (branch639 sh nf)
    (branch641 sh nf)

theorem branch643 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,12,14,18,21,25],[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,8,14,19,21,27] [2,4,11,15,18,22,24] [1,7,9,13,16,23,25] [3,5,10,12,17,20,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,8,14,19,21,27],[0,5,12,14,18,21,25],[5,8,11,13,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,11,15,18,22,24],[0,5,12,14,18,21,25],[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,23,25],[0,5,12,14,18,21,25],[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,10,12,17,20,26],[0,5,12,14,18,21,25],[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch644 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,11,15,17,20,24],[1,3,8,17,22,26,27],[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,9,12,16,21,27],[2,5,11,15,17,20,24],[1,3,8,17,22,26,27],[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[2,5,11,15,17,20,24],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch645 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,12,16,21,25],[1,3,8,17,22,26,27],[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[3,7,9,12,16,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[3,7,9,12,16,21,25],[1,3,8,17,22,26,27],[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch646 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,8,17,22,26,27],[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,11,15,17,20,24] [1,4,10,13,18,23,27] [0,6,8,14,19,22,26] [3,7,9,12,16,21,25] (by decide +kernel)
    (branch644 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,8,14,19,22,26],[1,3,8,17,22,26,27],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (branch645 sh nf)

theorem branch647 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,10,13,16,19,23],[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,13,18,19,21] [2,4,9,14,17,22,27] [5,6,7,10,16,20,25] [1,3,11,15,23,24,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch648 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,6,9,11,15,20,24],[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,15,19,22,27] [1,7,11,14,17,21,25] [3,6,8,12,16,20,24] [2,4,9,13,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,15,19,22,27],[4,6,9,11,15,20,24],[5,8,11,13,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch649 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,15,19,23,26],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,12,14,18,21,25] [1,3,8,17,22,26,27] [2,7,10,13,16,19,23] [4,6,9,11,15,20,24] (by decide +kernel)
    (branch643 sh nf)
    (branch646 sh nf)
    (branch647 sh nf)
    (branch648 sh nf)

theorem branch650 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,11,14,18,21,25],[1,5,10,14,18,22,27],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,8,11,17,21,25] [5,6,10,12,13,15,24] [0,3,14,18,19,23,27] [1,4,9,16,20,22,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch651 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,10,15,19,21,25],[1,3,7,17,22,26,27],[1,5,10,14,18,22,27],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,8,13,19,22,24] [0,6,11,15,17,23,26] [1,7,10,14,16,20,25] [3,5,9,12,18,21,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,15,17,23,26],[2,4,10,15,19,21,25],[1,3,7,17,22,26,27],[5,8,11,13,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,14,16,20,25],[2,4,10,15,19,21,25],[1,3,7,17,22,26,27],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch652 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,13,17,20,24],[1,3,7,17,22,26,27],[1,5,10,14,18,22,27],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[3,6,9,13,17,20,24],[1,3,7,17,22,26,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,16,22,24],[3,6,9,13,17,20,24],[1,3,7,17,22,26,27],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch653 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,7,17,22,26,27],[1,5,10,14,18,22,27],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,10,15,19,21,25] [1,7,8,12,16,22,26] [0,5,11,14,18,23,27] [3,6,9,13,17,20,24] (by decide +kernel)
    (branch651 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,11,14,18,23,27],[1,3,7,17,22,26,27],[1,5,10,14,18,22,27],[5,8,11,13,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (branch652 sh nf)

theorem branch654 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,10,13,16,20,23],[1,5,10,14,18,22,27],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,13,18,19,21] [2,4,9,14,17,22,27] [5,6,7,11,16,20,25] [1,3,10,15,23,24,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,12,13,18,19,21],[2,5,10,13,16,20,23],[1,5,10,14,18,22,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch655 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,12,14,19,24,26],[4,6,9,12,15,19,24],[1,5,10,14,18,22,27],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,9,14,16,20,26] [3,6,10,12,17,23,24] [2,7,11,13,18,21,25] [0,4,8,15,19,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,5,9,14,16,20,26],[1,4,12,14,19,24,26],[4,6,9,12,15,19,24],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,8,15,19,22,27],[1,4,12,14,19,24,26],[4,6,9,12,15,19,24]] (by decide +kernel)) (by decide +kernel))

theorem branch656 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,6,9,12,15,19,24],[1,5,10,14,18,22,27],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,11,16,21,22,25] [1,4,12,14,19,24,26] [2,8,9,13,15,18,23] [3,6,7,10,17,20,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,11,16,21,22,25],[4,6,9,12,15,19,24],[1,5,10,14,18,22,27],[5,8,11,13,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (branch655 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch657 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,14,18,22,27],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,11,14,18,21,25] [1,3,7,17,22,26,27] [2,5,10,13,16,20,23] [4,6,9,12,15,19,24] (by decide +kernel)
    (branch650 sh nf)
    (branch653 sh nf)
    (branch654 sh nf)
    (branch656 sh nf)

theorem branch658 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,10,17,21,22,26],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,9,17,20,21,25] [1,8,10,14,15,23,26] [2,7,11,13,16,19,22] [3,5,6,12,18,24,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,9,17,20,21,25],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,8,10,14,15,23,26],[0,5,10,17,21,22,26],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,11,13,16,19,22],[0,5,10,17,21,22,26],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,6,12,18,24,27],[0,5,10,17,21,22,26],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch659 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,12,16,19,24,27],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,10,15,19,23,26] [1,4,9,14,20,24,25] [2,5,12,13,17,18,21] [3,6,7,11,16,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,10,15,19,23,26],[1,3,12,16,19,24,27],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,14,20,24,25],[1,3,12,16,19,24,27],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,12,13,17,18,21],[1,3,12,16,19,24,27],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,7,11,16,22,27],[1,3,12,16,19,24,27],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch660 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,9,13,15,18,23],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,7,12,13,16,22,26],[2,7,9,13,15,18,23],[2,4,8,13,17,21,25],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[2,7,9,13,15,18,23],[2,4,8,13,17,21,25],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[2,7,9,13,15,18,23],[2,4,8,13,17,21,25],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[2,7,9,13,15,18,23],[2,4,8,13,17,21,25],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch661 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,6,8,11,14,20,25],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,7,12,13,16,22,26],[4,6,8,11,14,20,25],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[4,6,8,11,14,20,25],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[4,6,8,11,14,20,25],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,10,18,20,23],[4,6,8,11,14,20,25],[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch662 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,13,17,21,25],[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,17,21,22,26] [1,3,12,16,19,24,27] [2,7,9,13,15,18,23] [4,6,8,11,14,20,25] (by decide +kernel)
    (branch658 sh nf)
    (branch659 sh nf)
    (branch660 sh nf)
    (branch661 sh nf)

theorem branch663 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,8,11,13,15,18,22],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,9,12,16,20,24] [0,7,11,15,19,23,26] [1,5,10,14,18,22,27] [2,4,8,13,17,21,25] (by decide +kernel)
    (branch642 sh nf)
    (branch649 sh nf)
    (branch657 sh nf)
    (branch662 sh nf)

theorem branch664 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,9,17,19,23,25],[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,9,13,19,22,24] [0,7,11,14,18,21,26] [2,5,8,12,16,23,27] [3,4,10,15,17,20,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,9,13,19,22,24],[0,5,9,17,19,23,25],[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,14,18,21,26],[0,5,9,17,19,23,25],[4,7,10,12,16,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,12,16,23,27],[0,5,9,17,19,23,25],[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,10,15,17,20,25],[0,5,9,17,19,23,25],[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch665 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,12,14,17,18,22],[1,4,10,16,20,24,27],[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[2,7,12,14,17,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[2,7,12,14,17,18,22],[1,4,10,16,20,24,27],[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch666 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,16,20,24,27],[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,11,16,19,24,26] [1,6,10,13,20,21,23] [2,7,12,14,17,18,22] [3,5,8,9,15,25,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,11,16,19,24,26],[1,4,10,16,20,24,27],[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch665 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch667 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,12,13,15,18,22],[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,8,12,16,20,24] [0,7,10,13,19,23,27] [1,5,11,14,17,22,25] [2,4,9,15,18,21,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch668 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,14,21,26],[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,14,19,22,27] [1,5,10,13,16,23,25] [2,6,8,15,18,20,24] [3,4,9,12,17,21,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,16,23,25],[3,6,8,11,14,21,26],[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch669 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,14,19,22,26],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,9,17,19,23,25] [1,4,10,16,20,24,27] [2,7,12,13,15,18,22] [3,6,8,11,14,21,26] (by decide +kernel)
    (branch664 sh nf)
    (branch666 sh nf)
    (branch667 sh nf)
    (branch668 sh nf)

theorem branch670 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,12,14,17,18,21],[0,8,12,15,18,23,25],[1,4,10,17,20,23,27],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[2,7,12,14,17,18,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[2,7,12,14,17,18,21],[0,8,12,15,18,23,25],[1,4,10,17,20,23,27],[4,7,10,12,16,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch671 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,15,18,23,25],[1,4,10,17,20,23,27],[4,7,10,12,16,19,23],[0,5,13,17,21,25,27],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,9,16,20,24,26] [1,6,10,13,15,23,27] [2,7,12,14,17,18,21] [3,4,8,11,19,22,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,9,16,20,24,26],[0,8,12,15,18,23,25],[1,4,10,17,20,23,27],[4,7,10,12,16,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch670 sh nf)
    (fun h => finish sh h (by decide +kernel))

end EMC.General.Mixed
