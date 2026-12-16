import Link16

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch714 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,10,13,15,18,23],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,13,17,22,26,27] [1,4,9,14,18,21,25] [2,6,10,12,15,19,23] [3,5,8,11,16,20,24] (by decide +kernel)
    (branch707 sh nf)
    (branch708 sh nf)
    (branch711 sh nf)
    (branch713 sh nf)

theorem branch715 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,13,18,21,24],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,10,12,16,19,23] [1,5,9,15,17,21,26] [4,7,8,11,13,22,24] [0,2,14,18,20,25,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch716 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,16,19,22,26],[3,6,10,12,16,20,25],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,17,21,22,27] [1,10,12,13,14,18,24] [2,5,7,8,23,25,26] [3,4,9,15,16,19,20] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,11,17,21,22,27],[0,8,12,16,19,22,26],[3,6,10,12,16,20,25],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,10,12,13,14,18,24],[0,8,12,16,19,22,26],[3,6,10,12,16,20,25],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,7,8,23,25,26],[0,8,12,16,19,22,26],[3,6,10,12,16,20,25],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,15,16,19,20],[0,8,12,16,19,22,26],[3,6,10,12,16,20,25],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch717 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,14,18,21,25],[3,6,10,12,16,20,25],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,13,15,20,23,26] [1,5,6,16,18,21,24] [2,7,9,10,17,19,25] [3,4,11,12,14,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,13,15,20,23,26],[1,6,10,14,18,21,25],[3,6,10,12,16,20,25],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,6,16,18,21,24],[1,6,10,14,18,21,25],[3,6,10,12,16,20,25],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,9,10,17,19,25],[1,6,10,14,18,21,25],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch718 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,10,12,16,20,25],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,16,19,22,26] [1,6,10,14,18,21,25] [3,5,9,13,15,17,24] [2,4,7,11,20,23,27] (by decide +kernel)
    (branch716 sh nf)
    (branch717 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch719 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,11,16,21,25,27],[1,5,9,14,17,22,26],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[2,8,11,14,16,19,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[0,4,11,16,21,25,27],[1,5,9,14,17,22,26],[2,8,11,14,16,19,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,11,12,19,22,24],[0,4,11,16,21,25,27],[1,5,9,14,17,22,26],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch720 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,14,17,22,26],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,2,8,17,20,23,26] [5,7,9,12,15,18,22] [0,4,11,16,21,25,27] [3,6,10,13,14,19,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch719 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch721 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,14,16,21,22,26],[0,7,11,15,19,23,27],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[2,8,11,14,16,19,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[0,3,14,16,21,22,26],[0,7,11,15,19,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,11,12,19,22,24],[0,3,14,16,21,22,26],[0,7,11,15,19,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,17,23,25],[0,3,14,16,21,22,26],[0,7,11,15,19,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch722 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,8,10,11,15,19,24],[0,7,11,15,19,23,27],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,9,12,16,21,27],[4,8,10,11,15,19,24],[0,7,11,15,19,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[4,8,10,11,15,19,24],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,11,13,17,22,26],[4,8,10,11,15,19,24],[0,7,11,15,19,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,14,19,20,24],[4,8,10,11,15,19,24],[0,7,11,15,19,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch723 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,15,19,23,27],[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,3,14,16,21,22,26] [1,6,9,13,17,20,27] [4,8,10,11,15,19,24] [2,5,7,12,18,23,25] (by decide +kernel)
    (branch721 sh nf)
    (fun h => finish sh (shorten h [[1,6,9,13,17,20,27],[0,7,11,15,19,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (branch722 sh nf)
    (fun h => finish sh (shorten h [[2,5,7,12,18,23,25],[0,7,11,15,19,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch724 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,14,17,21,23,27],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,8,13,18,21,24] [3,6,10,12,16,20,25] [1,5,9,14,17,22,26] [0,7,11,15,19,23,27] (by decide +kernel)
    (branch715 sh nf)
    (branch718 sh nf)
    (branch720 sh nf)
    (branch723 sh nf)

theorem branch725 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,13,16,20,25],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,13,19,22,23,27] [1,4,5,16,20,21,26] [2,6,10,11,15,18,25] [3,8,9,12,14,17,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,5,16,20,21,26],[1,5,10,13,16,20,25],[2,8,11,14,16,19,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch726 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,13,19,22,23,27],[2,4,7,12,18,22,24],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,9,12,16,21,27],[0,7,13,19,22,23,27],[2,4,7,12,18,22,24],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[2,4,7,12,18,22,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,11,13,17,22,26],[0,7,13,19,22,23,27],[2,4,7,12,18,22,24],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch727 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,12,18,22,24],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,13,19,22,23,27] [1,3,5,16,20,24,26] [2,6,10,12,15,18,25] [4,8,9,11,14,17,21] (by decide +kernel)
    (branch726 sh nf)
    (fun h => finish sh (shorten h [[1,3,5,16,20,24,26],[2,4,7,12,18,22,24],[2,8,11,14,16,19,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch728 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,14,18,22,26,27],[3,6,9,11,15,19,26],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,16,19,21,27] [1,6,8,13,18,22,26] [2,5,11,14,15,17,23] [3,4,7,10,20,24,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,12,16,19,21,27],[3,6,9,11,15,19,26],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch729 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,11,13,16,20,25],[3,6,9,11,15,19,26],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,19,20,26,27] [1,3,10,12,16,18,25] [5,6,9,11,15,17,22] [2,4,7,13,21,23,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,3,10,12,16,18,25],[3,6,9,11,15,19,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch730 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,11,15,19,26],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,18,22,26,27] [1,6,11,13,16,20,25] [2,4,7,12,19,21,24] [3,5,9,10,15,17,23] (by decide +kernel)
    (branch728 sh nf)
    (branch729 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,9,10,15,17,23],[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch731 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,8,11,14,16,19,22],[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,17,21,23,27] [1,5,10,13,16,20,25] [2,4,7,12,18,22,24] [3,6,9,11,15,19,26] (by decide +kernel)
    (branch724 sh nf)
    (branch725 sh nf)
    (branch727 sh nf)
    (branch730 sh nf)

theorem branch732 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,16,20,24,26],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,9,17,21,25,27] [1,3,6,12,20,24,26] [4,7,10,13,15,18,23] [2,8,11,14,16,19,22] (by decide +kernel)
    (branch696 sh nf)
    (branch699 sh nf)
    (branch714 sh nf)
    (branch731 sh nf)

theorem branch733 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,14,18,22,27],[0,9,13,17,21,24,27],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,14,18,19,20,25] [1,5,11,16,17,22,26] [2,8,9,10,12,15,27] [3,4,7,13,21,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,14,18,19,20,25],[0,8,12,14,18,22,27],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,11,16,17,22,26],[0,8,12,14,18,22,27],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,8,9,10,12,15,27],[0,8,12,14,18,22,27],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,7,13,21,23,24],[0,8,12,14,18,22,27],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch734 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,11,15,19,23,26],[0,9,13,17,21,24,27],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,14,19,21,27] [1,6,11,13,16,18,26] [2,3,9,15,20,24,25] [4,5,7,10,17,22,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,12,14,19,21,27],[1,6,11,15,19,23,26],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,11,13,16,18,26],[0,9,13,17,21,24,27],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch735 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,13,17,20,24],[0,9,13,17,21,24,27],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,14,16,17,25,27] [2,4,10,11,13,19,26] [1,7,9,18,21,23,24] [3,5,8,12,15,20,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,14,16,17,25,27],[2,4,9,13,17,20,24],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,10,11,13,19,26],[0,9,13,17,21,24,27],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch736 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,10,16,21,25],[0,9,13,17,21,24,27],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,15,16,19,20,24] [1,7,13,14,22,23,25] [2,4,11,12,18,21,27] [3,5,6,8,10,17,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,6,8,10,17,26],[0,9,13,17,21,24,27],[2,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch737 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,13,17,21,24,27],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,14,18,22,27] [1,6,11,15,19,23,26] [2,4,9,13,17,20,24] [3,5,7,10,16,21,25] (by decide +kernel)
    (branch733 sh nf)
    (branch734 sh nf)
    (branch735 sh nf)
    (branch736 sh nf)

theorem branch738 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,12,19,22,26],[1,6,12,16,19,22,26],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,13,14,16,18,20,25] [1,6,10,15,19,21,23] [2,4,5,9,22,24,26] [3,7,8,11,12,17,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,19,21,23],[2,4,7,12,19,22,26],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch739 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,15,18,20,24],[1,6,12,16,19,22,26],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,14,18,20,23,25] [1,7,9,11,12,21,26] [2,4,5,16,22,24,27] [3,6,8,13,15,17,19] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,10,14,18,20,23,25],[1,5,10,15,18,20,24],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,11,12,21,26],[1,5,10,15,18,20,24],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,5,16,22,24,27],[1,5,10,15,18,20,24],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,8,13,15,17,19],[1,5,10,15,18,20,24],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch740 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,14,17,25],[1,6,12,16,19,22,26],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,15,16,17,22,25] [1,9,11,12,14,19,21] [2,4,7,18,20,24,26] [3,5,6,10,13,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch741 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,13,16,21,23,27],[1,6,12,16,19,22,26],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,14,18,22,26] [1,6,11,13,16,19,27] [2,3,9,15,20,24,25] [4,5,7,10,17,21,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,12,14,18,22,26],[1,6,12,16,19,22,26],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch742 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,12,16,19,22,26],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,7,12,19,22,26] [1,5,10,15,18,20,24] [3,6,8,11,14,17,25] [0,9,13,16,21,23,27] (by decide +kernel)
    (branch738 sh nf)
    (branch739 sh nf)
    (branch740 sh nf)
    (branch741 sh nf)

theorem branch743 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,11,15,20,25],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,15,17,18,23,27] [1,6,14,16,22,24,26] [2,4,7,11,12,20,25] [3,5,8,9,13,19,21] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,10,15,17,18,23,27],[2,4,8,11,15,20,25],[2,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,14,16,22,24,26],[2,4,8,11,15,20,25],[2,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,11,12,20,25],[2,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,8,9,13,19,21],[2,4,8,11,15,20,25],[2,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch744 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,10,14,18,23],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,16,17,19,25,26] [1,8,12,14,20,22,27] [2,4,7,11,18,23,24] [3,5,6,9,13,15,21] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,11,18,23,24],[3,5,7,10,14,18,23],[2,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,6,9,13,15,21],[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch745 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,9,12,15,18,22],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,13,17,21,24,27] [1,6,12,16,19,22,26] [2,4,8,11,15,20,25] [3,5,7,10,14,18,23] (by decide +kernel)
    (branch737 sh nf)
    (branch742 sh nf)
    (branch743 sh nf)
    (branch744 sh nf)

theorem branch746 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,16,19,22,26],[0,8,14,18,22,25,27],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,14,18,19,20,25] [1,5,11,16,17,22,26] [2,8,9,10,12,15,27] [3,4,7,13,21,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,14,18,19,20,25],[0,8,12,16,19,22,26],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,11,16,17,22,26],[0,8,12,16,19,22,26],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,8,9,10,12,15,27],[0,8,12,16,19,22,26],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,7,13,21,23,24],[0,8,12,16,19,22,26],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch747 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,11,15,20,23,25],[0,8,14,18,22,25,27],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,16,19,21,25] [1,6,8,13,18,22,26] [2,5,11,14,15,17,23] [3,4,7,10,20,24,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,12,16,19,21,25],[1,6,11,15,20,23,25],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,8,13,18,22,26],[0,8,14,18,22,25,27],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch748 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,14,18,21,24],[0,8,14,18,22,25,27],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,11,12,13,17,22] [0,4,16,18,21,24,27] [3,6,8,10,14,15,23] [1,5,9,19,20,25,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,8,10,14,15,23],[2,4,9,14,18,21,24],[0,8,14,18,22,25,27],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch749 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,10,13,17,27],[0,8,14,18,22,25,27],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,15,16,19,20,24] [1,7,13,14,22,23,25] [2,4,11,12,18,21,27] [3,5,6,8,10,17,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,6,8,10,17,26],[0,8,14,18,22,25,27],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch750 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,14,18,22,25,27],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,16,19,22,26] [1,6,11,15,20,23,25] [2,4,9,14,18,21,24] [3,5,7,10,13,17,27] (by decide +kernel)
    (branch746 sh nf)
    (branch747 sh nf)
    (branch748 sh nf)
    (branch749 sh nf)

theorem branch751 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,6,11,20,24,27],[0,8,13,18,22,25,27],[1,6,12,16,20,23,26],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,10,15,19,21,27],[3,4,6,11,20,24,27],[3,6,8,11,14,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,12,16,22,24],[3,6,8,11,14,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch752 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,13,18,22,25,27],[1,6,12,16,20,23,26],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,15,19,21,25] [1,7,8,13,18,22,26] [2,5,10,14,16,17,23] [3,4,6,11,20,24,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch751 sh nf)

theorem branch753 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,14,16,21,24],[1,6,12,16,20,23,26],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,14,17,18,21,27] [1,5,8,15,19,22,25] [2,4,11,12,20,23,26] [3,6,7,10,13,16,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,14,17,18,21,27],[1,6,10,14,16,21,24],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,8,15,19,22,25],[1,6,10,14,16,21,24],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,11,12,20,23,26],[1,6,10,14,16,21,24],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,7,10,13,16,24],[1,6,10,14,16,21,24],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch754 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,12,19,23,26],[1,6,12,16,20,23,26],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,18,20,26,27] [1,7,8,15,17,22,25] [2,4,6,14,19,21,23] [3,5,10,11,13,16,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,8,15,17,22,25],[2,4,7,12,19,23,26],[1,6,12,16,20,23,26],[3,6,8,11,14,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch755 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,9,11,15,17,20],[1,6,12,16,20,23,26],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,15,17,24,25,27] [1,7,11,12,18,22,26] [2,5,8,10,14,19,20] [3,4,6,13,16,21,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,10,14,19,20],[1,6,12,16,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,6,13,16,21,23],[3,5,9,11,15,17,20],[1,6,12,16,20,23,26],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

end EMC.General.Mixed
