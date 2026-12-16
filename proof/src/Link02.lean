import Link01

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch84 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,13,18,22,25],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,6,15,24,25,27] [1,5,7,11,19,21,26] [4,9,12,14,16,18,22] [3,8,10,13,17,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch82 sh nf)
    (branch83 sh nf)

theorem branch85 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,15,19,24,27],[3,7,9,12,16,21,27],[2,6,11,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,7,9,12,16,21,27],[2,6,11,14,17,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,7,11,15,19,24,27],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch86 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,12,16,21,27],[2,6,11,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,8,14,17,20,25] [2,4,9,13,18,22,26] [0,7,11,15,19,24,27] [3,5,10,12,16,21,23] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,8,14,17,20,25],[3,7,9,12,16,21,27],[2,6,11,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch85 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch87 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,13,19,20,23],[0,6,11,15,19,23,26],[2,6,11,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,9,12,16,21,27],[3,7,9,13,19,20,23],[0,6,11,15,19,23,26],[2,6,11,14,17,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[3,7,9,13,19,20,23],[2,6,11,14,17,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch88 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,11,15,19,23,26],[2,6,11,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,8,12,18,24,27] [1,4,10,15,16,21,26] [0,5,11,14,17,22,25] [3,7,9,13,19,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,11,14,17,22,25],[2,6,11,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (branch87 sh nf)

theorem branch89 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,14,17,20,24],[2,6,11,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,9,13,18,22,26] [3,5,8,14,16,20,25] [0,7,11,15,17,23,24] [1,4,10,12,19,21,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,6,9,13,18,22,26],[1,4,10,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,8,14,16,20,25],[1,4,10,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,15,17,23,24],[1,4,10,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,10,12,19,21,27],[1,4,10,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))

theorem branch90 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,13,18,22,25],[2,6,11,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,14,16,18,22,26] [1,7,9,13,17,19,27] [2,8,10,11,15,21,25] [3,5,6,12,20,23,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch91 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,11,14,17,20,24],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,7,9,12,16,21,27] [0,6,11,15,19,23,26] [1,4,10,14,17,20,24] [2,5,8,13,18,22,25] (by decide +kernel)
    (branch86 sh nf)
    (branch88 sh nf)
    (branch89 sh nf)
    (branch90 sh nf)

theorem branch92 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,5,13,24,25,27],[0,4,10,15,19,23,27],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[0,3,5,13,24,25,27],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[0,3,5,13,24,25,27],[0,4,10,15,19,23,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,17,23,25],[0,3,5,13,24,25,27],[0,4,10,15,19,23,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch93 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,10,14,17,19,23],[0,4,10,15,19,23,27],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[4,7,10,14,17,19,23],[0,2,14,18,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch94 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,8,12,15,16,20,22],[0,4,10,15,19,23,27],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,14,16,23,24] [0,6,10,15,18,21,25] [2,5,11,12,19,20,26] [1,7,9,13,17,22,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch95 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,10,15,19,23,27],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,3,5,13,24,25,27] [1,6,9,11,18,21,26] [4,7,10,14,17,19,23] [2,8,12,15,16,20,22] (by decide +kernel)
    (branch92 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch93 sh nf)
    (branch94 sh nf)

theorem branch96 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,11,14,17,20,23],[3,7,9,12,16,21,26],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,16,19,22,26] [3,4,9,13,17,21,24] [2,6,8,12,18,20,27] [1,5,10,14,15,23,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch97 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,15,17,22,25],[0,7,10,15,19,24,26],[3,7,9,12,16,21,26],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[3,5,7,15,17,22,25],[3,7,9,12,16,21,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[3,5,7,15,17,22,25],[0,7,10,15,19,24,26],[3,7,9,12,16,21,26],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch98 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,15,19,24,26],[3,7,9,12,16,21,26],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,8,11,14,16,20,24] [2,4,9,12,18,23,26] [0,6,10,13,19,21,27] [3,5,7,15,17,22,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,13,19,21,27],[3,7,9,12,16,21,26],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (branch97 sh nf)

theorem branch99 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,12,18,22,27],[3,7,9,12,16,21,26],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,11,15,18,24,27] [1,5,6,9,17,19,25] [3,4,7,8,21,22,26] [2,12,13,14,16,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,6,9,17,19,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch100 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,12,16,21,26],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,9,13,16,21,25] [3,6,11,14,17,20,23] [0,7,10,15,19,24,26] [1,5,8,12,18,22,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch96 sh nf)
    (branch98 sh nf)
    (branch99 sh nf)

theorem branch101 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,8,13,18,22,25] [2,6,11,14,17,20,24] [0,4,10,15,19,23,27] [3,7,9,12,16,21,26] (by decide +kernel)
    (branch84 sh nf)
    (branch91 sh nf)
    (branch95 sh nf)
    (branch100 sh nf)

theorem branch102 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,14,18,21,25,26],[1,5,8,11,17,22,26],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,13,14,15,21,24] [6,8,9,11,16,17,25] [1,3,4,19,20,23,27] [0,5,10,12,18,22,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,10,12,18,22,26],[1,5,8,11,17,22,26],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))

theorem branch103 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,11,17,22,26],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,3,8,9,17,23,27] [4,7,10,13,15,19,22] [0,6,14,18,21,25,26] [2,5,11,12,16,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,3,8,9,17,23,27],[1,5,8,11,17,22,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch102 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch104 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,9,15,20,25,27],[0,7,14,18,21,24,27],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,14,16,18,22,26] [1,7,9,13,17,19,27] [2,8,10,11,15,21,25] [3,5,6,12,20,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,14,16,18,22,26],[0,6,9,15,20,25,27],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,8,10,11,15,21,25],[0,6,9,15,20,25,27],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,6,12,20,23,24],[0,6,9,15,20,25,27],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch105 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,12,16,18,22,24],[0,7,14,18,21,24,27],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,18,20,23,26] [1,7,8,14,15,19,24] [2,9,12,13,16,17,21] [3,4,5,11,22,25,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,10,18,20,23,26],[1,3,12,16,18,22,24],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,8,14,15,19,24],[1,3,12,16,18,22,24],[0,7,14,18,21,24,27],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch106 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,11,13,17,19,23],[0,7,14,18,21,24,27],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,15,19,21,27] [3,7,9,12,16,23,24] [2,4,10,13,18,20,25] [1,5,8,14,17,22,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,11,15,19,21,27],[2,5,11,13,17,19,23],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,8,14,17,22,26],[2,5,11,13,17,19,23],[0,7,14,18,21,24,27],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))

theorem branch107 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,8,10,14,21,26],[0,7,14,18,21,24,27],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,11,12,16,22,26] [2,5,9,13,18,21,24] [0,7,10,15,19,23,27] [3,4,8,14,17,20,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,19,23,27],[4,7,8,10,14,21,26],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch108 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,14,18,21,24,27],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,9,15,20,25,27] [1,3,12,16,18,22,24] [2,5,11,13,17,19,23] [4,7,8,10,14,21,26] (by decide +kernel)
    (branch104 sh nf)
    (branch105 sh nf)
    (branch106 sh nf)
    (branch107 sh nf)

theorem branch109 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,6,9,20,23,25],[2,4,9,12,16,22,26],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,19,20,24,25,27] [1,5,11,13,15,21,26] [2,4,7,10,16,17,22] [3,8,9,12,14,18,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,11,13,15,21,26],[3,5,6,9,20,23,25],[2,4,9,12,16,22,26],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,10,16,17,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,8,9,12,14,18,23],[3,5,6,9,20,23,25],[2,4,9,12,16,22,26],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))

theorem branch110 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,12,16,22,26],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,19,21,24,27] [1,7,10,13,14,17,26] [2,4,11,15,16,18,22] [3,5,6,9,20,23,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,14,17,26],[2,4,9,12,16,22,26],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch109 sh nf)

theorem branch111 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,13,17,20,23],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,3,10,12,17,21,26] [1,7,8,11,16,23,25] [4,5,6,14,15,19,22] [0,9,13,18,20,24,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,3,10,12,17,21,26],[1,5,10,13,17,20,23],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,8,11,16,23,25],[1,5,10,13,17,20,23],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[4,5,6,14,15,19,22],[1,5,10,13,17,20,23],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,9,13,18,20,24,27],[1,5,10,13,17,20,23],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))

theorem branch112 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,12,13,15,16,25],[3,6,8,11,15,19,25],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,6,8,11,15,19,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[1,6,12,13,15,16,25],[3,6,8,11,15,19,25],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[1,6,12,13,15,16,25],[3,6,8,11,15,19,25],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch113 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,15,19,25],[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,20,21,22,26] [1,6,12,13,15,16,25] [2,4,9,10,19,23,24] [3,5,7,11,17,18,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch112 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch114 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,13,16,20,24],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,14,18,21,24,27] [2,4,9,12,16,22,26] [1,5,10,13,17,20,23] [3,6,8,11,15,19,25] (by decide +kernel)
    (branch108 sh nf)
    (branch110 sh nf)
    (branch111 sh nf)
    (branch113 sh nf)

theorem branch115 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,14,19,23,26],[0,7,14,18,21,23,27],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,8,15,18,21,24] [1,7,9,14,16,20,25] [0,6,11,12,19,22,27] [2,4,10,13,17,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,8,15,18,21,24],[0,7,10,14,19,23,26],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,14,16,20,25],[0,7,10,14,19,23,26],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,12,19,22,27],[0,7,10,14,19,23,26],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,10,13,17,23,26],[0,7,10,14,19,23,26],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch116 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,12,15,17,20,24],[0,7,14,18,21,23,27],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,8,14,19,20,27] [2,6,9,13,17,21,24] [3,4,10,12,16,23,26] [0,7,11,15,18,22,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,9,13,17,21,24],[1,4,12,15,17,20,24],[0,7,14,18,21,23,27],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,15,18,22,25],[1,4,12,15,17,20,24],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))

theorem branch117 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,13,18,21,25],[0,7,14,18,21,23,27],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,2,8,19,20,23,26] [4,5,11,12,13,18,22] [0,6,9,17,21,25,27] [3,7,10,14,15,16,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,9,17,21,25,27],[2,5,9,13,18,21,25],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch118 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,16,22,27],[0,7,14,18,21,23,27],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,9,14,19,22,26] [1,4,10,15,16,23,27] [2,5,11,13,18,21,25] [3,6,8,12,17,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,9,14,19,22,26],[3,6,8,11,16,22,27],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch119 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,14,18,21,23,27],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,10,14,19,23,26] [1,4,12,15,17,20,24] [2,5,9,13,18,21,25] [3,6,8,11,16,22,27] (by decide +kernel)
    (branch115 sh nf)
    (branch116 sh nf)
    (branch117 sh nf)
    (branch118 sh nf)

theorem branch120 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,12,17,22,26],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,16,19,21,25,26] [1,6,10,11,12,20,27] [2,4,9,14,17,18,24] [3,5,7,13,15,22,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,11,12,20,27],[1,5,9,12,17,22,26],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,9,14,17,18,24],[1,5,9,12,17,22,26],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch121 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,10,13,16,19,24],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,20,21,24,26] [1,6,10,13,16,17,19] [2,4,9,11,15,22,27] [3,5,7,12,18,23,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,13,16,17,19],[2,4,10,13,16,19,24],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,9,11,15,22,27],[2,4,10,13,16,19,24],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch122 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,15,20,25],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,14,16,23,25,26] [1,4,6,15,18,21,27] [2,8,10,11,13,19,22] [3,5,7,12,17,20,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,6,15,18,21,27],[3,6,8,11,15,20,25],[4,7,10,12,15,19,23],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,8,10,11,13,19,22],[3,6,8,11,15,20,25],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch123 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,10,12,15,19,23],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,14,18,21,23,27] [1,5,9,12,17,22,26] [2,4,10,13,16,19,24] [3,6,8,11,15,20,25] (by decide +kernel)
    (branch119 sh nf)
    (branch120 sh nf)
    (branch121 sh nf)
    (branch122 sh nf)

theorem branch124 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,14,18,21,25,27] [1,5,8,11,17,22,26] [3,6,9,13,16,20,24] [4,7,10,12,15,19,23] (by decide +kernel)
    (branch101 sh nf)
    (branch103 sh nf)
    (branch114 sh nf)
    (branch123 sh nf)

theorem branch125 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,12,15,17,21,24],[0,3,9,17,21,24,26],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[0,3,9,17,21,24,26],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[0,6,12,15,17,21,24],[0,3,9,17,21,24,26],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,6,12,15,17,21,24],[0,3,9,17,21,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[0,6,12,15,17,21,24],[0,3,9,17,21,24,26],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))

end EMC.General.Mixed
