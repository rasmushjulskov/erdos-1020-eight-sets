import Link02

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch126 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,7,11,20,25,27],[0,3,9,17,21,24,26],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,13,17,23,27],[2,5,7,11,20,25,27],[0,3,9,17,21,24,26],[2,6,9,12,17,21,25],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,14,18,21,25],[2,5,7,11,20,25,27],[0,3,9,17,21,24,26],[2,6,9,12,17,21,25],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[2,5,7,11,20,25,27],[0,3,9,17,21,24,26],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,16,22,24],[2,5,7,11,20,25,27],[0,3,9,17,21,24,26],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch127 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,9,17,21,24,26],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,8,10,14,16,19,22] [0,6,12,15,17,21,24] [1,4,9,13,18,23,26] [2,5,7,11,20,25,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,8,10,14,16,19,22],[0,3,9,17,21,24,26],[2,6,9,12,17,21,25],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (branch125 sh nf)
    (fun h => finish sh (shorten h [[1,4,9,13,18,23,26],[0,3,9,17,21,24,26],[2,6,9,12,17,21,25],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (branch126 sh nf)

theorem branch128 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,9,17,22,25,26],[1,4,7,14,20,25,27],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[0,2,9,17,22,25,26],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[0,2,9,17,22,25,26],[1,4,7,14,20,25,27],[2,6,9,12,17,21,25],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,2,9,17,22,25,26],[1,4,7,14,20,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch129 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,7,14,20,25,27],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,9,17,22,25,26] [1,3,8,12,20,24,27] [5,7,10,13,15,18,23] [4,6,11,14,16,19,21] (by decide +kernel)
    (branch128 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch130 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,9,14,16,21,24],[0,6,13,15,18,20,23],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,5,9,14,16,21,24],[0,6,13,15,18,20,23],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[3,5,9,14,16,21,24],[0,6,13,15,18,20,23],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch131 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,11,15,19,23,26],[0,6,13,15,18,20,23],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[2,4,11,15,19,23,26],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[2,4,11,15,19,23,26],[0,6,13,15,18,20,23],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch132 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,13,15,18,20,23],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,10,13,17,20,25] [1,6,8,12,18,22,27] [3,5,9,14,16,21,24] [2,4,11,15,19,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,10,13,17,20,25],[0,6,13,15,18,20,23],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch130 sh nf)
    (branch131 sh nf)

theorem branch133 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,11,13,17,22,25],[1,4,9,16,21,24,26],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[0,9,11,13,17,22,25],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,9,11,13,17,22,25],[1,4,9,16,21,24,26],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch134 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,16,21,24,26],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,7,15,18,21,24] [2,4,8,14,19,23,27] [1,6,10,12,16,20,26] [0,9,11,13,17,22,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch133 sh nf)

theorem branch135 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,8,12,15,20,24],[2,5,8,11,19,25,27],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[3,7,8,12,15,20,24],[2,5,8,11,19,25,27],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch136 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,11,16,18,22,26],[2,5,8,11,19,25,27],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,14,19,22,27] [1,5,10,13,16,23,25] [2,6,8,15,18,20,24] [3,4,9,12,17,21,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,16,23,25],[2,4,11,16,18,22,26],[2,5,8,11,19,25,27],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch137 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,11,19,25,27],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,7,8,12,15,20,24] [0,6,10,13,19,23,27] [1,5,9,14,17,21,25] [2,4,11,16,18,22,26] (by decide +kernel)
    (branch135 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,14,17,21,25],[2,5,8,11,19,25,27],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (branch136 sh nf)

theorem branch138 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,10,12,14,17,22],[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,15,17,22,24] [3,5,8,13,18,21,26] [1,6,9,12,16,20,25] [2,4,10,14,19,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,11,15,17,22,24],[3,7,10,12,14,17,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,8,13,18,21,26],[3,7,10,12,14,17,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,9,12,16,20,25],[3,7,10,12,14,17,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,10,14,19,23,27],[3,7,10,12,14,17,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch139 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,8,10,12,15,18,22],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,13,15,18,20,23] [1,4,9,16,21,24,26] [2,5,8,11,19,25,27] [3,7,10,12,14,17,22] (by decide +kernel)
    (branch132 sh nf)
    (branch134 sh nf)
    (branch137 sh nf)
    (branch138 sh nf)

theorem branch140 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,15,20,24,27],[2,6,11,13,16,19,23],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,10,12,16,23,24] [1,6,8,13,18,22,27] [0,7,11,15,19,21,26] [2,5,9,14,17,20,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch141 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,10,13,18,22,25],[2,6,11,13,16,19,23],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[2,6,11,13,16,19,23],[2,6,9,12,17,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[0,6,10,13,18,22,25],[2,6,11,13,16,19,23],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,6,10,13,18,22,25],[2,6,11,13,16,19,23],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[0,6,10,13,18,22,25],[2,6,11,13,16,19,23],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch142 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,12,16,19,23,26],[2,6,11,13,16,19,23],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,14,19,22,27] [1,5,10,13,16,23,25] [2,6,8,15,18,20,24] [3,4,9,12,17,21,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,16,23,25],[1,3,12,16,19,23,26],[2,6,11,13,16,19,23],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch143 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,9,11,14,17,21],[2,6,11,13,16,19,23],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,9,13,19,22,27] [3,4,10,14,16,23,26] [1,6,8,12,17,20,24] [0,7,11,15,18,21,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,8,12,17,20,24],[5,7,9,11,14,17,21],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,15,18,21,25],[5,7,9,11,14,17,21],[2,6,11,13,16,19,23],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch144 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,11,13,16,19,23],[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,8,15,20,24,27] [0,6,10,13,18,22,25] [1,3,12,16,19,23,26] [5,7,9,11,14,17,21] (by decide +kernel)
    (branch140 sh nf)
    (branch141 sh nf)
    (branch142 sh nf)
    (branch143 sh nf)

theorem branch145 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,9,12,17,21,25],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,3,9,17,21,24,26] [1,4,7,14,20,25,27] [5,8,10,12,15,18,22] [2,6,11,13,16,19,23] (by decide +kernel)
    (branch127 sh nf)
    (branch129 sh nf)
    (branch139 sh nf)
    (branch144 sh nf)

theorem branch146 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,5,17,24,25,27],[1,5,10,13,17,22,25],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[0,2,5,17,24,25,27],[1,5,10,13,17,22,25],[1,4,8,14,19,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,2,5,17,24,25,27],[1,5,10,13,17,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch147 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,8,10,13,15,20,23],[1,5,10,13,17,22,25],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,8,13,19,22,24] [0,6,11,15,17,23,26] [1,7,10,14,16,20,25] [3,5,9,12,18,21,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,4,8,13,19,22,24],[4,8,10,13,15,20,23],[1,5,10,13,17,22,25],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,15,17,23,26],[4,8,10,13,15,20,23],[1,5,10,13,17,22,25],[1,4,8,14,19,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,14,16,20,25],[4,8,10,13,15,20,23],[1,5,10,13,17,22,25],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,9,12,18,21,27],[4,8,10,13,15,20,23],[1,5,10,13,17,22,25],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch148 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,9,12,14,16,19,21],[1,5,10,13,17,22,25],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,9,13,17,20,25] [0,6,11,14,18,23,27] [1,5,10,15,16,21,24] [3,4,8,12,19,22,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,14,18,23,27],[3,9,12,14,16,19,21],[1,5,10,13,17,22,25],[1,4,8,14,19,24,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch149 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,13,17,22,25],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,5,17,24,25,27] [1,6,7,11,18,22,26] [4,8,10,13,15,20,23] [3,9,12,14,16,19,21] (by decide +kernel)
    (branch146 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch147 sh nf)
    (branch148 sh nf)

theorem branch150 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,14,17,19,23,26],[3,6,11,14,16,19,24],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,14,16,23,24] [0,6,10,15,18,21,25] [2,5,11,12,19,20,26] [1,7,9,13,17,22,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,15,18,21,25],[0,2,14,17,19,23,26],[3,6,11,14,16,19,24],[1,4,8,14,19,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch151 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,9,12,15,21,25],[3,6,11,14,16,19,24],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,9,12,17,23,26] [1,5,11,14,16,21,25] [3,4,8,13,18,20,27] [0,7,10,15,19,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch152 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,11,18,22,27],[3,6,11,14,16,19,24],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,8,13,18,20,24] [3,6,10,12,16,21,25] [1,5,9,15,17,22,26] [0,7,11,14,19,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,4,8,13,18,20,24],[3,5,8,11,18,22,27],[3,6,11,14,16,19,24],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch153 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,11,14,16,19,24],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,14,17,19,23,26] [1,6,10,13,16,20,24] [4,7,9,12,15,21,25] [3,5,8,11,18,22,27] (by decide +kernel)
    (branch150 sh nf)
    (fun h => finish sh (shorten h [[1,6,10,13,16,20,24],[3,6,11,14,16,19,24],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (branch151 sh nf)
    (branch152 sh nf)

theorem branch154 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,11,15,18,20,23],[0,2,8,18,21,23,26],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[2,4,11,15,18,20,23],[0,2,8,18,21,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[2,4,11,15,18,20,23],[0,2,8,18,21,23,26],[1,4,8,14,19,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,17,23,25],[2,4,11,15,18,20,23],[0,2,8,18,21,23,26],[1,4,8,14,19,24,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch155 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,12,19,24,26],[0,2,8,18,21,23,26],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,9,12,16,21,27],[0,7,10,12,19,24,26],[0,2,8,18,21,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[0,7,10,12,19,24,26],[0,2,8,18,21,23,26],[1,4,8,14,19,24,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,11,13,17,22,26],[0,7,10,12,19,24,26],[0,2,8,18,21,23,26],[1,4,8,14,19,24,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,14,19,20,24],[0,7,10,12,19,24,26],[0,2,8,18,21,23,26],[1,4,8,14,19,24,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch156 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,9,14,16,21,25],[0,2,8,18,21,23,26],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,9,14,16,20,26] [3,6,10,12,17,23,24] [2,7,11,13,18,21,25] [0,4,8,15,19,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,5,9,14,16,20,26],[3,5,9,14,16,21,25],[0,2,8,18,21,23,26],[1,4,8,14,19,24,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,10,12,17,23,24],[3,5,9,14,16,21,25],[0,2,8,18,21,23,26],[1,4,8,14,19,24,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,8,15,19,22,27],[3,5,9,14,16,21,25],[0,2,8,18,21,23,26],[1,4,8,14,19,24,27]] (by decide +kernel)) (by decide +kernel))

theorem branch157 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,8,18,21,23,26],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,8,13,17,22,27] [2,4,11,15,18,20,23] [0,7,10,12,19,24,26] [3,5,9,14,16,21,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch154 sh nf)
    (branch155 sh nf)
    (branch156 sh nf)

theorem branch158 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,15,17,21,25],[4,7,9,12,15,20,27],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,11,16,19,22,27] [1,6,10,13,20,21,23] [2,7,12,14,17,18,24] [3,5,8,9,15,25,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,11,16,19,22,27],[1,4,10,15,17,21,25],[4,7,9,12,15,20,27],[1,4,8,14,19,24,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,8,9,15,25,26],[1,4,10,15,17,21,25],[4,7,9,12,15,20,27],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch159 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,9,13,19,23,27],[4,7,9,12,15,20,27],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,11,17,21,26,27] [1,4,6,12,20,24,25] [5,8,9,13,15,18,23] [3,7,10,14,16,19,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,6,12,20,24,25],[0,7,9,13,19,23,27],[4,7,9,12,15,20,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,7,10,14,16,19,22],[0,7,9,13,19,23,27],[4,7,9,12,15,20,27],[1,4,8,14,19,24,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch160 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,12,14,16,20,24],[4,7,9,12,15,20,27],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,12,17,20,26,27] [1,5,8,11,21,24,25] [4,6,10,13,15,18,23] [3,7,9,14,16,19,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch161 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,11,18,22,26],[4,7,9,12,15,20,27],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,1,11,18,24,26,27] [2,7,8,10,12,22,25] [5,6,9,14,17,19,21] [3,4,13,15,16,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,8,10,12,22,25],[3,5,8,11,18,22,26],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch162 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,9,12,15,20,27],[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,10,15,17,21,25] [0,7,9,13,19,23,27] [2,6,12,14,16,20,24] [3,5,8,11,18,22,26] (by decide +kernel)
    (branch158 sh nf)
    (branch159 sh nf)
    (branch160 sh nf)
    (branch161 sh nf)

theorem branch163 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,14,19,24,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,10,13,17,22,25] [3,6,11,14,16,19,24] [0,2,8,18,21,23,26] [4,7,9,12,15,20,27] (by decide +kernel)
    (branch149 sh nf)
    (branch153 sh nf)
    (branch157 sh nf)
    (branch162 sh nf)

theorem branch164 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,13,15,18,21,24],[4,6,8,11,15,21,26],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,13,16,23,27] [3,4,10,15,18,20,24] [2,7,8,12,17,21,26] [1,5,9,14,19,22,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,11,13,16,23,27],[0,6,13,15,18,21,24],[4,6,8,11,15,21,26],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,14,19,22,25],[0,6,13,15,18,21,24],[4,6,8,11,15,21,26],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch165 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,9,16,20,25,27],[4,6,8,11,15,21,26],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,14,19,22,27] [1,5,10,13,16,23,25] [2,6,8,15,18,20,24] [3,4,9,12,17,21,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,16,23,25],[1,4,9,16,20,25,27],[4,6,8,11,15,21,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch166 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,11,17,22,26],[4,6,8,11,15,21,26],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,10,15,17,21,26] [2,7,9,12,19,20,24] [3,4,8,14,18,23,25] [0,5,11,13,16,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,10,15,17,21,26],[2,5,8,11,17,22,26],[4,6,8,11,15,21,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,9,12,19,20,24],[2,5,8,11,17,22,26],[4,6,8,11,15,21,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,14,18,23,25],[2,5,8,11,17,22,26],[4,6,8,11,15,21,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,11,13,16,22,27],[2,5,8,11,17,22,26],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch167 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,10,12,14,19,23],[4,6,8,11,15,21,26],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,14,19,22,27] [1,5,10,13,16,23,25] [2,6,8,15,18,20,24] [3,4,9,12,17,21,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,11,14,19,22,27],[3,7,10,12,14,19,23],[4,6,8,11,15,21,26],[2,5,9,13,18,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,16,23,25],[3,7,10,12,14,19,23],[4,6,8,11,15,21,26],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,12,17,21,26],[3,7,10,12,14,19,23],[4,6,8,11,15,21,26],[2,5,9,13,18,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

end EMC.General.Mixed
