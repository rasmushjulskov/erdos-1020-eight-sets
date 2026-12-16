import Link00

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch42 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,7,17,21,26,27],[2,7,10,14,18,21,24],[0,4,8,15,19,22,26],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[0,2,7,17,21,26,27],[2,7,10,14,18,21,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[0,2,7,17,21,26,27],[2,7,10,14,18,21,24],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,11,12,19,22,24],[0,2,7,17,21,26,27],[2,7,10,14,18,21,24],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,17,23,25],[0,2,7,17,21,26,27],[2,7,10,14,18,21,24],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch43 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,10,14,18,21,24],[0,4,8,15,19,22,26],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,7,17,21,26,27] [1,5,9,12,18,24,25] [3,8,11,13,15,20,23] [4,6,10,14,16,19,22] (by decide +kernel)
    (branch42 sh nf)
    (fun h => finish sh (shorten h [[1,5,9,12,18,24,25],[2,7,10,14,18,21,24],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,8,11,13,15,20,23],[2,7,10,14,18,21,24],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[4,6,10,14,16,19,22],[2,7,10,14,18,21,24],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch44 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,9,13,16,22,26],[0,4,8,15,19,22,26],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,3,5,13,24,25,27] [1,7,9,11,18,21,26] [4,6,10,14,17,19,23] [2,8,12,15,16,20,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,3,5,13,24,25,27],[3,5,9,13,16,22,26],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,11,18,21,26],[3,5,9,13,16,22,26],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[4,6,10,14,17,19,23],[3,5,9,13,16,22,26],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,8,12,15,16,20,22],[3,5,9,13,16,22,26],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch45 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,11,19,23,27],[1,8,11,15,17,20,23],[0,4,8,15,19,22,26],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[1,8,11,15,17,20,23],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[3,5,8,11,19,23,27],[1,8,11,15,17,20,23],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[3,5,8,11,19,23,27],[1,8,11,15,17,20,23],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch46 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,11,15,17,20,23],[0,4,8,15,19,22,26],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,1,13,15,18,22,24] [4,6,10,12,17,20,26] [2,7,9,14,16,21,25] [3,5,8,11,19,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,1,13,15,18,22,24],[1,8,11,15,17,20,23],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[4,6,10,12,17,20,26],[1,8,11,15,17,20,23],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,9,14,16,21,25],[1,8,11,15,17,20,23],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (branch45 sh nf)

theorem branch47 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,8,15,19,22,26],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,6,12,19,25,27] [2,7,10,14,18,21,24] [3,5,9,13,16,22,26] [1,8,11,15,17,20,23] (by decide +kernel)
    (branch41 sh nf)
    (branch43 sh nf)
    (branch44 sh nf)
    (branch46 sh nf)

theorem branch48 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,11,13,15,18,22],[1,6,10,14,16,20,24],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,8,15,18,22,25] [3,4,11,12,17,23,24] [0,5,10,13,19,20,26] [2,6,9,14,16,21,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,7,8,15,18,22,25],[0,10,11,13,15,18,22],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,17,23,24],[0,10,11,13,15,18,22],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,10,13,19,20,26],[0,10,11,13,15,18,22],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,9,14,16,21,27],[0,10,11,13,15,18,22],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch49 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,6,9,12,17,19,25],[1,6,10,14,16,20,24],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,8,13,17,23,25] [1,5,10,14,16,22,24] [2,4,9,15,19,21,26] [0,7,11,12,18,20,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,6,8,13,17,23,25],[4,6,9,12,17,19,25],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,14,16,22,24],[4,6,9,12,17,19,25],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,9,15,19,21,26],[4,6,9,12,17,19,25],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,12,18,20,27],[4,6,9,12,17,19,25],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch50 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,14,20,23,26],[1,6,10,14,16,20,24],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,9,14,19,22,25] [1,4,8,15,18,23,26] [3,7,10,12,16,21,27] [2,5,11,13,17,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,9,14,19,22,25],[2,5,8,14,20,23,26],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,8,15,18,23,26],[2,5,8,14,20,23,26],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,7,10,12,16,21,27],[2,5,8,14,20,23,26],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,13,17,20,24],[2,5,8,14,20,23,26],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch51 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,14,16,20,24],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,11,13,15,18,22] [4,6,9,12,17,19,25] [2,5,8,14,20,23,26] [1,3,7,16,21,24,27] (by decide +kernel)
    (branch48 sh nf)
    (branch49 sh nf)
    (branch50 sh nf)
    (fun h => finish sh (shorten h [[1,3,7,16,21,24,27],[1,6,10,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch52 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,12,19,23,27],[0,3,7,17,21,25,27],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,9,10,11,14,22,23] [0,1,8,18,21,24,26] [4,5,6,15,17,20,25] [3,7,12,13,16,19,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch53 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,11,14,18,20,24],[3,7,10,13,16,20,26],[0,3,7,17,21,25,27],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[1,7,11,14,18,20,24],[3,7,10,13,16,20,26],[0,3,7,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,3,7,17,21,25,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[1,7,11,14,18,20,24],[3,7,10,13,16,20,26],[0,3,7,17,21,25,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch54 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,10,13,16,20,26],[0,3,7,17,21,25,27],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,9,15,19,22,25] [3,4,8,13,17,23,27] [2,5,10,12,16,21,26] [1,7,11,14,18,20,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch53 sh nf)

theorem branch55 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,14,17,21,25],[0,3,7,17,21,25,27],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,11,14,16,20,25] [2,5,8,13,19,23,27] [3,7,9,12,17,22,26] [0,6,10,15,18,21,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,4,11,14,16,20,25],[0,3,7,17,21,25,27],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,13,19,23,27],[1,4,11,14,17,21,25],[0,3,7,17,21,25,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,7,9,12,17,22,26],[1,4,11,14,17,21,25],[0,3,7,17,21,25,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,15,18,21,24],[1,4,11,14,17,21,25],[0,3,7,17,21,25,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch56 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,9,15,18,22,24],[0,3,7,17,21,25,27],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,10,12,18,20,25] [0,4,8,14,19,22,27] [1,5,9,15,17,21,26] [3,6,11,13,16,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,7,10,12,18,20,25],[0,6,9,15,18,22,24],[0,3,7,17,21,25,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,8,14,19,22,27],[0,6,9,15,18,22,24],[0,3,7,17,21,25,27],[2,6,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch57 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,7,17,21,25,27],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,8,12,19,23,27] [3,7,10,13,16,20,26] [1,4,11,14,17,21,25] [0,6,9,15,18,22,24] (by decide +kernel)
    (branch52 sh nf)
    (branch54 sh nf)
    (branch55 sh nf)
    (branch56 sh nf)

theorem branch58 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,15,21,25,27],[3,6,9,12,16,22,27],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,9,15,18,22,27] [2,5,8,13,19,23,26] [3,4,11,12,17,20,24] [1,6,10,14,16,21,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,14,16,21,25],[2,4,7,15,21,25,27],[3,6,9,12,16,22,27],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch59 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,14,17,20,24],[3,6,9,12,16,22,27],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,11,13,18,20,25] [0,7,10,14,17,21,27] [3,4,8,12,16,23,26] [2,5,9,15,19,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,12,16,23,26],[0,8,12,14,17,20,24],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch60 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,10,13,16,19,23],[3,6,9,12,16,22,27],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,10,15,17,21,26] [2,7,9,12,19,20,24] [3,4,8,14,18,23,25] [0,5,11,13,16,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,10,15,17,21,26],[3,5,10,13,16,19,23],[3,6,9,12,16,22,27],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,14,18,23,25],[3,5,10,13,16,19,23],[3,6,9,12,16,22,27],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,11,13,16,22,27],[3,5,10,13,16,19,23],[3,6,9,12,16,22,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch61 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,12,16,22,27],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,9,11,18,22,26] [2,4,7,15,21,25,27] [0,8,12,14,17,20,24] [3,5,10,13,16,19,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch58 sh nf)
    (branch59 sh nf)
    (branch60 sh nf)

theorem branch62 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,14,16,20,24],[0,8,11,14,17,20,23],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[1,4,11,14,16,20,24],[0,8,11,14,17,20,23],[4,9,11,13,15,19,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[1,4,11,14,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[1,4,11,14,16,20,24],[0,8,11,14,17,20,23],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch63 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,13,17,21,25],[0,8,11,14,17,20,23],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,8,13,18,21,26] [0,4,10,15,17,22,25] [1,7,9,14,19,23,24] [3,5,11,12,16,20,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,6,8,13,18,21,26],[0,7,10,13,17,21,25],[0,8,11,14,17,20,23],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,17,22,25],[0,7,10,13,17,21,25],[0,8,11,14,17,20,23],[4,9,11,13,15,19,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch64 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,15,19,23,26],[0,8,11,14,17,20,23],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,14,16,23,24] [0,6,10,15,18,21,25] [2,5,11,12,19,20,26] [1,7,9,13,17,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,14,16,23,24],[0,8,11,14,17,20,23],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch65 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,12,18,22,27],[0,8,11,14,17,20,23],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,10,14,19,22,25] [2,5,11,12,16,23,26] [0,7,9,13,18,21,27] [3,6,8,15,17,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,4,10,14,19,22,25],[3,6,9,12,18,22,27],[0,8,11,14,17,20,23],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch66 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,11,14,17,20,23],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,11,14,16,20,24] [0,7,10,13,17,21,25] [2,5,8,15,19,23,26] [3,6,9,12,18,22,27] (by decide +kernel)
    (branch62 sh nf)
    (branch63 sh nf)
    (branch64 sh nf)
    (branch65 sh nf)

theorem branch67 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,15,21,23,27],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,5,11,14,17,22,24],[1,5,8,15,21,23,27],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,8,12,18,21,25],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,13,19,20,26],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,16,23,27],[1,5,8,15,21,23,27],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch68 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,12,18,22,26],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,12,19,22,27] [2,6,11,15,16,20,24] [1,7,9,14,17,21,26] [0,5,10,13,18,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,12,19,22,27],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,11,15,16,20,24],[3,6,9,12,18,22,26],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,14,17,21,26],[3,6,9,12,18,22,26],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,10,13,18,23,25],[3,6,9,12,18,22,26],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch69 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,8,15,21,23,27] [2,4,10,13,16,20,25] [0,7,11,14,17,19,24] [3,6,9,12,18,22,26] (by decide +kernel)
    (branch67 sh nf)
    (fun h => finish sh (shorten h [[2,4,10,13,16,20,25],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,14,17,19,24],[1,5,10,13,18,21,25],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (branch68 sh nf)

theorem branch70 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,15,18,21,26],[2,4,7,15,19,24,26],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[1,5,8,15,18,21,26],[4,9,11,13,15,19,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,17,23,25],[1,5,8,15,18,21,26],[2,4,7,15,19,24,26],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch71 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,11,14,17,20,24],[2,4,7,15,19,24,26],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,8,13,18,21,26] [0,4,10,15,17,22,25] [1,7,9,14,19,23,24] [3,5,11,12,16,20,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,6,8,13,18,21,26],[2,4,11,14,17,20,24],[2,4,7,15,19,24,26],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,17,22,25],[2,4,11,14,17,20,24],[2,4,7,15,19,24,26],[4,9,11,13,15,19,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch72 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,12,16,23,27],[2,4,7,15,19,24,26],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,9,12,16,21,27],[2,4,7,15,19,24,26],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[3,6,9,12,16,23,27],[2,4,7,15,19,24,26],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch73 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,13,19,22,25],[2,4,7,15,19,24,26],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,9,12,16,21,27],[0,7,10,13,19,22,25],[2,4,7,15,19,24,26],[4,9,11,13,15,19,22],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[0,7,10,13,19,22,25],[2,4,7,15,19,24,26],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch74 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,15,19,24,26],[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,8,15,18,21,26] [2,4,11,14,17,20,24] [3,6,9,12,16,23,27] [0,7,10,13,19,22,25] (by decide +kernel)
    (branch70 sh nf)
    (branch71 sh nf)
    (branch72 sh nf)
    (branch73 sh nf)

theorem branch75 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,9,11,13,15,19,22],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,9,12,16,22,27] [0,8,11,14,17,20,23] [1,5,10,13,18,21,25] [2,4,7,15,19,24,26] (by decide +kernel)
    (branch61 sh nf)
    (branch66 sh nf)
    (branch69 sh nf)
    (branch74 sh nf)

theorem branch76 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,5,17,23,26,27],[2,5,8,12,18,23,26],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[2,5,8,12,18,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch77 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,8,10,13,15,20,24],[2,5,8,12,18,23,26],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,11,17,21,26,27] [1,4,8,12,20,24,25] [5,6,9,13,15,18,23] [3,7,10,14,16,19,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch78 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,9,12,14,16,19,22],[2,5,8,12,18,23,26],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,11,17,22,24,27] [1,4,8,12,20,25,26] [5,6,9,13,15,18,23] [3,7,10,14,16,19,21] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,7,10,14,16,19,21],[2,5,8,12,18,23,26],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch79 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,12,18,23,26],[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,5,17,23,26,27] [1,6,7,11,18,21,25] [4,8,10,13,15,20,24] [3,9,12,14,16,19,22] (by decide +kernel)
    (branch76 sh nf)
    (fun h => finish sh (shorten h [[1,6,7,11,18,21,25],[2,5,8,12,18,23,26],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (branch77 sh nf)
    (branch78 sh nf)

theorem branch80 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,14,18,21,25],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,10,14,16,20,24] [0,3,7,17,21,25,27] [4,9,11,13,15,19,22] [2,5,8,12,18,23,26] (by decide +kernel)
    (branch51 sh nf)
    (branch57 sh nf)
    (branch75 sh nf)
    (branch79 sh nf)

theorem branch81 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,7,11,13,16,20,24] [1,5,9,12,17,23,27] [0,4,8,15,19,22,26] [2,6,10,14,18,21,25] (by decide +kernel)
    (branch32 sh nf)
    (branch40 sh nf)
    (branch47 sh nf)
    (branch80 sh nf)

theorem branch82 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,9,12,14,16,18,22],[1,5,8,13,18,22,25],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,13,19,20,26],[4,9,12,14,16,18,22],[1,5,8,13,18,22,25],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,16,23,27],[4,9,12,14,16,18,22],[1,5,8,13,18,22,25],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))

theorem branch83 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,10,13,17,20,23],[1,5,8,13,18,22,25],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,8,12,18,21,25],[3,8,10,13,17,20,23],[1,5,8,13,18,22,25],[0,2,14,18,21,25,27],[1,4,8,14,20,24,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,13,19,20,26],[3,8,10,13,17,20,23],[1,5,8,13,18,22,25],[0,2,14,18,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,16,23,27],[3,8,10,13,17,20,23],[1,5,8,13,18,22,25],[0,2,14,18,21,25,27]] (by decide +kernel)) (by decide +kernel))

end EMC.General.Mixed
