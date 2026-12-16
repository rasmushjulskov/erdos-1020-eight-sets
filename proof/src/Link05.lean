import Link04

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch210 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,9,12,14,18,24],[1,6,8,14,18,23,27],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,10,12,18,22,26] [0,6,11,15,17,20,25] [1,4,8,14,16,21,24] [3,5,9,13,19,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,8,14,16,21,24],[0,7,11,14,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,9,13,19,23,27],[5,6,9,12,14,18,24],[1,6,8,14,18,23,27],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch211 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,16,19,22,26],[1,6,8,14,18,23,27],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[0,7,11,14,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[1,4,10,16,19,22,26],[1,6,8,14,18,23,27],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,11,12,19,22,24],[1,4,10,16,19,22,26],[1,6,8,14,18,23,27],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,17,23,25],[1,4,10,16,19,22,26],[1,6,8,14,18,23,27],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch212 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,8,14,18,23,27],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,7,8,11,15,21,25] [5,6,9,12,14,18,24] [0,2,13,17,20,23,27] [1,4,10,16,19,22,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,7,8,11,15,21,25],[1,6,8,14,18,23,27],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (branch210 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch211 sh nf)

theorem branch213 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,10,11,14,18,20],[2,5,10,13,17,21,25],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[5,6,10,11,14,18,20],[2,5,10,13,17,21,25],[0,7,11,14,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[5,6,10,11,14,18,20],[2,5,10,13,17,21,25],[0,7,11,14,16,20,24],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[5,6,10,11,14,18,20],[2,5,10,13,17,21,25],[0,7,11,14,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[5,6,10,11,14,18,20],[2,5,10,13,17,21,25],[0,7,11,14,16,20,24],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch214 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,10,13,17,21,25],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,8,12,17,21,25] [5,6,10,11,14,18,20] [0,3,13,16,19,23,27] [1,4,9,15,22,24,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch213 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch215 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,7,9,12,15,20,24] [0,4,11,16,19,22,26] [1,6,8,14,18,23,27] [2,5,10,13,17,21,25] (by decide +kernel)
    (branch205 sh nf)
    (branch209 sh nf)
    (branch212 sh nf)
    (branch214 sh nf)

theorem branch216 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,15,17,20,23],[2,6,10,13,16,19,24],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,8,13,18,21,26] [0,4,10,15,17,22,25] [1,7,9,14,19,23,24] [3,5,11,12,16,20,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,6,8,13,18,21,26],[0,8,12,15,17,20,23],[2,6,10,13,16,19,24],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,17,22,25],[2,6,10,13,16,19,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,14,19,23,24],[0,8,12,15,17,20,23],[2,6,10,13,16,19,24],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch217 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,7,14,18,24,27],[2,6,10,13,16,19,24],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,11,14,16,20,25] [2,5,8,13,19,23,27] [3,7,9,12,17,22,26] [0,6,10,15,18,21,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,4,11,14,16,20,25],[3,6,7,14,18,24,27],[2,6,10,13,16,19,24],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,13,19,23,27],[2,6,10,13,16,19,24],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,15,18,21,24],[3,6,7,14,18,24,27],[2,6,10,13,16,19,24],[1,4,10,15,19,22,25]] (by decide +kernel)) (by decide +kernel))

theorem branch218 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,13,16,19,24],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,15,17,20,23] [2,4,10,11,16,21,25] [1,5,9,13,19,22,26] [3,6,7,14,18,24,27] (by decide +kernel)
    (branch216 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch217 sh nf)

theorem branch219 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,14,18,21,26],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[1,4,8,14,18,21,26],[1,4,7,14,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[1,4,8,14,18,21,26],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,11,12,19,22,24],[1,4,8,14,18,21,26],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,17,23,25],[1,4,8,14,18,21,26],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch220 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,9,12,17,23,27],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,8,12,18,21,25],[2,6,9,12,17,23,27],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,13,19,20,26],[2,6,9,12,17,23,27],[1,4,7,14,21,25,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,16,23,27],[2,6,9,12,17,23,27],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch221 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,15,19,22,24],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,11,14,16,20,25] [2,5,8,13,19,23,27] [3,7,9,12,17,22,26] [0,6,10,15,18,21,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,4,11,14,16,20,25],[0,7,11,15,19,22,24],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,15,18,21,24],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch222 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,10,13,16,20,25],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,8,13,19,22,24] [0,6,11,15,17,23,26] [1,7,10,14,16,20,25] [3,5,9,12,18,21,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,4,8,13,19,22,24],[3,5,10,13,16,20,25],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,15,17,23,26],[3,5,10,13,16,20,25],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,14,16,20,25],[3,5,10,13,16,20,25],[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch223 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,7,14,21,25,27],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,8,14,18,21,26] [2,6,9,12,17,23,27] [0,7,11,15,19,22,24] [3,5,10,13,16,20,25] (by decide +kernel)
    (branch219 sh nf)
    (branch220 sh nf)
    (branch221 sh nf)
    (branch222 sh nf)

theorem branch224 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,13,17,23,27],[3,5,9,12,18,22,26],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,19,21,25] [0,7,11,15,18,23,27] [2,6,9,12,16,22,24] [1,5,10,14,17,20,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,9,12,16,22,24],[1,5,9,13,17,23,27],[3,5,9,12,18,22,26],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch225 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,9,10,14,22,26],[0,7,11,15,18,22,25],[3,5,9,12,18,22,26],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[4,7,9,10,14,22,26],[0,7,11,15,18,22,25],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,7,11,15,18,22,25],[3,5,9,12,18,22,26],[1,4,10,15,19,22,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[4,7,9,10,14,22,26],[0,7,11,15,18,22,25],[3,5,9,12,18,22,26],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch226 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,15,18,22,25],[3,5,9,12,18,22,26],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,8,12,23,25,27] [1,2,13,17,19,20,24] [3,5,11,15,16,18,21] [4,7,9,10,14,22,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch225 sh nf)

theorem branch227 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,10,12,16,20,24],[3,5,9,12,18,22,26],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,19,21,25] [0,7,11,15,18,23,27] [2,6,9,12,16,22,24] [1,5,10,14,17,20,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch228 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,14,19,21,26],[3,5,9,12,18,22,26],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,8,13,18,20,24] [3,6,10,12,16,21,25] [1,5,9,15,17,22,26] [0,7,11,14,19,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,4,8,13,18,20,24],[3,5,9,12,18,22,26],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch229 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,9,12,18,22,26],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,9,13,17,23,27] [0,7,11,15,18,22,25] [3,6,10,12,16,20,24] [2,4,8,14,19,21,26] (by decide +kernel)
    (branch224 sh nf)
    (branch226 sh nf)
    (branch227 sh nf)
    (branch228 sh nf)

theorem branch230 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,12,17,22,26],[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,10,13,16,22,27] [2,4,9,15,18,21,24] [3,5,8,14,19,23,25] [0,7,11,12,17,20,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch231 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,11,14,18,21,25],[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,12,19,20,25] [3,6,9,15,18,21,26] [1,4,8,13,17,23,27] [2,5,10,14,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,11,12,19,20,25],[0,4,11,14,18,21,25],[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,9,15,18,21,26],[0,4,11,14,18,21,25],[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,8,13,17,23,27],[0,4,11,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,10,14,16,22,24],[0,4,11,14,18,21,25],[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch232 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,13,16,20,24],[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,8,13,18,21,26] [0,4,10,15,17,22,25] [1,7,9,14,19,23,24] [3,5,11,12,16,20,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,6,8,13,18,21,26],[2,6,10,13,16,20,24],[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,17,22,25],[2,6,10,13,16,20,24],[0,8,11,15,17,20,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,14,19,23,24],[2,6,10,13,16,20,24],[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch233 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,8,15,19,23,27],[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,14,16,23,24] [0,6,10,15,18,21,25] [2,5,11,12,19,20,26] [1,7,9,13,17,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,14,16,23,24],[1,5,8,15,19,23,27],[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,17,22,27],[1,5,8,15,19,23,27],[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch234 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,11,15,17,20,23],[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,7,9,12,17,22,26] [0,4,11,14,18,21,25] [2,6,10,13,16,20,24] [1,5,8,15,19,23,27] (by decide +kernel)
    (branch230 sh nf)
    (branch231 sh nf)
    (branch232 sh nf)
    (branch233 sh nf)

theorem branch235 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,15,19,22,25],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,10,13,16,19,24] [1,4,7,14,21,25,27] [3,5,9,12,18,22,26] [0,8,11,15,17,20,23] (by decide +kernel)
    (branch218 sh nf)
    (branch223 sh nf)
    (branch229 sh nf)
    (branch234 sh nf)

theorem branch236 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,9,13,18,23,26] [3,6,8,12,17,21,27] [0,7,11,14,16,20,24] [1,4,10,15,19,22,25] (by decide +kernel)
    (branch182 sh nf)
    (branch201 sh nf)
    (branch215 sh nf)
    (branch235 sh nf)

theorem branch237 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,10,14,17,21,25],[0,3,10,15,20,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,11,12,18,20,24] [0,4,9,14,19,23,27] [2,5,8,15,17,22,26] [1,7,10,13,16,21,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,6,11,12,18,20,24],[0,5,10,14,17,21,25],[0,3,10,15,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,9,14,19,23,27],[0,5,10,14,17,21,25],[0,3,10,15,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,15,17,22,26],[0,5,10,14,17,21,25],[0,3,10,15,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,16,21,25],[0,5,10,14,17,21,25],[0,3,10,15,20,23,26]] (by decide +kernel)) (by decide +kernel))

theorem branch238 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,11,15,16,20,24],[1,4,7,15,19,24,27],[0,3,10,15,20,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[3,7,11,15,16,20,24],[0,3,10,15,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[3,7,11,15,16,20,24],[1,4,7,15,19,24,27],[0,3,10,15,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,11,12,19,22,24],[3,7,11,15,16,20,24],[1,4,7,15,19,24,27],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,17,23,25],[3,7,11,15,16,20,24],[1,4,7,15,19,24,27],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch239 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,7,15,19,24,27],[0,3,10,15,20,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,7,11,15,16,20,24] [2,6,10,13,17,21,25] [1,4,9,12,19,23,27] [0,5,8,14,18,22,26] (by decide +kernel)
    (branch238 sh nf)
    (fun h => finish sh (shorten h [[2,6,10,13,17,21,25],[1,4,7,15,19,24,27],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,12,19,23,27],[1,4,7,15,19,24,27],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,8,14,18,22,26],[1,4,7,15,19,24,27],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch240 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,12,16,22,25],[3,8,11,13,16,20,23],[0,3,10,15,20,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,7,9,12,16,22,25],[3,8,11,13,16,20,23],[0,3,10,15,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[3,7,9,12,16,22,25],[3,8,11,13,16,20,23],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,3,10,15,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[3,7,9,12,16,22,25],[3,8,11,13,16,20,23],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch241 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,14,19,23,27],[3,8,11,13,16,20,23],[0,3,10,15,20,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,14,16,23,24] [0,6,10,15,18,21,25] [2,5,11,12,19,20,26] [1,7,9,13,17,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,14,16,23,24],[3,8,11,13,16,20,23],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,15,18,21,25],[2,6,8,14,19,23,27],[3,8,11,13,16,20,23],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,12,19,20,26],[2,6,8,14,19,23,27],[3,8,11,13,16,20,23],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,17,22,27],[2,6,8,14,19,23,27],[3,8,11,13,16,20,23],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch242 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,8,11,13,16,20,23],[0,3,10,15,20,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,7,9,12,16,22,25] [0,4,11,15,18,20,24] [1,5,10,13,17,21,26] [2,6,8,14,19,23,27] (by decide +kernel)
    (branch240 sh nf)
    (fun h => finish sh (shorten h [[0,4,11,15,18,20,24],[3,8,11,13,16,20,23],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,17,21,26],[3,8,11,13,16,20,23],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (branch241 sh nf)

theorem branch243 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,9,12,14,16,20,21],[2,6,9,12,18,22,26],[0,3,10,15,20,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,11,14,17,22,24] [3,6,8,12,18,21,25] [1,4,9,13,19,20,26] [0,7,10,15,16,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,5,11,14,17,22,24],[4,9,12,14,16,20,21],[2,6,9,12,18,22,26],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,8,12,18,21,25],[4,9,12,14,16,20,21],[2,6,9,12,18,22,26],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,13,19,20,26],[4,9,12,14,16,20,21],[2,6,9,12,18,22,26],[0,3,10,15,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,15,16,23,27],[4,9,12,14,16,20,21],[2,6,9,12,18,22,26],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch244 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,9,12,18,22,26],[0,3,10,15,20,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,3,5,13,24,25,27] [1,6,7,11,18,23,26] [4,9,12,14,16,20,21] [2,8,10,15,17,19,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,3,5,13,24,25,27],[2,6,9,12,18,22,26],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,7,11,18,23,26],[2,6,9,12,18,22,26],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (branch243 sh nf)
    (fun h => finish sh (shorten h [[2,8,10,15,17,19,22],[2,6,9,12,18,22,26],[0,3,10,15,20,23,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch245 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,10,15,20,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,21,25] [1,4,7,15,19,24,27] [3,8,11,13,16,20,23] [2,6,9,12,18,22,26] (by decide +kernel)
    (branch237 sh nf)
    (branch239 sh nf)
    (branch242 sh nf)
    (branch244 sh nf)

theorem branch246 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,9,12,17,21,25] [1,4,8,14,19,24,27] [5,7,11,13,16,18,22] [0,3,10,15,20,23,26] (by decide +kernel)
    (branch145 sh nf)
    (branch163 sh nf)
    (branch236 sh nf)
    (branch245 sh nf)

theorem branch247 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,8,11,16,20,24],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,12,17,18,20,24] [1,5,10,11,21,22,26] [2,4,15,16,19,23,27] [3,7,8,9,13,14,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,12,17,18,20,24],[0,7,8,11,16,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,11,21,22,26],[0,7,8,11,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,15,16,19,23,27],[0,7,8,11,16,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,7,8,9,13,14,25],[0,7,8,11,16,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch248 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,9,12,17,23,26],[2,4,12,15,19,23,26],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,10,15,19,21,27],[0,7,9,12,17,23,26],[2,4,12,15,19,23,26],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,12,16,22,24],[0,7,11,15,17,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,14,18,23,25],[0,7,9,12,17,23,26],[2,4,12,15,19,23,26],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch249 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,13,16,20,25],[2,4,12,15,19,23,26],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[2,6,10,13,16,20,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[2,6,10,13,16,20,25],[2,4,12,15,19,23,26],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[2,6,10,13,16,20,25],[2,4,12,15,19,23,26],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch250 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,12,15,19,23,26],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,11,15,18,22,27] [0,7,9,12,17,23,26] [2,6,10,13,16,20,25] [3,5,8,14,19,21,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch248 sh nf)
    (branch249 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch251 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,11,15,19,23,26],[3,5,10,14,18,21,25],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,9,15,18,23,24] [0,6,10,12,19,21,26] [1,7,8,14,17,20,25] [3,4,11,13,16,22,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,12,19,21,26],[1,5,11,15,19,23,26],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,8,14,17,20,25],[1,5,11,15,19,23,26],[3,5,10,14,18,21,25],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

end EMC.General.Mixed
