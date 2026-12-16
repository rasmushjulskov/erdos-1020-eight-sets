import Link05

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch252 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,9,13,16,20,25],[3,5,10,14,18,21,25],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[2,6,9,13,16,20,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[2,6,9,13,16,20,25],[3,5,10,14,18,21,25],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch253 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,8,10,14,18,21],[3,5,10,14,18,21,25],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,7,8,10,14,18,21]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[3,7,8,10,14,18,21],[3,5,10,14,18,21,25],[0,7,11,15,17,20,24],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[3,7,8,10,14,18,21],[3,5,10,14,18,21,25],[0,7,11,15,17,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[3,7,8,10,14,18,21],[3,5,10,14,18,21,25],[0,7,11,15,17,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch254 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,10,14,18,21,25],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,12,17,22,24,27] [1,5,11,15,19,23,26] [2,6,9,13,16,20,25] [3,7,8,10,14,18,21] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch251 sh nf)
    (branch252 sh nf)
    (branch253 sh nf)

theorem branch255 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,9,13,17,22,27],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,13,14,22,25,26] [1,7,9,11,16,18,24] [2,6,8,12,19,20,23] [3,4,10,15,17,21,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,11,16,18,24],[1,6,9,13,17,22,27],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,12,19,20,23],[1,6,9,13,17,22,27],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,10,15,17,21,27],[1,6,9,13,17,22,27],[0,7,11,15,17,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch256 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,15,17,20,24],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,8,11,16,20,24] [2,4,12,15,19,23,26] [3,5,10,14,18,21,25] [1,6,9,13,17,22,27] (by decide +kernel)
    (branch247 sh nf)
    (branch250 sh nf)
    (branch254 sh nf)
    (branch255 sh nf)

theorem branch257 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,11,15,19,23,26],[0,8,12,16,20,24,27],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,9,13,21,24,25] [1,4,12,16,22,26,27] [2,5,7,17,18,19,23] [3,8,10,11,14,15,20] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,9,13,21,24,25],[0,6,11,15,19,23,26],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,12,16,22,26,27],[0,6,11,15,19,23,26],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,7,17,18,19,23],[0,6,11,15,19,23,26],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,8,10,11,14,15,20],[0,6,11,15,19,23,26],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch258 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,10,12,17,20,25],[1,3,12,18,22,25,27],[0,8,12,16,20,24,27],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,11,13,18,20,25] [0,7,10,14,17,21,27] [3,4,8,12,16,23,26] [2,5,9,15,19,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,11,13,18,20,25],[3,4,10,12,17,20,25],[1,3,12,18,22,25,27],[0,8,12,16,20,24,27],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,14,17,21,27],[3,4,10,12,17,20,25],[1,3,12,18,22,25,27],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,12,16,23,26],[3,4,10,12,17,20,25],[1,3,12,18,22,25,27],[0,8,12,16,20,24,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch259 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,12,18,22,25,27],[0,8,12,16,20,24,27],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,8,15,16,23,27] [3,4,10,12,17,20,25] [2,5,9,14,18,21,24] [0,7,11,13,19,22,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch258 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,13,19,22,26],[1,3,12,18,22,25,27],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch260 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,14,17,20,24],[0,8,12,16,20,24,27],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,14,18,19,20,25] [1,5,11,16,17,22,26] [2,8,9,10,12,15,27] [3,4,7,13,21,23,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch261 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,8,10,13,16,21],[0,8,12,16,20,24,27],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,9,14,19,22,26] [2,5,8,13,18,23,27] [0,7,11,15,17,21,24] [3,4,10,12,16,20,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,13,18,23,27],[4,7,8,10,13,16,21],[0,8,12,16,20,24,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,15,17,21,24],[4,7,8,10,13,16,21],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch262 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,12,16,20,24,27],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,15,19,23,26] [1,3,12,18,22,25,27] [2,5,9,14,17,20,24] [4,7,8,10,13,16,21] (by decide +kernel)
    (branch257 sh nf)
    (branch259 sh nf)
    (branch260 sh nf)
    (branch261 sh nf)

theorem branch263 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,13,18,21,24,26],[1,5,9,15,19,22,25],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,15,18,20,26] [1,4,9,14,21,25,27] [2,5,10,13,17,19,23] [3,6,7,11,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,12,15,18,20,26],[1,5,9,15,19,22,25],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch264 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,15,17,23,27],[1,5,9,15,19,22,25],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,19,20,26,27] [1,3,10,12,16,18,25] [5,6,9,11,15,17,22] [2,4,7,13,21,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,14,19,20,26,27],[1,4,8,15,17,23,27],[1,5,9,15,19,22,25],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,3,10,12,16,18,25],[1,4,8,15,17,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,13,21,23,24],[1,4,8,15,17,23,27],[1,5,9,15,19,22,25],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch265 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,12,14,19,22],[1,5,9,15,19,22,25],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,14,18,20,23,25] [1,7,9,11,12,21,26] [2,4,5,16,22,24,27] [3,6,8,13,15,17,19] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,10,14,18,20,23,25],[2,6,10,12,14,19,22],[1,5,9,15,19,22,25],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,11,12,21,26],[2,6,10,12,14,19,22],[1,5,9,15,19,22,25],[3,5,8,13,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,5,16,22,24,27],[2,6,10,12,14,19,22],[1,5,9,15,19,22,25],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch266 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,7,11,16,20,25],[1,5,9,15,19,22,25],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,12,15,16,18,22,27] [1,5,8,10,13,21,23] [2,4,9,17,19,25,26] [3,6,7,11,14,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,12,15,16,18,22,27],[3,5,7,11,16,20,25],[1,5,9,15,19,22,25],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,8,10,13,21,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,9,17,19,25,26],[3,5,7,11,16,20,25],[1,5,9,15,19,22,25],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,7,11,14,20,24],[3,5,7,11,16,20,25],[1,5,9,15,19,22,25],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch267 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,15,19,22,25],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,13,18,21,24,26] [1,4,8,15,17,23,27] [2,6,10,12,14,19,22] [3,5,7,11,16,20,25] (by decide +kernel)
    (branch263 sh nf)
    (branch264 sh nf)
    (branch265 sh nf)
    (branch266 sh nf)

theorem branch268 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,14,17,21,23,26],[2,4,10,13,17,21,26],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,14,16,20,24,27] [1,4,12,13,17,23,25] [2,7,9,11,15,18,26] [3,5,8,10,19,21,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,14,16,20,24,27],[2,4,10,13,17,21,26],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch269 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,15,20,25,27],[2,4,10,13,17,21,26],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,19,20,26,27] [1,3,10,12,16,18,25] [5,6,9,11,15,17,22] [2,4,7,13,21,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,14,19,20,26,27],[1,4,8,15,20,25,27],[2,4,10,13,17,21,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,3,10,12,16,18,25],[1,4,8,15,20,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch270 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,10,13,17,21,26],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,14,17,21,23,26] [1,4,8,15,20,25,27] [2,6,9,12,13,18,22] [3,5,7,11,16,19,24] (by decide +kernel)
    (branch268 sh nf)
    (branch269 sh nf)
    (fun h => finish sh (shorten h [[2,6,9,12,13,18,22],[2,4,10,13,17,21,26],[3,5,8,13,18,22,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,7,11,16,19,24],[2,4,10,13,17,21,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch271 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,14,17,20,23,26],[3,6,7,11,14,18,23],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,12,17,21,25] [1,6,10,13,18,22,27] [2,5,9,15,19,20,26] [0,7,11,14,16,23,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,12,17,21,25],[0,10,14,17,20,23,26],[3,6,7,11,14,18,23],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,14,16,23,24],[3,6,7,11,14,18,23],[3,5,8,13,18,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch272 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,8,13,16,19,22],[3,6,7,11,14,18,23],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,11,13,18,20,25] [0,7,10,14,17,21,27] [3,4,8,12,16,23,26] [2,5,9,15,19,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,11,13,18,20,25],[2,6,8,13,16,19,22],[3,6,7,11,14,18,23],[3,5,8,13,18,22,26],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,14,17,21,27],[2,6,8,13,16,19,22],[3,6,7,11,14,18,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,12,16,23,26],[2,6,8,13,16,19,22],[3,6,7,11,14,18,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch273 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,7,11,15,21,24],[3,6,7,11,14,18,23],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,14,17,18,21,27] [1,5,8,15,19,22,25] [2,4,11,12,20,23,26] [3,6,7,10,13,16,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,14,17,18,21,27],[3,4,7,11,15,21,24],[3,6,7,11,14,18,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,8,15,19,22,25],[3,4,7,11,15,21,24],[3,6,7,11,14,18,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,11,12,20,23,26],[3,4,7,11,15,21,24],[3,6,7,11,14,18,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,7,10,13,16,24],[3,4,7,11,15,21,24],[3,6,7,11,14,18,23],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch274 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,7,11,14,18,23],[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,14,17,20,23,26] [1,5,9,12,18,25,27] [2,6,8,13,16,19,22] [3,4,7,11,15,21,24] (by decide +kernel)
    (branch271 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch272 sh nf)
    (branch273 sh nf)

theorem branch275 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,13,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,12,16,20,24,27] [1,5,9,15,19,22,25] [2,4,10,13,17,21,26] [3,6,7,11,14,18,23] (by decide +kernel)
    (branch262 sh nf)
    (branch267 sh nf)
    (branch270 sh nf)
    (branch274 sh nf)

theorem branch276 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,12,16,19,22,25],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,15,17,23,25] [1,4,12,16,21,24,27] [2,7,9,11,14,18,20] [3,5,8,13,19,22,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,10,15,17,23,25],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,12,16,21,24,27],[0,9,12,16,19,22,25],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,9,11,14,18,20],[0,9,12,16,19,22,25],[1,6,9,12,16,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,8,13,19,22,26],[0,9,12,16,19,22,25],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch277 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,7,14,18,21,27],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,14,18,20,23,25] [1,7,9,11,12,21,26] [2,4,5,16,22,24,27] [3,6,8,13,15,17,19] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,10,14,18,20,23,25],[2,5,7,14,18,21,27],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,11,12,21,26],[2,5,7,14,18,21,27],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,5,16,22,24,27],[2,5,7,14,18,21,27],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,8,13,15,17,19],[2,5,7,14,18,21,27],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch278 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,15,20,23,26],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,13,19,22,25,26] [1,4,9,11,20,23,27] [2,6,10,12,14,17,21] [3,5,7,15,16,18,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,13,19,22,25,26],[1,4,11,15,20,23,26],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,9,11,20,23,27],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,10,12,14,17,21],[1,4,11,15,20,23,26],[1,6,9,12,16,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,7,15,16,18,24],[1,4,11,15,20,23,26],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch279 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,10,13,17,24],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,7,15,21,25,26] [0,11,12,13,14,17,20] [2,6,8,10,16,18,22] [1,5,9,19,23,24,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,7,15,21,25,26],[3,6,8,10,13,17,24],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,11,12,13,14,17,20],[3,6,8,10,13,17,24],[1,6,9,12,16,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,10,16,18,22],[3,6,8,10,13,17,24],[1,6,9,12,16,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,19,23,24,27],[3,6,8,10,13,17,24],[1,6,9,12,16,21,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch280 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,9,12,16,21,25],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,12,16,19,22,25] [2,5,7,14,18,21,27] [1,4,11,15,20,23,26] [3,6,8,10,13,17,24] (by decide +kernel)
    (branch276 sh nf)
    (branch277 sh nf)
    (branch278 sh nf)
    (branch279 sh nf)

theorem branch281 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,13,18,23,25],[0,7,10,14,19,23,27],[0,10,13,16,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,5,8,13,18,23,25],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[3,5,8,13,18,23,25],[0,7,10,14,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[3,5,8,13,18,23,25],[0,7,10,14,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[3,5,8,13,18,23,25],[0,7,10,14,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch282 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,12,14,16,20,24],[0,7,10,14,19,23,27],[0,10,13,16,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[0,7,12,14,16,20,24],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[0,7,12,14,16,20,24],[0,7,10,14,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,7,12,14,16,20,24],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[0,7,12,14,16,20,24],[0,7,10,14,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch283 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,14,19,23,27],[0,10,13,16,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,9,11,17,21,27] [3,5,8,13,18,23,25] [0,7,12,14,16,20,24] [1,4,10,15,19,22,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[2,6,9,11,17,21,27],[0,7,10,14,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (branch281 sh nf)
    (branch282 sh nf)
    (fun h => finish sh (shorten h [[1,4,10,15,19,22,26],[0,7,10,14,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch284 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,12,15,18,20,24],[0,10,13,16,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,10,12,17,20,25] [1,4,9,15,19,23,24] [0,8,11,14,18,22,27] [3,6,7,13,16,21,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,14,18,22,27],[1,4,12,15,18,20,24],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch285 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,13,17,21,25],[0,10,13,16,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,12,20,22,24,25] [1,4,9,15,17,26,27] [2,7,10,11,14,19,23] [3,6,8,13,16,18,21] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch286 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,15,19,25,27],[3,6,8,11,16,22,26],[0,10,13,16,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[3,6,8,11,16,22,26],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,7,11,15,19,25,27],[3,6,8,11,16,22,26],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch287 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,8,14,17,20,24],[3,6,8,11,16,22,26],[0,10,13,16,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,12,13,16,22,26] [0,8,11,17,19,24,25] [2,5,6,14,15,21,27] [3,4,9,10,18,20,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,8,11,17,19,24,25],[3,4,8,14,17,20,24],[3,6,8,11,16,22,26],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,6,14,15,21,27],[3,4,8,14,17,20,24],[0,10,13,16,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch288 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,16,22,26],[0,10,13,16,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,10,12,16,22,26] [2,5,9,13,18,21,23] [0,7,11,15,19,25,27] [3,4,8,14,17,20,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch286 sh nf)
    (branch287 sh nf)

theorem branch289 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,13,16,19,23,27],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,10,14,19,23,27] [1,4,12,15,18,20,24] [2,5,9,13,17,21,25] [3,6,8,11,16,22,26] (by decide +kernel)
    (branch283 sh nf)
    (branch284 sh nf)
    (branch285 sh nf)
    (branch288 sh nf)

theorem branch290 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,15,18,22,26],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,20,21,24,26] [1,6,10,13,16,17,19] [2,4,9,11,15,22,27] [3,5,7,12,18,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,8,14,20,21,24,26],[1,4,8,15,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,13,16,17,19],[1,4,8,15,18,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,9,11,15,22,27],[1,4,8,15,18,22,26],[3,7,9,12,15,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,7,12,18,23,25],[1,4,8,15,18,22,26],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch291 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,9,11,14,20,24],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,14,18,19,22,27] [1,5,7,17,21,24,26] [2,6,10,11,13,16,20] [3,4,8,12,15,23,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch292 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,14,17,22,24,27],[3,5,7,12,17,21,25],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,10,12,13,20,22] [1,5,9,17,19,21,27] [0,7,14,15,18,24,26] [2,6,8,11,16,23,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,14,15,18,24,26],[3,5,7,12,17,21,25],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch293 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,12,20,23,26],[3,5,7,12,17,21,25],[2,4,10,14,19,23,27],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,19,20,26,27] [1,3,10,12,16,18,25] [5,6,9,11,15,17,22] [2,4,7,13,21,23,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,3,10,12,16,18,25],[1,5,9,12,20,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,7,13,21,23,24],[1,5,9,12,20,23,26],[3,5,7,12,17,21,25],[3,7,9,12,15,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

end EMC.General.Mixed
