import Link03

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch168 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,6,8,11,15,21,26],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,13,15,18,21,24] [1,4,9,16,20,25,27] [2,5,8,11,17,22,26] [3,7,10,12,14,19,23] (by decide +kernel)
    (branch164 sh nf)
    (branch165 sh nf)
    (branch166 sh nf)
    (branch167 sh nf)

theorem branch169 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,11,14,17,21,25],[5,7,9,11,14,18,24],[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[1,5,11,14,17,21,25],[5,7,9,11,14,18,24],[2,5,9,13,18,23,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[1,5,11,14,17,21,25],[5,7,9,11,14,18,24],[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[5,7,9,11,14,18,24],[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[1,5,11,14,17,21,25],[5,7,9,11,14,18,24],[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch170 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,9,11,14,18,24],[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,11,14,17,21,25] [3,6,10,12,16,20,24] [2,4,9,15,18,22,26] [0,7,8,13,19,23,27] (by decide +kernel)
    (branch169 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch171 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,13,17,20,23,27],[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,11,14,18,22,27] [2,5,8,13,19,20,26] [3,7,9,12,17,21,24] [0,6,10,15,16,23,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,13,19,20,26],[0,3,13,17,20,23,27],[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,15,16,23,25],[0,3,13,17,20,23,27],[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch172 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,15,19,22,25],[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,9,15,18,22,27] [2,5,8,13,19,23,26] [3,4,11,12,17,20,24] [1,6,10,14,16,21,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,17,20,24],[1,4,10,15,19,22,25],[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,14,16,21,25],[1,4,10,15,19,22,25],[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch173 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,12,14,17,20,23],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,8,12,16,21,26] [5,7,9,11,14,18,24] [0,3,13,17,20,23,27] [1,4,10,15,19,22,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch170 sh nf)
    (branch171 sh nf)
    (branch172 sh nf)

theorem branch174 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,6,9,12,13,18,22],[2,5,10,13,16,19,24],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[5,6,9,12,13,18,22],[2,5,10,13,16,19,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[5,6,9,12,13,18,22],[2,5,10,13,16,19,24],[2,5,9,13,18,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[5,6,9,12,13,18,22],[2,5,10,13,16,19,24],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[5,6,9,12,13,18,22],[2,5,10,13,16,19,24],[2,5,9,13,18,23,26],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch175 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,10,15,20,24,26],[2,5,10,13,16,19,24],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,15,19,21,27] [3,7,9,12,16,23,24] [2,4,10,13,18,20,25] [1,5,8,14,17,22,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,11,15,19,21,27],[1,4,10,15,20,24,26],[2,5,10,13,16,19,24],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,8,14,17,22,26],[1,4,10,15,20,24,26],[2,5,10,13,16,19,24],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch176 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,10,13,16,19,24],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,8,11,16,21,25] [5,6,9,12,13,18,22] [0,3,14,17,19,23,27] [1,4,10,15,20,24,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch174 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch175 sh nf)

theorem branch177 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,13,18,23,26],[1,3,7,18,22,25,27],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,13,16,23,27] [3,4,10,15,18,20,24] [2,7,8,12,17,21,26] [1,5,9,14,19,22,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,7,8,12,17,21,26],[0,7,10,13,18,23,26],[1,3,7,18,22,25,27],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch178 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,15,19,21,24],[1,3,7,18,22,25,27],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,14,19,22,27] [1,5,10,13,16,23,25] [2,6,8,15,18,20,24] [3,4,9,12,17,21,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,16,23,25],[1,4,11,15,19,21,24],[1,3,7,18,22,25,27],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,12,17,21,26],[1,4,11,15,19,21,24],[1,3,7,18,22,25,27],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch179 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,14,17,20,25],[1,3,7,18,22,25,27],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,13,18,23,27] [1,5,9,15,17,20,25] [3,6,8,12,19,21,26] [2,4,10,14,16,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch180 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,16,22,27],[1,3,7,18,22,25,27],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,14,19,22,27] [1,5,10,13,16,23,25] [2,6,8,15,18,20,24] [3,4,9,12,17,21,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,16,23,25],[3,6,8,12,16,22,27],[1,3,7,18,22,25,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch181 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,7,18,22,25,27],[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,10,13,18,23,26] [1,4,11,15,19,21,24] [2,5,9,14,17,20,25] [3,6,8,12,16,22,27] (by decide +kernel)
    (branch177 sh nf)
    (branch178 sh nf)
    (branch179 sh nf)
    (branch180 sh nf)

theorem branch182 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,13,18,23,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [4,6,8,11,15,21,26] [0,9,12,14,17,20,23] [2,5,10,13,16,19,24] [1,3,7,18,22,25,27] (by decide +kernel)
    (branch168 sh nf)
    (branch173 sh nf)
    (branch176 sh nf)
    (branch181 sh nf)

theorem branch183 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,9,11,14,17,22],[0,6,12,15,18,20,24],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,10,15,18,22,27] [0,5,11,12,16,23,25] [1,7,9,13,19,20,24] [2,6,8,14,17,21,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,10,15,18,22,27],[5,7,9,11,14,17,22],[0,6,12,15,18,20,24],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,11,12,16,23,25],[5,7,9,11,14,17,22],[3,6,8,12,17,21,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,19,20,24],[5,7,9,11,14,17,22],[0,6,12,15,18,20,24],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,14,17,21,26],[5,7,9,11,14,17,22],[0,6,12,15,18,20,24],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch184 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,13,18,20,23,26],[0,6,12,15,18,20,24],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,12,16,22,24],[0,3,13,18,20,23,26],[0,6,12,15,18,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch185 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,12,15,18,20,24],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,10,12,15,19,25] [5,7,9,11,14,17,22] [0,3,13,18,20,23,26] [1,4,8,16,21,24,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch183 sh nf)
    (branch184 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch186 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,12,16,20,24],[1,4,8,16,21,25,27],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,11,13,17,22,25] [0,6,10,15,19,23,26] [3,4,8,14,18,21,24] [1,7,9,12,16,20,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,10,15,19,23,26],[3,6,9,12,16,20,24],[1,4,8,16,21,25,27],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch187 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,10,13,19,23,27],[1,4,8,16,21,25,27],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,6,8,12,16,23,26] [0,7,11,14,17,20,25] [3,5,9,13,18,21,24] [1,4,10,15,19,22,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch188 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,11,14,17,21,25],[1,4,8,16,21,25,27],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,14,19,22,27] [1,5,10,13,16,23,25] [2,6,8,15,18,20,24] [3,4,9,12,17,21,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,16,23,25],[1,5,11,14,17,21,25],[1,4,8,16,21,25,27],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch189 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,15,18,22,26],[1,4,8,16,21,25,27],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,11,12,16,22,26] [2,5,9,13,18,21,24] [0,7,10,15,19,23,27] [3,4,8,14,17,20,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch190 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,8,16,21,25,27],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,9,12,16,20,24] [0,7,10,13,19,23,27] [1,5,11,14,17,21,25] [2,4,8,15,18,22,26] (by decide +kernel)
    (branch186 sh nf)
    (branch187 sh nf)
    (branch188 sh nf)
    (branch189 sh nf)

theorem branch191 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,8,17,22,26,27],[2,5,9,13,17,22,26],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,11,14,19,22,27] [1,5,10,13,16,23,25] [2,6,8,15,18,20,24] [3,4,9,12,17,21,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,10,13,16,23,25],[1,3,8,17,22,26,27],[2,5,9,13,17,22,26],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch192 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,6,9,11,14,20,25],[2,5,9,13,17,22,26],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,9,13,19,22,24] [0,7,11,14,18,21,26] [2,5,8,12,16,23,27] [3,4,10,15,17,20,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,14,18,21,26],[4,6,9,11,14,20,25],[2,5,9,13,17,22,26],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,12,16,23,27],[4,6,9,11,14,20,25],[2,5,9,13,17,22,26],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch193 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,10,13,15,19,23],[2,5,9,13,17,22,26],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,9,13,19,22,24] [0,7,11,14,18,21,26] [2,5,8,12,16,23,27] [3,4,10,15,17,20,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,9,13,19,22,24],[2,7,10,13,15,19,23],[2,5,9,13,17,22,26],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,14,18,21,26],[2,7,10,13,15,19,23],[2,5,9,13,17,22,26],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,12,16,23,27],[2,7,10,13,15,19,23],[2,5,9,13,17,22,26],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch194 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,5,12,16,18,21,24],[2,5,9,13,17,22,26],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,11,12,16,24,25] [2,5,7,15,18,23,27] [1,3,6,17,19,20,26] [4,8,10,13,14,21,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,3,6,17,19,20,26],[0,5,12,16,18,21,24],[2,5,9,13,17,22,26],[3,6,8,12,17,21,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch195 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,9,13,17,22,26],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,3,8,17,22,26,27] [4,6,9,11,14,20,25] [2,7,10,13,15,19,23] [0,5,12,16,18,21,24] (by decide +kernel)
    (branch191 sh nf)
    (branch192 sh nf)
    (branch193 sh nf)
    (branch194 sh nf)

theorem branch196 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,9,14,18,22,25],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,4,10,15,17,22,27] [1,6,9,14,18,23,26] [3,5,8,13,16,20,24] [0,7,11,12,19,21,25] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,11,12,19,21,25],[3,4,9,14,18,22,25],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch197 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,8,11,15,17,20,24],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,13,17,23,27],[0,8,11,15,17,20,24],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,14,18,21,25],[0,8,11,15,17,20,24],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[0,8,11,15,17,20,24],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch198 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,7,13,19,23,27],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,15,19,21,27] [1,5,9,12,16,22,24] [2,7,8,13,17,20,26] [3,4,11,14,18,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,6,10,15,19,21,27],[2,5,7,13,19,23,27],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,5,9,12,16,22,24],[3,7,10,11,14,19,23],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,14,18,23,25],[2,5,7,13,19,23,27],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch199 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,12,16,21,26],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,10,15,16,23,27] [0,6,11,14,17,21,25] [3,4,9,12,18,20,26] [1,7,8,13,19,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,6,11,14,17,21,25],[1,6,10,12,16,21,26],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,12,18,20,26],[1,6,10,12,16,21,26],[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch200 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,10,11,14,19,23],[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,9,14,18,22,25] [0,8,11,15,17,20,24] [2,5,7,13,19,23,27] [1,6,10,12,16,21,26] (by decide +kernel)
    (branch196 sh nf)
    (branch197 sh nf)
    (branch198 sh nf)
    (branch199 sh nf)

theorem branch201 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,17,21,27],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,12,15,18,20,24] [1,4,8,16,21,25,27] [2,5,9,13,17,22,26] [3,7,10,11,14,19,23] (by decide +kernel)
    (branch185 sh nf)
    (branch190 sh nf)
    (branch195 sh nf)
    (branch200 sh nf)

theorem branch202 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,10,14,17,20,24],[3,7,9,12,15,20,24],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,8,13,16,21,27] [2,4,10,15,17,22,24] [1,5,11,14,18,20,25] [0,7,9,12,19,23,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,10,15,17,22,24],[3,7,9,12,15,20,24],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,23,26],[3,5,10,14,17,20,24],[3,7,9,12,15,20,24],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch203 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,9,13,18,21,25],[3,7,9,12,15,20,24],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,5,10,15,16,23,27] [0,6,11,14,17,21,25] [3,4,9,12,18,20,26] [1,7,8,13,19,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,9,12,18,20,26],[2,6,9,13,18,21,25],[3,7,9,12,15,20,24],[0,7,11,14,16,20,24],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,8,13,19,22,24],[2,6,9,13,18,21,25],[3,7,9,12,15,20,24],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch204 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,8,12,16,23,27],[3,7,9,12,15,20,24],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,11,23,24,26] [1,7,9,13,18,19,22] [2,4,15,16,20,21,25] [3,6,8,12,14,17,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,11,23,24,26],[0,7,8,12,16,23,27],[3,7,9,12,15,20,24],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,18,19,22],[0,7,8,12,16,23,27],[3,7,9,12,15,20,24],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,15,16,20,21,25],[0,7,8,12,16,23,27],[3,7,9,12,15,20,24],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,8,12,14,17,27],[0,7,8,12,16,23,27],[0,7,11,14,16,20,24],[0,5,11,17,21,25,27]] (by decide +kernel)) (by decide +kernel))

theorem branch205 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,9,12,15,20,24],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,10,14,17,20,24] [1,4,11,15,19,22,26] [2,6,9,13,18,21,25] [0,7,8,12,16,23,27] (by decide +kernel)
    (branch202 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch203 sh nf)
    (branch204 sh nf)

theorem branch206 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,10,12,17,21,25],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,8,15,16,23,24] [3,6,9,12,17,21,27] [2,5,10,14,19,20,25] [1,4,11,13,18,22,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,8,15,16,23,24],[3,6,10,12,17,21,25],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,9,12,17,21,27],[3,6,10,12,17,21,25],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,10,14,19,20,25],[3,6,10,12,17,21,25],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,11,13,18,22,26],[3,6,10,12,17,21,25],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))

theorem branch207 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,9,13,18,23,26],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[0,7,9,13,18,23,26],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[0,7,9,13,18,23,26],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,7,9,13,18,23,26],[0,4,11,16,19,22,26],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,15,18,23,26],[0,7,9,13,18,23,26],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch208 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,15,19,24,27],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,8,15,16,21,27] [1,7,10,13,18,20,26] [3,6,11,12,19,22,24] [2,5,9,14,17,23,25] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,4,8,15,16,21,27],[0,7,11,14,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,10,13,18,20,26],[2,5,8,15,19,24,27],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,11,12,19,22,24],[2,5,8,15,19,24,27],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,14,17,23,25],[2,5,8,15,19,24,27],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22]] (by decide +kernel)) (by decide +kernel))

theorem branch209 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[0,5,11,17,21,25,27],[1,7,10,14,18,21,25]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,10,12,17,21,25] [0,7,9,13,18,23,26] [1,4,11,14,16,20,22] [2,5,8,15,19,24,27] (by decide +kernel)
    (branch206 sh nf)
    (branch207 sh nf)
    (fun h => finish sh (shorten h [[1,4,11,14,16,20,22],[0,4,11,16,19,22,26],[0,7,11,14,16,20,24],[5,7,11,13,16,18,22],[1,7,10,14,18,21,25]] (by decide +kernel)) (by decide +kernel))
    (branch208 sh nf)

end EMC.General.Mixed
