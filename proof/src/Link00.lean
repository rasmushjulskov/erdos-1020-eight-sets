import Mixed

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch0 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,15,20,23,26],[0,6,11,14,17,20,23],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,8,15,16,23,24] [3,6,9,12,17,21,27] [2,5,10,14,19,20,25] [1,4,11,13,18,22,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,6,9,12,17,21,27],[1,5,9,15,20,23,26],[0,6,11,14,17,20,23],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch1 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,7,10,12,17,21,24],[0,6,11,14,17,20,23],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,12,13,16,23,25] [1,6,9,14,20,21,22] [2,5,10,15,17,18,26] [3,7,8,11,19,24,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,9,14,20,21,22],[2,7,10,12,17,21,24],[0,6,11,14,17,20,23],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch2 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,14,19,22,27],[0,6,11,14,17,20,23],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,11,14,16,20,25] [2,5,8,13,19,23,27] [3,7,9,12,17,22,26] [0,6,10,15,18,21,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,8,13,19,23,27],[0,6,11,14,17,20,23],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch3 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,11,14,17,20,23],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,9,15,20,23,26] [2,7,10,12,17,21,24] [3,6,8,14,19,22,27] [0,4,11,13,16,18,25] (by decide +kernel)
    (branch0 sh nf)
    (branch1 sh nf)
    (branch2 sh nf)
    (fun h => finish sh (shorten h [[0,4,11,13,16,18,25],[0,6,11,14,17,20,23],[3,7,11,13,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch4 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,12,17,20,24,26],[1,6,9,14,20,22,25],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[0,2,12,17,20,24,26],[1,6,9,14,20,22,25],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch5 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,3,7,16,21,25,27],[1,6,9,14,20,22,25],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[1,3,7,16,21,25,27],[1,6,9,14,20,22,25],[3,7,11,13,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[1,3,7,16,21,25,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch6 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,8,9,11,15,18,23],[1,6,9,14,20,22,25],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,5,9,14,16,20,26] [3,6,10,12,17,23,24] [2,7,11,13,18,21,25] [0,4,8,15,19,22,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,5,9,14,16,20,26],[5,8,9,11,15,18,23],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,8,15,19,22,27],[5,8,9,11,15,18,23],[3,7,11,13,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch7 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,9,14,20,22,25],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,12,17,20,24,26] [1,3,7,16,21,25,27] [5,8,9,11,15,18,23] [4,6,10,13,14,19,22] (by decide +kernel)
    (branch4 sh nf)
    (branch5 sh nf)
    (branch6 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch8 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,12,17,21,25,27],[2,4,8,13,18,23,27],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,9,12,16,21,27],[0,2,12,17,21,25,27],[2,4,8,13,18,23,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[0,2,12,17,21,25,27],[2,4,8,13,18,23,27],[3,7,11,13,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,8,14,19,20,24],[0,2,12,17,21,25,27],[2,4,8,13,18,23,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch9 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,8,13,18,23,27],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,12,17,21,25,27] [1,5,8,11,20,24,26] [4,7,9,13,15,18,23] [3,6,10,14,16,19,22] (by decide +kernel)
    (branch8 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch10 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,3,9,17,23,25,26],[0,7,11,15,17,21,24],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,13,17,23,27],[0,3,9,17,23,25,26],[0,7,11,15,17,21,24],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[0,3,9,17,23,25,26],[0,7,11,15,17,21,24],[3,5,8,12,19,24,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch11 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[5,7,10,12,15,19,21],[0,7,11,15,17,21,24],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,13,17,23,27],[5,7,10,12,15,19,21],[0,7,11,15,17,21,24],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[5,7,10,12,15,19,21],[0,7,11,15,17,21,24],[3,5,8,12,19,24,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,16,22,24],[5,7,10,12,15,19,21],[0,7,11,15,17,21,24],[3,5,8,12,19,24,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch12 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,11,15,17,21,24],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,3,9,17,23,25,26] [1,4,8,13,20,24,27] [5,7,10,12,15,19,21] [2,6,11,14,16,18,22] (by decide +kernel)
    (branch10 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch11 sh nf)
    (fun h => finish sh h (by decide +kernel))

theorem branch13 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,6,10,16,20,21,25],[3,5,10,12,16,19,26],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[0,6,10,16,20,21,25],[3,5,10,12,16,19,26],[3,5,8,12,19,24,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch14 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,8,12,14,15,19,22],[3,5,10,12,16,19,26],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,11,13,18,20,25] [0,7,10,14,17,21,27] [3,4,8,12,16,23,26] [2,5,9,15,19,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,6,11,13,18,20,25],[2,8,12,14,15,19,22],[3,5,10,12,16,19,26],[3,5,8,12,19,24,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,10,14,17,21,27],[2,8,12,14,15,19,22],[3,5,10,12,16,19,26],[3,5,8,12,19,24,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,12,16,23,26],[2,8,12,14,15,19,22],[3,5,10,12,16,19,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,9,15,19,22,24],[2,8,12,14,15,19,22],[3,5,10,12,16,19,26],[3,5,8,12,19,24,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch15 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,7,11,18,23,26],[3,5,10,12,16,19,26],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,7,9,14,19,21,25] [2,6,11,15,17,22,24] [3,4,8,13,16,20,26] [0,5,10,12,18,23,27] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,7,9,14,19,21,25],[3,4,7,11,18,23,26],[3,5,10,12,16,19,26],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,6,11,15,17,22,24],[3,4,7,11,18,23,26],[3,5,10,12,16,19,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,8,13,16,20,26],[3,4,7,11,18,23,26],[3,5,10,12,16,19,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,10,12,18,23,27],[3,4,7,11,18,23,26],[3,5,10,12,16,19,26],[3,7,11,13,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch16 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,10,12,16,19,26],[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,10,16,20,21,25] [1,5,9,13,17,24,27] [2,8,12,14,15,19,22] [3,4,7,11,18,23,26] (by decide +kernel)
    (branch13 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (branch14 sh nf)
    (branch15 sh nf)

theorem branch17 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,12,19,24,27],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,9,14,20,22,25] [2,4,8,13,18,23,27] [0,7,11,15,17,21,24] [3,5,10,12,16,19,26] (by decide +kernel)
    (branch7 sh nf)
    (branch9 sh nf)
    (branch12 sh nf)
    (branch16 sh nf)

theorem branch18 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,4,11,14,17,20,26],[0,9,13,15,17,19,22],[2,4,9,15,18,22,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [2,7,10,12,18,22,26] [0,6,11,15,17,20,25] [1,4,8,14,16,21,24] [3,5,9,13,19,23,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,4,8,14,16,21,24],[0,9,13,15,17,19,22]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch19 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,8,13,19,22,25],[0,9,13,15,17,19,22],[2,4,9,15,18,22,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,5,9,12,16,21,27] [0,4,10,15,18,23,25] [1,7,11,13,17,22,26] [2,6,8,14,19,20,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,5,9,12,16,21,27],[3,5,8,13,19,22,25],[0,9,13,15,17,19,22],[2,4,9,15,18,22,26],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,4,10,15,18,23,25],[3,5,8,13,19,22,25],[0,9,13,15,17,19,22],[3,7,11,13,16,20,24]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch20 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,6,10,12,16,23,27],[0,9,13,15,17,19,22],[2,4,9,15,18,22,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,6,10,15,17,21,26] [2,7,9,12,19,20,24] [3,4,8,14,18,23,25] [0,5,11,13,16,22,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,5,11,13,16,22,27],[2,6,10,12,16,23,27],[0,9,13,15,17,19,22],[2,4,9,15,18,22,26],[3,7,11,13,16,20,24]] (by decide +kernel)) (by decide +kernel))

theorem branch21 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,9,15,18,21,24],[0,9,13,15,17,19,22],[2,4,9,15,18,22,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,10,12,19,22,25] [2,7,9,13,17,23,27] [0,6,11,14,18,20,24] [3,5,8,15,16,21,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[1,4,10,12,19,22,25],[0,7,9,15,18,21,24],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch22 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,9,13,15,17,19,22],[2,4,9,15,18,22,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,4,11,14,17,20,26] [3,5,8,13,19,22,25] [2,6,10,12,16,23,27] [0,7,9,15,18,21,24] (by decide +kernel)
    (branch18 sh nf)
    (branch19 sh nf)
    (branch20 sh nf)
    (branch21 sh nf)

theorem branch23 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,10,14,16,21,25],[2,4,9,15,18,22,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [1,2,12,14,20,22,26] [3,4,6,15,17,24,25] [0,9,10,13,18,21,23] [5,7,8,11,16,19,27] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch24 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,7,11,20,23,26],[2,4,9,15,18,22,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,11,17,22,24,27] [1,4,8,12,20,25,26] [5,6,9,13,15,18,23] [3,7,10,14,16,19,21] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch25 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,12,18,24,27],[2,4,9,15,18,22,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,11,17,22,24,27] [1,4,8,12,20,25,26] [5,6,9,13,15,18,23] [3,7,10,14,16,19,21] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch26 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,9,15,18,22,26],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,13,15,17,19,22] [1,6,10,14,16,21,25] [3,4,7,11,20,23,26] [2,5,8,12,18,24,27] (by decide +kernel)
    (branch22 sh nf)
    (branch23 sh nf)
    (branch24 sh nf)
    (branch25 sh nf)

theorem branch27 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,10,11,13,15,18,22],[1,7,10,13,16,21,25],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,9,12,19,23,26] [2,4,10,13,18,22,25] [0,7,8,15,17,21,27] [1,5,11,14,16,20,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch28 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,16,19,21,23],[1,7,10,13,16,21,25],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,8,11,23,25,27] [1,2,13,17,19,20,24] [3,5,12,15,16,18,21] [4,7,9,10,14,22,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch29 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,4,7,14,20,25,27],[1,7,10,13,16,21,25],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,6,8,13,16,21,27] [2,4,10,15,17,22,24] [1,5,11,14,18,20,25] [0,7,9,12,19,23,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch30 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,12,17,24,26],[1,7,10,13,16,21,25],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,13,15,18,21,22] [1,4,8,16,20,24,25] [2,5,9,10,17,26,27] [3,7,11,12,14,19,23] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,7,11,12,14,19,23],[3,6,8,12,17,24,26],[1,7,10,13,16,21,25],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch31 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,7,10,13,16,21,25],[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,11,13,15,18,22] [1,5,9,16,19,21,23] [2,4,7,14,20,25,27] [3,6,8,12,17,24,26] (by decide +kernel)
    (branch27 sh nf)
    (branch28 sh nf)
    (branch29 sh nf)
    (branch30 sh nf)

theorem branch32 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,7,11,13,16,20,24],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,6,11,14,17,20,23] [3,5,8,12,19,24,27] [2,4,9,15,18,22,26] [1,7,10,13,16,21,25] (by decide +kernel)
    (branch3 sh nf)
    (branch17 sh nf)
    (branch26 sh nf)
    (branch31 sh nf)

theorem branch33 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,5,12,22,26,27],[1,5,9,12,17,23,27],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[0,2,5,12,22,26,27],[1,5,9,12,17,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,4,11,12,19,21,25],[0,2,5,12,22,26,27],[1,5,9,12,17,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,2,5,12,22,26,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch34 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,9,13,16,21,25],[1,5,9,12,17,23,27],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,9,17,21,26,27] [1,4,8,12,20,24,25] [5,6,11,13,15,18,23] [3,7,10,14,16,19,22] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch35 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,7,9,14,17,21,27],[4,7,10,14,17,19,23],[1,5,9,12,17,23,27],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[1,5,9,12,17,23,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch36 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,5,10,13,16,22,25],[4,7,10,14,17,19,23],[1,5,9,12,17,23,27],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[3,5,10,13,16,22,25],[1,5,9,12,17,23,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,16,22,24],[4,7,10,14,17,19,23],[1,5,9,12,17,23,27],[0,4,11,15,19,23,27]] (by decide +kernel)) (by decide +kernel))

theorem branch37 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[4,7,10,14,17,19,23],[1,5,9,12,17,23,27],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,9,14,17,21,27] [2,4,8,12,19,23,26] [1,6,11,15,18,20,24] [3,5,10,13,16,22,25] (by decide +kernel)
    (branch35 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (branch36 sh nf)

theorem branch38 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,2,9,17,21,26,27],[1,8,11,15,18,20,24],[1,5,9,12,17,23,27],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,10,14,17,22,27] [3,4,11,12,19,21,25] [1,7,9,13,16,20,24] [2,6,8,15,18,23,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,5,10,14,17,22,27],[0,2,9,17,21,26,27],[1,8,11,15,18,20,24],[1,5,9,12,17,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[1,7,9,13,16,20,24],[0,2,9,17,21,26,27],[1,5,9,12,17,23,27]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch39 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,11,15,18,20,24],[1,5,9,12,17,23,27],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,9,17,21,26,27] [1,4,8,12,20,24,25] [5,6,10,13,15,18,23] [3,7,11,14,16,19,22] (by decide +kernel)
    (branch38 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))

theorem branch40 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,5,9,12,17,23,27],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,2,5,12,22,26,27] [3,6,9,13,16,21,25] [4,7,10,14,17,19,23] [1,8,11,15,18,20,24] (by decide +kernel)
    (branch33 sh nf)
    (branch34 sh nf)
    (branch37 sh nf)
    (branch39 sh nf)

theorem branch41 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[0,4,6,12,19,25,27],[0,4,8,15,19,22,26],[0,4,11,15,19,23,27]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [3,4,8,13,17,23,27] [2,5,11,14,18,21,25] [0,7,9,12,19,20,26] [1,6,10,15,16,22,24] (by decide +kernel)
    (fun h => finish sh (shorten h [[3,4,8,13,17,23,27],[0,4,6,12,19,25,27],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,5,11,14,18,21,25],[0,4,6,12,19,25,27],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[0,7,9,12,19,20,26],[0,4,6,12,19,25,27],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,6,10,15,16,22,24],[0,4,6,12,19,25,27],[0,4,8,15,19,22,26]] (by decide +kernel)) (by decide +kernel))

end EMC.General.Mixed
