import Link17

namespace EMC.General.Mixed
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem branch756 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,6,12,16,20,23,26],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,13,18,22,25,27] [1,6,10,14,16,21,24] [2,4,7,12,19,23,26] [3,5,9,11,15,17,20] (by decide +kernel)
    (branch752 sh nf)
    (branch753 sh nf)
    (branch754 sh nf)
    (branch755 sh nf)

theorem branch757 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,7,10,15,19,24],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,7,15,17,24,25,26] [1,9,13,16,19,20,23] [2,4,6,12,18,21,27] [3,5,8,10,11,14,22] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,7,15,17,24,25,26],[2,5,7,10,15,19,24],[3,6,8,11,14,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[1,9,13,16,19,20,23],[2,5,7,10,15,19,24],[3,6,8,11,14,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[2,4,6,12,18,21,27],[2,5,7,10,15,19,24],[3,6,8,11,14,19,23]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,8,10,11,14,22],[2,5,7,10,15,19,24]] (by decide +kernel)) (by decide +kernel))

theorem branch758 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[1,8,12,16,19,22,27],[3,4,9,11,13,17,21],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,9,15,16,19,20,24] [1,7,13,14,22,23,25] [2,4,11,12,18,21,27] [3,5,6,8,10,17,26] (by decide +kernel)
    (fun h => finish sh (shorten h [[0,9,15,16,19,20,24],[3,4,9,11,13,17,21],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,6,8,10,17,26],[1,8,12,16,19,22,27],[3,4,9,11,13,17,21],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch759 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,4,9,11,13,17,21],[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,10,14,17,20,25,26] [1,8,12,16,19,22,27] [2,4,6,11,18,23,24] [3,5,7,9,13,15,21] (by decide +kernel)
    (fun h => finish sh h (by decide +kernel))
    (branch758 sh nf)
    (fun h => finish sh h (by decide +kernel))
    (fun h => finish sh (shorten h [[3,5,7,9,13,15,21],[3,4,9,11,13,17,21],[2,5,8,13,17,22,26]] (by decide +kernel)) (by decide +kernel))

theorem branch760 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[3,6,8,11,14,19,23],[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,8,14,18,22,25,27] [1,6,12,16,20,23,26] [2,5,7,10,15,19,24] [3,4,9,11,13,17,21] (by decide +kernel)
    (branch750 sh nf)
    (branch756 sh nf)
    (branch757 sh nf)
    (branch759 sh nf)

theorem branch761 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F)
    (h : Exclusions 7 F [[2,5,8,13,17,22,26]]) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,5,13,17,21,25,27] [1,4,10,16,20,24,26] [2,7,9,12,15,18,22] [3,6,8,11,14,19,23] (by decide +kernel)
    (branch683 sh nf)
    (branch732 sh nf)
    (branch745 sh nf)
    (branch760 sh nf)

theorem branch762 {F : Fam 33} (sh : Shifted 7 F) (nf : Free 7 F) (nt : NoThree F)
    (h : Exclusions 7 F []) : size 7 F < B 33 7 - 71509 :=
  four nf h [0,4,11,15,19,23,27] [1,7,10,14,18,21,25] [3,6,9,12,16,20,24] [2,5,8,13,17,22,26] (by decide +kernel)
    (branch81 sh nf)
    (branch348 sh nf)
    (branch625 sh nf nt)
    (branch761 sh nf)

end EMC.General.Mixed
