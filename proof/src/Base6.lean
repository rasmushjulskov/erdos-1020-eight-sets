import UnionCount

/-! Literal matching tree. Every node and every leaf is checked
by kernel reduction with the generic results in UnionCount. -/
namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace Tree6

theorem branch0 {F : Fam 33} (sh : Shifted 6 F) (nf : Free 6 F)
    (h : Exclusions 6 F [[3,4,5,8,11,17],[3,5,8,11,16,21]]) : size 6 F ≤ B 33 6 :=
  node nf h [3,4,5,6,7,8] [1,9,10,12,22,23] [2,11,16,17,19,21] [0,13,14,15,18,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch1 {F : Fam 33} (sh : Shifted 6 F) (nf : Free 6 F)
    (h : Exclusions 6 F [[2,6,10,15,18,20],[3,5,8,11,16,21]]) : size 6 F ≤ B 33 6 :=
  node nf h [0,13,15,17,18,21] [1,4,10,12,16,20] [2,7,9,11,14,23] [3,5,6,8,19,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch2 {F : Fam 33} (sh : Shifted 6 F) (nf : Free 6 F)
    (h : Exclusions 6 F [[3,5,8,11,16,21]]) : size 6 F ≤ B 33 6 :=
  node nf h [1,9,12,16,19,21] [0,7,13,14,22,23] [3,4,5,8,11,17] [2,6,10,15,18,20] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch0 sh nf)
    (branch1 sh nf)

theorem branch3 {F : Fam 33} (sh : Shifted 6 F) (nf : Free 6 F)
    (h : Exclusions 6 F [[0,7,10,15,19,22]]) : size 6 F ≤ B 33 6 :=
  node nf h [4,7,8,10,14,20] [1,6,11,13,18,19] [0,2,15,16,21,23] [3,5,9,12,17,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch4 {F : Fam 33} (sh : Shifted 6 F) (nf : Free 6 F)
    (h : Exclusions 6 F [[3,6,9,12,16,22],[1,6,12,14,18,23]]) : size 6 F ≤ B 33 6 :=
  node nf h [0,6,15,20,21,23] [2,11,12,14,16,19] [1,3,8,10,13,17] [4,5,7,9,18,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch5 {F : Fam 33} (sh : Shifted 6 F) (nf : Free 6 F)
    (h : Exclusions 6 F [[1,7,8,13,18,21],[1,6,12,14,18,23]]) : size 6 F ≤ B 33 6 :=
  node nf h [0,6,15,20,21,23] [2,11,12,14,16,19] [1,3,8,10,13,17] [4,5,7,9,18,22] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch6 {F : Fam 33} (sh : Shifted 6 F) (nf : Free 6 F)
    (h : Exclusions 6 F [[1,6,12,14,18,23]]) : size 6 F ≤ B 33 6 :=
  node nf h [3,6,9,12,16,22] [1,7,8,13,18,21] [2,4,10,14,15,23] [0,5,11,17,19,20] (by decide +kernel)
    (branch4 sh nf)
    (branch5 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch7 {F : Fam 33} (sh : Shifted 6 F) (nf : Free 6 F)
    (h : Exclusions 6 F []) : size 6 F ≤ B 33 6 :=
  node nf h [2,4,9,13,17,20] [3,5,8,11,16,21] [0,7,10,15,19,22] [1,6,12,14,18,23] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch2 sh nf)
    (branch3 sh nf)
    (branch6 sh nf)

end Tree6

theorem start6 : ShiftedUpper 33 6 := by
  intro F sh nf
  exact Tree6.branch7 sh nf (by intro e he; contradiction)

end EMC.General
