import UnionCount

/-! Literal matching tree. Every node and every leaf is checked
by kernel reduction with the generic results in UnionCount. -/
namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace Tree5

theorem branch0 {F : Fam 33} (sh : Shifted 5 F) (nf : Free 5 F)
    (h : Exclusions 5 F [[3,4,7,11,16]]) : size 5 F ≤ B 33 5 :=
  node nf h [3,4,5,6,7] [0,8,10,17,18] [1,11,12,13,15] [2,9,14,16,19] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch1 {F : Fam 33} (sh : Shifted 5 F) (nf : Free 5 F)
    (h : Exclusions 5 F []) : size 5 F ≤ B 33 5 :=
  node nf h [0,8,10,15,17] [3,4,7,11,16] [2,6,9,13,18] [1,5,12,14,19] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch0 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

end Tree5

theorem start5 : ShiftedUpper 33 5 := by
  intro F sh nf
  exact Tree5.branch1 sh nf (by intro e he; contradiction)

end EMC.General
